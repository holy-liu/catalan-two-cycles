"""Independent finite checks for Karttunen's A402815. Python 3.10+."""
import argparse
from functools import cache
from hashlib import sha256
from math import comb
from urllib.request import Request, urlopen

# A leaf is (). A pair is a tuple of length two.
E = ()


@cache
def trees(n):
    if not n:
        return (E,)
    return tuple((l, r) for i in range(n)
                 for l in trees(i) for r in trees(n - 1 - i))


@cache
def code(t):
    return '' if not t else '1' + code(t[0]) + '0' + code(t[1])


def swap(t):
    return t[1], t[0]


# Functional translations of the local Scheme operations in OEIS.
def right(t):
    if not t or not t[0]:
        return t
    (a, b), z = t
    r = a, (b, z)
    return r if a else swap(r)


def left(t):
    if not t or not t[0]:
        return t
    a, (b, z) = t if t[1] else swap(t)
    return (a, b), z


@cache
def mirror(t):
    return (mirror(t[1]), mirror(t[0])) if t else E


@cache
def top(t):
    if not t:
        return E
    a, b = right(t)
    return top(a), top(b)


@cache
def bottom(t):
    return left((bottom(t[0]), bottom(t[1]))) if t else E


def f(t):
    return mirror(top(t))


def g(t):
    return bottom(mirror(t))


def wrap(t):
    return (t, E), f(t)


def series(limit):
    # y is the nonempty part of B, with y[0] = 0.
    y = [0] * (limit + 1)
    y[1], y[2] = 1, 2
    for n in range(3, limit + 1):
        y[n] = 2 * y[n - 3] + sum(y[i] * y[n - 2 - i] for i in range(1, n - 2))
    a = [int(n <= 1) + (y[n // 2 - 1] if n >= 4 and n % 2 == 0 else 0)
         for n in range(limit + 1)]
    return a, [1] + y[1:]


def closed_b(n):
    if n == 0:
        return 1
    total = 0
    for k in range((n - 1) // 3 + 1):
        catalan = comb(2 * k, k) // (k + 1)
        for r in range((n - 1 - 3*k) // 3 + 1):
            j = n - 1 - 3*k - 3*r
            if j <= k + 1:
                total += catalan * comb(2*k + r, r) * comb(k + 1, j) * 2**(r+j)
    return total


def closed_d(n):
    if n < 2:
        return 0
    correction = closed_b(n // 2 - 1) if n >= 4 and n % 2 == 0 else 0
    delta = closed_b(n) - correction
    assert delta % 2 == 0
    return delta // 2


def data(number):
    url = f'https://oeis.org/A{number}/b{number}.txt'
    with urlopen(Request(url, headers={'User-Agent': 'CatalanFix/1.0'}), timeout=30) as h:
        raw = h.read(2_000_000)
    print('A' + number, 'raw SHA256', sha256(raw).hexdigest())
    out = {}
    for row in raw.decode('utf-8-sig').splitlines():
        line = row.split('#', 1)[0].strip()
        if line:
            i, j = map(int, line.split())
            assert i not in out
            out[i] = j
    return out


def check(online):
    if not __debug__:
        raise RuntimeError('Run without -O')
    a, b = series(100)
    print('A402815, n = 0..20', *a[:21])
    print('A402810, n = 0..20', *b[:21])
    # The strings sort by the numerical value of their binary Dyck words.
    # Each size starts immediately after the preceding Catalan block.
    for n in range(101):
        assert closed_b(n) == b[n]
        assert 2*closed_d(n) + a[n] == b[n]
    print('Finite sums agree with the recurrence through size 100.')
    print('Two-cycles, n = 0..20', *(closed_d(n) for n in range(21)))
    offset = 0
    ff, gg = [], []
    for n in range(11):
        level = sorted(trees(n), key=code)
        assert len(level) == comb(2*n, n) // (n + 1)
        ranks = {t: offset + j for j, t in enumerate(level)}
        fixed, square = set(), set()
        for t in level:
            u, v = f(t), g(t)
            assert f(v) == g(u) == t
            ff.append(ranks[u])
            gg.append(ranks[v])
            if u == t:
                fixed.add(t)
            if f(u) == t:
                square.add(t)
        cycles = {frozenset((t, f(t))) for t in square - fixed}
        assert all(len(c) == 2 for c in cycles)
        assert len(cycles) == closed_d(n)
        assert len(fixed) == a[n] and len(square) == b[n]
        if n >= 2:
            source = trees(n // 2 - 1) if n >= 4 and n % 2 == 0 else ()
            assert fixed == {wrap(t) for t in source if f(f(t)) == t}
        offset += len(level)
    print('All', offset, 'trees of sizes 0..10 passed inverse, count and image checks.')
    # A second arithmetic check uses the discriminant identity.
    d = {0: 1, 3: -8, 4: -8, 6: 4}
    y = [0] + b[1:]
    s = [1, 0] + [-2 * (v + int(i == 1)) for i, v in enumerate(y)]
    for n in range(len(s)):
        assert sum(s[j] * s[n-j] for j in range(n+1)) == d.get(n, 0)
    print('Discriminant identity checked through degree', len(s)-1)
    print('Derived A402815(42) = A402810(20) =', a[42])
    if online:
        for number, perm in [('082358', ff), ('082357', gg),
                             ('402802', [ff[i] for i in ff]),
                             ('402801', [gg[i] for i in gg])]:
            ref = data(number)
            for i, val in enumerate(perm):
                assert ref[i] == val, (number, i, val, ref[i])
            print('A' + number, 'agrees for every index from 0 to', len(perm) - 1)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--online', action='store_true',
                        help='also read four public OEIS b-files for comparison')
    check(parser.parse_args().online)
