# Bound on a rounded profit

Let $M > 0$ and let $x$ be an item whose value is at most $M$ if
it fits alone (as for $M = $ `fitMax`). Then its rounded profit is at most
$\lfloor n b / a \rfloor$, with $a$ = `ε.num.toNat` and $b$ = `ε.den` (natural-number division;
for $\varepsilon \le 0$, $a = 0$ and both sides are $0$). The hypothesis on the value is needed:
a fitting item of value $2$ with $M = 1$ has rounded profit $2$ when $n = W = \varepsilon = 1$.
