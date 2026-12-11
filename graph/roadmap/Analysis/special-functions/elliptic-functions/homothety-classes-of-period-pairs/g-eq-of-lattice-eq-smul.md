# The Eisenstein sums of homothetic lattices

Let $L$ and $L'$ be period pairs with
lattices $\Lambda$ and $\Lambda'$, and let $c \ne 0$ be a complex number with
$\Lambda' = c\Lambda$. Then for $n \ge 3$,
$G_n(L') = c^{-n} G_n(L)$, where $G_n(L) = \sum_{l \in \Lambda} l^{-n}$ (with $0^{-1} = 0$). The
Lean statement holds for every $n$: for $n \le 2$ the series diverges and both sides are $0$ by
the `tsum` convention.

## Sources

- J. S. Milne, *Elliptic Curves*, 2nd ed., World Scientific, 2021, Chapter III, §2, p. 89 ($G_{2k}(c\Lambda) = c^{-2k} G_{2k}(\Lambda)$).
