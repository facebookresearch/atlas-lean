# Multiplicativity at roots of unity of order at most 4

Let $q \in \mathbb{C}$ be a primitive
$d$-th root of unity with $d \in \{1, 2, 3, 4\}$, and let $\bar P_n$ be the Kassel–Reutenauer
polynomials. Then for all coprime natural numbers $m, n$,

$$
|\bar P_{mn}(q + q^{-1})| = |\bar P_m(q + q^{-1})| \, |\bar P_n(q + q^{-1})|.
$$

Since $|q| = 1$, $|\bar P_n(q + q^{-1})|$ is the absolute value $|P_n(q)|$ of the paper's
polynomial $P_n(q) = q^{n-1} \bar P_n(q + q^{-1})$, so $n \mapsto |P_n(q)|$ is multiplicative.

The source's Proposition 2.2 is the special case $m, n \ge 1$. If $m = 0$ or $n = 0$, both sides
are $0$, since $\bar P_0 = 0$ by the library's convention.

## Sources

- C. Kassel and C. Reutenauer, *Pairs of Intertwined Integer Sequences*, Journal of Integer Sequences 29 (2026), Article 26.4.4, Proposition 2.2 (`jis-2026-26.4.4-prop-2`).
