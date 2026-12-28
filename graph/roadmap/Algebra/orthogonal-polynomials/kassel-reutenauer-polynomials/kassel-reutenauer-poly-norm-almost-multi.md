# Almost multiplicativity at a primitive sixth root of unity

Let $\omega \in \mathbb{C}$ be a
primitive sixth root of unity, and for every natural number $n$ let
$v_n = |\bar P_n(\omega + \omega^{-1})|$, where $\bar P_n$ is the Kassel–Reutenauer polynomial.
Let $m, n$ be coprime natural numbers. Then
$v_m v_n = v_{mn}$ if $(m \bmod 3, n \bmod 3)$ is $(0, 1)$, $(1, 1)$ or $(1, 2)$;
$v_m v_n = 2 v_{mn}$ if $(m \bmod 3, n \bmod 3) = (0, 2)$; and $v_m v_n = 4 v_{mn}$ if
$(m \bmod 3, n \bmod 3) = (2, 2)$. The residue pairs are ordered: nothing is claimed for the
swapped pairs.

Since $|\omega| = 1$, $v_n$ is the absolute value $|P_n(\omega)|$ of the paper's polynomial
$P_n(q) = q^{n-1} \bar P_n(q + q^{-1})$.

The source's Proposition 2.3 is the special case $m, n \ge 1$. If $m = 0$ or $n = 0$, coprimality
forces the other index to be $1$ and $v_0 = 0$, since $\bar P_0 = 0$ by the library's convention;
then only the case $(m \bmod 3, n \bmod 3) = (0, 1)$ can apply, and it reads $0 = 0$.

## Sources

- C. Kassel and C. Reutenauer, *Pairs of Intertwined Integer Sequences*, Journal of Integer Sequences 29 (2026), Article 26.4.4, Proposition 2.3 (`jis-2026-26.4.4-prop-3`).
