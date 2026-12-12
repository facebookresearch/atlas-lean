# Residue polynomial at a complete intersection

Suppose $p\in(\mathbb C^*)^d$ is a transverse intersection of exactly $d$ divisor germs with ordered defining functions $Q_j$ and $F=P/\prod_{j=1}^d Q_j^{m_j}$ near $p$, where $P$ is holomorphic, $P(p)\ne0$ and all $m_j$ are positive integers. Write $\Gamma=\Gamma_\Psi(p)$ for the matrix of logarithmic gradients and $T$ for the ordered normal torus of the mixed chart with no tangential coordinates. Put $M=\sum_{j=1}^d(m_j-1)$.

There is a polynomial $R_p$ in the $d$ index variables of total degree $M$ such that, for $r\in\mathbb Z^d$,

$$\frac{1}{(2\pi i)^d}\int_T F(z) z^{-r-\mathbf 1}\,dz=p^{-r}R_p(r).$$

The degree-$M$ homogeneous part of $R_p$ is

$$\frac{P(p)}{\det\Gamma}\prod_{j=1}^d \frac{\bigl(-(r\Gamma^{-1})_j\bigr)^{m_j-1}}{(m_j-1)!},$$

where $r$ is a row vector and powers of points are componentwise monomials. The determinant is the complex determinant in the specified divisor order, not its modulus. Permuting the divisor circles changes the orientation by the sign of the permutation.

## Depends on

- [Mixed coordinates for transverse divisors](mixed-coordinates-for-transverse-divisors.md)

## Proof depends on

- [Normal torus integral at transverse poles](normal-torus-integral-at-transverse-poles.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, §10.2, Theorem 10.12, (10.5), Remark 10.13 and proof, printed pp. 316–317; Appendix C, (C.2.15)–(C.2.16) and the normal-coordinate calculation, printed pp. 515–518. [Public author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=316).
