# A holomorphic primitive for the nonresidue Laurent terms

**Lemma (Lebl, Proposition 4.4.3(ii)).** Let $p\in\mathbb C$ and $0\le r_1<r_2\le\infty$. Suppose $F(z)=\sum_{n\in\mathbb Z}c_n(z-p)^n$ on the annulus $A=\{z\in\mathbb C:r_1<|z-p|<r_2\}$, with convergence uniform on compact subsets of $A$. Then the series

$$P(z)=\sum_{\substack{n\in\mathbb Z\\ n\ne-1}}\frac{c_n}{n+1}(z-p)^{n+1}$$

converges uniformly on compact subsets of $A$ and defines a holomorphic function there with $P'(z)=F(z)-c_{-1}/(z-p)$.

## Depends on

- [Laurent expansion on an annulus](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/laurent-expansion.md)

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*, v1.10, §4.4, Proposition 4.4.3(ii), pp. 107–108](https://www.jirka.org/ca/ca.pdf#page=107). The proposition gives the primitive after the coefficient of $(z-p)^{-1}$ is set to zero; the proof of Theorem 7.3.2, p. 185, uses it in this form.
