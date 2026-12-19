# A stable algebraic symbol suffices for multiaffine inputs

**Lemma (Borcea–Brändén, Lemma 2.2).** Let $n\ge 1$ and $H=\{u\in\mathbb C:\operatorname{Im}u>0\}$. Call a polynomial in $r$ variables stable if it has no zeros on $H^r$. Let $V$ be the complex vector space of polynomials in $z=(z_1,\ldots,z_n)$ of degree at most one in each variable, and let $T:V\to\mathbb C[z_1,\ldots,z_n]$ be complex-linear. For $S\subseteq\{1,\ldots,n\}$ write $z^S=\prod_{j\in S}z_j$. With $w=(w_1,\ldots,w_n)$ independent of $z$, define

$$G_T(z,w)=\sum_{S\subseteq\{1,\ldots,n\}} T(z^S)\prod_{j\notin S}w_j.$$

If $G_T$ is stable in all $2n$ variables, then $T(f)$ is stable or identically zero for every stable $f\in V$.

## Depends on

- [Stable polynomials](../is-stable.md), for nonvanishing on the upper half-plane in each variable.
- [Linear map](../../../modules/linear-map.md), for the map on the space of multiaffine polynomials.

## Proof depends on

- Borcea–Brändén, Lemma 2.1 (§2.1, p. 9), for eliminating the symbol variables one at a time by differentiation.
- Borcea–Brändén, Theorem 1.6 (§1.2, p. 6), for the limit as the auxiliary input variables tend to zero.

## Sources

- Julius Borcea and Petter Brändén, [*The Lee–Yang and Pólya–Schur programs. I. Linear operators preserving stability*](https://doi.org/10.1007/s00222-009-0189-3), *Inventiones Mathematicae* **177** (2009), no. 3, 541–569. [arXiv:0809.0401v3](https://arxiv.org/pdf/0809.0401v3), §2.1, Lemma 2.2, pp. 9–10.
