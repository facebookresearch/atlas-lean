# Real-linear maps preserving real stability

Fix $n\ge1$ and $\kappa\in\mathbb Z_{\ge0}^n$. Let $V_\kappa$ consist of the real polynomials in $z_1,\ldots,z_n$ with degree in $z_j$ at most $\kappa_j$ for each $j$, together with zero. Take any real-linear map $T:V_\kappa\to\mathbb R[z_1,\ldots,z_n]$. A real polynomial in $r$ variables is *real stable* when it has no zero in $H^r$, where $H$ is the open upper half-plane. Preservation allows each real stable input to map either to a real stable polynomial or to zero.

For real polynomials $P,Q$, write $P\ll Q$ (*proper position*) when the complex polynomial $Q+iP$ is stable. Let $G_T(z,w)$ be the real polynomial obtained by expanding $\prod_{j=1}^n(z_j+w_j)^{\kappa_j}$ in independent variables $w_1,\ldots,w_n$ and applying $T$ to its polynomial coefficients in $z$.

The following three alternatives characterize preservation of real stability: at least one must hold, and each is sufficient.

- Its range has real dimension at most two, and there exist real-linear functionals $\ell_1,\ell_2:V_\kappa\to\mathbb R$ and real stable polynomials $P,Q$ with $P\ll Q$ such that $T(f)=\ell_1(f)P+\ell_2(f)Q$ for every $f\in V_\kappa$.
- $G_T(z,w)$ is real stable in $2n$ variables.
- $G_T(z,-w)$ is real stable in $2n$ variables, with every $w_j$ negated and every $z_j$ unchanged.

The rank bound alone is not the first condition: it also requires the stated proper-position representation. The functionals may be zero.

## Depends on

- [Real stable polynomials](../is-real-stable.md), for the input and output class.
- [Stable polynomials](../is-stable.md), for the complex polynomial $Q+iP$ in the definition of proper position.
- [Linear map](../../../modules/linear-map.md), for the map on polynomials and the scalar-valued linear functionals.
- [Range of a linear map as a subspace of its target](../../../modules/range-linear-map.md), for the image space.
- [Dimension of a finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimension.md), for the dimension of that image over the coefficient field.

## Proof depends on

- [Complex-linear maps preserving stability](complex-linear-preservers.md), for sufficiency of the stable-symbol alternative after extending scalars.
- Borcea–Brändén, Theorem 1.9, p. 8, the multivariate Hermite–Kakeya–Obreschkoff criterion for a real pencil in proper position; Lemma 3.2(i), p. 12, on the dimension of its stable image space.
- Borcea–Brändén, Proposition 4.1 and proof of Theorem 1.2, pp. 13–15: the intersection of the upper- and lower-half-plane stability classes and the reflected-symbol reduction.
- Borcea–Brändén, proof of Lemma 3.1 (v3, p. 12), used on pp. 14–15: for $W\in H^n$ and $h\in V_\kappa$, the ratio $h(z)/(z+W)^\kappa$ is bounded on the closed upper half-plane in every coordinate. This perturbation estimate shows that every nonzero element of the image is real stable before Lemma 3.2(i) is applied in the low-rank argument.

## Expansion

Formalize Definition 1.1, arXiv:0809.0401v3, p. 4, with $Q+iP$ in this order. State Theorem 1.2, p. 5, with all three alternatives, real scalars for the functionals and a simultaneous sign change only in the auxiliary variables.

## Related results

- [Subtracting a partial derivative preserves real stability](../sub-pderiv-2.md), a particular real stability preserver.

## Sources

- Julius Borcea and Petter Brändén, [*The Lee–Yang and Pólya–Schur programs. I. Linear operators preserving stability*](https://doi.org/10.1007/s00222-009-0189-3), *Inventiones Mathematicae* **177** (2009), no. 3, 541–569. Locators in the authors’ [arXiv:0809.0401v3](https://arxiv.org/pdf/0809.0401v3): degree bounds and zero-output convention, p. 2; upper half-plane, algebraic symbol and Definition 1.1, pp. 3–4; Theorem 1.2, p. 5; proof in §4, pp. 13–15.
