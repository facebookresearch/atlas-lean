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
- [Proper position of real polynomials in several variables](proper-position-in-several-variables.md)

## Proof depends on

- [Proper position in both orders forces proportionality](proper-position-in-both-orders.md), for a nonzero polynomial stable in both half-planes.
- [Dimension bound for a real subspace of stable polynomials](dimension-of-a-real-stable-subspace.md), for the low-dimensional range alternative.
- [Small perturbations of a translated product preserve stability](small-perturbations-of-a-translated-product.md), for the bounded perturbation used on the kernel of the map.
- [Complex-linear maps preserving stability](complex-linear-preservers.md), for sufficiency of the stable-symbol alternative after extending scalars.
- The real pencil criterion (Theorem 1.9): every nonzero polynomial in the real span of two real polynomials is real stable exactly when both polynomials are zero or they are in proper position in at least one order.
- Hurwitz’s theorem (Theorem 1.6): on a connected open domain, a locally uniform limit of nowhere-zero holomorphic functions is either nowhere zero or identically zero.
- In the proof of Theorem 1.2, the two closed classes of symbol slices, each including zero, are compared along a line segment. A nonzero polynomial stable in both the upper and lower half-planes is a complex multiple of a real stable polynomial (Proposition 4.1, intersection direction). The zero slice is allowed separately.
- The reflected-symbol reduction in §4 uses simultaneous negation of the input variables and the scalar $(-1)^{\sum_j\kappa_j}$. Real coefficients allow conjugation between the two half-planes.

## Expansion

Separate the passage from individual symbol slices to a single choice of half-plane from the case where the two classes meet. In that case distinguish the zero slice from a nonzero scalar multiple of a real stable polynomial, and use the perturbation estimate before applying the dimension bound. Keep the sign change in the auxiliary variables only.

## Related results

- [Subtracting a partial derivative preserves real stability](../sub-pderiv-2.md), a particular real stability preserver.

## Sources

- Julius Borcea and Petter Brändén, [*The Lee–Yang and Pólya–Schur programs. I. Linear operators preserving stability*](https://arxiv.org/pdf/0809.0401v3), arXiv:0809.0401v3 (13 March 2009), degree bounds and zero outputs, p. 2; upper half-plane, algebraic symbol and Definition 1.1, pp. 3–4; Theorem 1.2, p. 5; Theorem 1.6, p. 6; Theorem 1.9 and Corollary 1.10, p. 8; Lemmas 3.1 and 3.2(i), p. 12; Proposition 4.1 and the proof of Theorem 1.2, pp. 13–15. The [arXiv record](https://arxiv.org/abs/0809.0401v3) identifies this as the final version for *Inventiones Mathematicae* and gives the journal reference.
- [Journal edition](https://doi.org/10.1007/s00222-009-0189-3), *Inventiones Mathematicae* **177** (2009), no. 3, 541–569 (not read; unverified).
