---
declaration: theorem
---

# Norm of orthogonal Hilbert block amplifications

Let $H$ be a complex Hilbert space, $M_h$ a finite family of pairwise orthogonal closed subspaces, $P_h$ their orthogonal projections, and $U:H\to H$ a complex-linear isometry. For common finite matrix shapes $A_h\in\mathbb C^{r\times c}$, define $L:H^c\to H^r$ by $(Lx)_a=\sum_{h,b}A_h(a,b)UP_hx_b$, using Hilbert sum norms. Then $\|L\|=\max_{h:M_h\ne0}\|A_h\|_{\mathrm{op}}$, with value zero if every $M_h=0$.

## Proof sketch

For each input and block, take the finite-dimensional span of its projected components and expand in a finite orthonormal basis. The scalar matrix inequality in each basis coordinate gives the upper bound; squared norms add across orthogonal blocks. The common isometry preserves those norms. For a nonzero block choose a unit vector in it. Restricting to inputs $x_b=z_bu$ and taking the output coefficient along $Uu$ recovers $A_h$, giving the reverse inequality by Cauchy–Schwarz. This also proves the scalar-matrix amplification formula on an infinite Hilbert factor.

## Depends on

- [Finite Hilbert projective matrix norm](../matrix-and-hilbert-foundations/finite-hilbert-projective-matrix-norm.md)
- [Real and complex Hilbert spaces](../../../../../hilbert-spaces/hilbert-space.md)
- [A complete subspace has an orthogonal projection](../../../../../hilbert-spaces/of-complete-space.md)

## Proof depends on

- [Every finite-dimensional real or complex inner product space has an orthonormal basis](../../../../../hilbert-spaces/orthonormal-basis-existence-finite-dimensional.md)
- [Orthogonal projections are contractions](../../../../../hilbert-spaces/orthogonal-projections/orthogonal-projection-norm-bound.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Sources

- A. Szankowski, B(H) does not have the approximation property, Acta Mathematica 147 (1981), 89–108 — [source edition](https://doi.org/10.1007/BF02392870), Finite orthogonal-tail blocks in(4.6)–(4.8), printed p103; orthogonal block identity(5.9), p107; Hilbert amplification extension proved here by finite-dimensional coordinates.
