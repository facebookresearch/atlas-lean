# Flat base change for sections of the structure sheaf

Let $X\to S$ and $T\to S$ be morphisms of schemes, with $T\to S$ flat. Write
$p:Y\to X$ and $q:Y\to T$ for the projections of $Y=X\times_S T$. Choose affine
opens $W\subseteq S$ and $V\subseteq T$ and a quasi-compact, quasi-separated open
$U\subseteq X$ such that both $U$ and $V$ map into $W$. Set $D=p^{-1}(U)\cap q^{-1}(V)$.
Writing $\Gamma$ for sections of the respective structure sheaves, the canonical map

$$
\Gamma(U)\otimes_{\Gamma(W)}\Gamma(V)\longrightarrow\Gamma(D),
\qquad a\otimes b\longmapsto (p^*a)|_D\,(q^*b)|_D
$$

is an isomorphism of rings.

## Sources

- Mathlib, [AlgebraicGeometry.isIso_pushoutSection_of_isQuasiSeparated_of_flat_right](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Morphisms/Flat.lean#L449-L460)
  and [AlgebraicGeometry.pushoutSection](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Morphisms/Flat.lean#L218-L228).
- The Stacks Project, online edition of 19 December 2026, [Lemma 30.5.2(2), Tag 02KH](https://stacks.math.columbia.edu/tag/02KH),
  degree zero for the structure sheaf over affine bases (not read; unverified)
- Michel Brion, [*Some structure theorems for algebraic groups*](https://arxiv.org/abs/1509.03059v3),
  2015 Clifford Lectures, version of 12 December 2016, for a quasi-compact separated
  scheme over a field and extension of scalars to an algebra over that field:
  conventions on p. 4 and Lemma 2.3.3, p. 11 (not read; unverified)
