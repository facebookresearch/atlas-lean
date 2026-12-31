# A lower bound on the adjoint gives a linear right inverse of controlled norm

Let $X$ and $V$ be finite-dimensional real inner product spaces, let $S:X\to V$ be linear with adjoint $S^*:V\to X$, and let $c>0$ satisfy $\|S^*u\|\ge c\|u\|$ for every $u\in V$.

**Lemma.** The map $SS^*:V\to V$ is invertible, and $R=S^*(SS^*)^{-1}:V\to X$ is linear with

$$
SRu=u\qquad\text{and}\qquad \|Ru\|\le\frac{\|u\|}{c}\qquad(u\in V).
$$

## Depends on

- [Finite-dimensional vector space](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Positive-definite real or complex inner product](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/complex-inner-product-and-its-induced-norm.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../../../operator-theory/bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md), for $\langle Sx,u\rangle=\langle x,S^*u\rangle$ in finite dimension.

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md), for $\langle w,SS^*w\rangle\le\|w\|\,\|SS^*w\|$.
- [Rank–nullity theorem](../../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md), for an injective linear map from $V$ to itself being surjective.
- The adjoint identities $\langle S^*u,x\rangle=\langle u,Sx\rangle$ and $\langle x,S^*u\rangle=\langle Sx,u\rangle$ (Mathlib, `LinearMap.adjoint_inner_left`, `LinearMap.adjoint_inner_right`), and $\langle v,v\rangle=\|v\|^2$ (Mathlib, `real_inner_self_eq_norm_sq`).
- A bijective linear map is a linear equivalence (Mathlib, `LinearEquiv.ofBijective`), with $T(T^{-1}u)=u$ (Mathlib, `LinearEquiv.apply_symm_apply`).
- For nonnegative reals, $a^2\le b^2$ gives $a\le b$ (Mathlib, `sq_le_sq₀`).

## Expansion

- Formalize the lemma.

## Sources

- Derived here.
