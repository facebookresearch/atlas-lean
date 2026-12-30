# Stable lifts with a prescribed relative error

Let $X$ and $V$ be finite-dimensional real inner product spaces, let $S:X\to V$ be linear and let $S^*:V\to X$ be its adjoint. Write $\|\cdot\|$ for the norm from each inner product. Fix real constants $C>0$ and $0\le\eta<1$.

The following are equivalent:

1. For every $u\in V$ there is a $z\in X$ with $\|z\|\le C\|u\|$ and $\|u-Sz\|\le\eta\|u\|$. The choice of $z$ need not be linear in $u$.
2. For every $u\in V$,

    $$
    \langle SS^*u,u\rangle_V\ge \frac{(1-\eta)^2}{C^2}\,\|u\|^2.
    $$

3. There is a linear map $R:V\to X$ with $SRu=u$ and $\|Ru\|\le C\|u\|/(1-\eta)$ for every $u\in V$.

## Depends on

- [Finite-dimensional vector space](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Positive-definite real or complex inner product](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/complex-inner-product-and-its-induced-norm.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../../../operator-theory/bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Rank–nullity theorem](../../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md)

## Expansion

The norm bound for a linear right inverse in terms of a lower bound on the adjoint.

## Sources

- Mathlib, [the adjoint of a bounded operator](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L108-L116), for the adjoint convention only. The equivalence is derived here.
