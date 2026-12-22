# Normed vector spaces and scalar multiplication

Given a normed field $K$ and a seminormed additive commutative group $E$, a normed space structure is a $K$-module structure satisfying $‖a⋅x‖≤‖a‖‖x‖$ for every scalar $a$ and vector $x$. The underlying seminorm need not separate points.

## Idea

Nonzero scalars have inverses. Applying the inequality to the inverse action gives the reverse bound and hence exact scaling by the scalar norm.

## Statements

- [A module structure compatible with a seminormed group](a-module-structure-compatible-with-a-seminormed.md) (`NormedSpace`)
- [The metric induced by a norm](norm-induced-metric.md) (`NormedAddCommGroup.ofCore`). This constructs the underlying metric from a vector space norm.

## In Mathlib

- [Normalisation over real- or complex-like scalars](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Module/RCLike/Basic.lean#L46 "norm_smul_inv_norm") (`Analysis/Normed/Module/RCLike/Basic`)
- [Scaling by a nonnegative real scalar](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Module/RCLike/Real.lean#L45 "norm_smul_of_nonneg") (`Analysis/Normed/Module/RCLike/Real`)
- [Transport of a normed space structure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Module/TransferInstance.lean#L45 "AddEquiv.normedSpace") (`Analysis/Normed/Module/TransferInstance`)
- [How the norm scales along a line through the origin](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Module/Span.lean#L38 "LinearMap.toSpanSingleton_homothety") (`Analysis/Normed/Module/Span`)
- [A submodule inherits the ambient norm](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Group/Submodule.lean#L35 "Submodule.norm_coe") (`Analysis/Normed/Group/Submodule`)
