# Operator norm of a bounded linear map

Let $E,F$ be seminormed spaces over nontrivially normed fields, and $T:E→F$ a continuous semilinear map for an isometric scalar-field homomorphism. The nonnegative operator norm of $T$ is the infimum of all nonnegative real constants $c$ for which $‖Tx‖≤c‖x‖$ for every $x∈E$. Ordinary continuous linear maps are the identity-scalar case.

## Idea

The bound is uniform over all inputs; bounding $Tx$ at just one vector does not control this norm. A candidate vector with a large ratio $‖Tx‖/‖x‖$ rules out every smaller constant.

## Statements

- [The operator norm as the infimum of uniform bounds](the-operator-norm-as-the-infimum-of-uniform-boun.md) (`ContinuousLinearMap.nnNorm_def`)

## In Mathlib

- [`ContinuousLinearMap.le_opNorm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Operator/Basic.lean#L233 "ContinuousLinearMap.le_opNorm") — the operator norm bounds each individual value (`Mathlib/Analysis/Normed/Operator/Basic`).
- [`ContinuousLinearMap.isBigOWith_id`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Operator/Asymptotics.lean#L31 "ContinuousLinearMap.isBigOWith_id") — the same norm controls an asymptotic bound (`Mathlib/Analysis/Normed/Operator/Asymptotics`).
- [`LinearIsometry.postcomp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Operator/NormedSpace.lean#L65 "LinearIsometry.postcomp") — postcomposition by a linear isometry preserves the operator norm (`Mathlib/Analysis/Normed/Operator/NormedSpace`).
- [`ContinuousLinearMap.opNorm_prod`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Operator/Prod.lean#L52 "ContinuousLinearMap.opNorm_prod") — the operator norm of a pair of maps into a product (`Mathlib/Analysis/Normed/Operator/Prod`).
