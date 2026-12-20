# Nevanlinna proximity to a target

For $f:\mathbb C\to E$ into a normed additive commutative group, the proximity to $a\in E$ at real radius parameter $r$ is the angular mean of $\log^+(1/\|f(re^{i\theta})-a\|)$. At the target $\infty$ it is the mean of $\log^+\|f(re^{i\theta})\|$. Here $\log^+t=\max(0,\log t)$, and inversion and the logarithm both take value zero at zero.

## Idea

At a finite target, distances between zero and one give positive contributions while distances greater than one give none. At infinity it is large norms, rather than small distances, that contribute.

## Statements

- [A circle average measuring approach](a-circle-average-measuring-approach.md) (`ValueDistribution.proximity`)

## In Mathlib

- [Bounding simultaneous positive logarithms of inverse distances to finitely many targets](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/ValueDistribution/SecondMainTheorem.lean#L57 "Real.exists_sum_posLog_inv_norm_sub_le") (`Mathlib/Analysis/Complex/ValueDistribution/SecondMainTheorem`, `Real.exists_sum_posLog_inv_norm_sub_le`)
