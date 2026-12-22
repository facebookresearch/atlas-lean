# A circle average measuring approach

For $f:\mathbb C\to E$ into a normed additive commutative group, the proximity to $a\in E$ at real radius parameter $r$ is the angular mean of $\log^+(1/\|f(re^{i\theta})-a\|)$. At the target $\infty$ it is the mean of $\log^+\|f(re^{i\theta})\|$. Here $\log^+t=\max(0,\log t)$, and inversion and the logarithm both take value zero at zero.

Source: Mathlib, [`ValueDistribution.proximity`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/ValueDistribution/Proximity/Basic.lean#L51 "ValueDistribution.proximity").
