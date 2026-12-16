/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ReturnDistribution
public import MathlibExt.Probability.QuantileProjection

/-!
# The quantile projection of a return-distribution function

The quantile projection of a Borel probability measure on `ℝ` onto `N` quantile midpoints
(`MathlibExt.Probability.QuantileProjection.quantileProj`) acts componentwise on
return-distribution functions.

## Main definitions

* `ReturnDistribution.quantileProjection`: the quantile projection of each component of a
  return-distribution function.

## References

* W. Dabney, M. Rowland, M. G. Bellemare and R. Munos, *Distributional Reinforcement Learning
  With Quantile Regression*, AAAI 2018, Proposition 2.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision.ReturnDistribution

open MathlibExt.Probability.QuantileProjection

variable {S A : Type*}

/-- **Quantile projection of a return-distribution function.** Let $\mathcal{X}$ and $\mathcal{A}$
be sets of states and actions, not necessarily finite or nonempty, and let $N \ge 1$ be an integer.
The quantile projection acts componentwise on return-distribution functions: for
$\eta \in \mathscr{P}(\mathbb{R})^{\mathcal{X} \times \mathcal{A}}$, $\Pi_{W_1} \eta$ is the
return-distribution function with $(\Pi_{W_1} \eta)^{(x,a)} = \Pi_{W_1} \eta^{(x,a)}$ for every
state–action pair $(x, a)$, where $\Pi_{W_1}$ on the right is the quantile projection of a Borel
probability measure on $\mathbb{R}$ onto $N$ quantile midpoints (`quantileProj`).

Source: W. Dabney, M. Rowland, M. G. Bellemare and R. Munos, *Distributional Reinforcement Learning
With Quantile Regression*, AAAI 2018, Proposition 2 (p. 2896). The paper takes countable state and
action spaces and value distributions with finite moments (p. 2894), and projects distributions
with bounded first moment (p. 2895); the definition here drops those restrictions. In the paper's
setting: "Let $\Pi_{W_1}$ be the quantile projection defined as above, and when applied to value
distributions gives the projection for each state-value distribution." -/
noncomputable def quantileProjection (N : ℕ) [NeZero N] (η : ReturnDistribution S A) :
    ReturnDistribution S A :=
  fun s a ↦ quantileProj N (η s a)

@[simp] theorem quantileProjection_apply (N : ℕ) [NeZero N] (η : ReturnDistribution S A) (s : S)
    (a : A) : η.quantileProjection N s a = quantileProj N (η s a) :=
  rfl

end Cslib.Algorithms.Lean.MarkovDecision.ReturnDistribution
