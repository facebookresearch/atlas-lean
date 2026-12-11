/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ReturnDistribution
public import MathlibExt.Probability.CramerDistance

/-!
# The supremum Cramér metric on return-distribution functions

For return-distribution functions `η, μ`, the supremum Cramér metric `supCramerDistance η μ` is
the supremum, over all state–action pairs, of the Cramér distances
`MathlibExt.Probability.CramerDistance.cramerDistance` of their components. It lies in `[0, ∞]`.

## Main statements

* `ReturnDistribution.supCramerDistance_self`, `ReturnDistribution.supCramerDistance_comm`,
  `ReturnDistribution.supCramerDistance_triangle` and
  `ReturnDistribution.eq_of_supCramerDistance_eq_zero`: the supremum Cramér metric is an
  extended metric on return-distribution functions. Each follows componentwise from the
  corresponding property of the Cramér distance.

## References

* M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical
  Distributional Reinforcement Learning*, AISTATS 2018, arXiv:1802.08163v1, Section 4.1,
  Definition 3.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory MathlibExt.Probability.CramerDistance
open scoped ENNReal

namespace Cslib.Algorithms.Lean.MarkovDecision

namespace ReturnDistribution

variable {S A : Type*}

/-- **Supremum Cramér metric.** Let $\mathcal{X}$ and $\mathcal{A}$ be sets of states and actions,
not necessarily finite or nonempty. For return-distribution functions $\eta$ and $\mu$, the
supremum Cramér metric is
$\bar\ell_2(\eta, \mu) = \sup_{(x, a) \in \mathcal{X} \times \mathcal{A}}
\ell_2(\eta^{(x,a)}, \mu^{(x,a)}) \in [0, \infty]$, where $\ell_2$ is the Cramér distance; the
supremum is taken in $[0, \infty]$, so it is $0$ when there is no state–action pair.

The component distances are those of the distribution functions `η.cdf x a` and `μ.cdf x a`
(`cramerDistance_apply`).

Source: M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of
Categorical Distributional Reinforcement Learning*, AISTATS 2018, arXiv:1802.08163v1, Section 4.1,
Definition 3 (p. 5): "Further, the supremum-Cramér metric $\bar\ell_2$ is defined between two
distribution functions $\eta, \mu \in \mathscr{P}(\mathbb{R})^{\mathcal{X} \times \mathcal{A}}$ by
$\bar\ell_2(\eta, \mu) = \sup_{(x,a) \in \mathcal{X} \times \mathcal{A}}
\ell_2(\eta^{(x,a)}, \mu^{(x,a)})$." The source takes finite sets of states and actions
(Section 2.1). -/
noncomputable def supCramerDistance (η μ : ReturnDistribution S A) : ℝ≥0∞ :=
  ⨆ (x : S) (a : A), cramerDistance (η x a) (μ x a)

-- The Cramér distance of two components, through the distribution functions of the
-- return-distribution functions.
theorem cramerDistance_apply (η μ : ReturnDistribution S A) (x : S) (a : A) :
    cramerDistance (η x a) (μ x a) = eLpNorm (fun t ↦ η.cdf x a t - μ.cdf x a t) 2 volume :=
  rfl

/-- **The supremum Cramér metric vanishes on the diagonal.** For every return-distribution
function $\eta$, $\bar\ell_2(\eta, \eta) = 0$.

Source: M. Rowland et al., *An Analysis of Categorical Distributional Reinforcement Learning*,
AISTATS 2018, arXiv:1802.08163v1, Section 4.1, Definition 3, which calls $\bar\ell_2$ a
metric. -/
theorem supCramerDistance_self (η : ReturnDistribution S A) : supCramerDistance η η = 0 := by
  simp [supCramerDistance, cramerDistance_self]

/-- **Symmetry of the supremum Cramér metric.** For return-distribution functions $\eta$ and
$\mu$, $\bar\ell_2(\eta, \mu) = \bar\ell_2(\mu, \eta)$.

Source: M. Rowland et al., *An Analysis of Categorical Distributional Reinforcement Learning*,
AISTATS 2018, arXiv:1802.08163v1, Section 4.1, Definition 3, which calls $\bar\ell_2$ a
metric. -/
theorem supCramerDistance_comm (η μ : ReturnDistribution S A) :
    supCramerDistance η μ = supCramerDistance μ η := by
  simp only [supCramerDistance, cramerDistance_comm (η _ _)]

/-- **Triangle inequality for the supremum Cramér metric.** For return-distribution functions
$\eta$, $\mu$ and $\nu$, $\bar\ell_2(\eta, \nu) \le \bar\ell_2(\eta, \mu) + \bar\ell_2(\mu, \nu)$,
in $[0, \infty]$.

Source: M. Rowland et al., *An Analysis of Categorical Distributional Reinforcement Learning*,
AISTATS 2018, arXiv:1802.08163v1, Section 4.1, Definition 3, which calls $\bar\ell_2$ a
metric. -/
theorem supCramerDistance_triangle (η μ ν : ReturnDistribution S A) :
    supCramerDistance η ν ≤ supCramerDistance η μ + supCramerDistance μ ν := by
  refine iSup₂_le fun x a ↦ (cramerDistance_triangle _ (μ x a) _).trans ?_
  exact add_le_add (le_iSup₂ (f := fun x a ↦ cramerDistance (η x a) (μ x a)) x a)
    (le_iSup₂ (f := fun x a ↦ cramerDistance (μ x a) (ν x a)) x a)

/-- **The supremum Cramér metric separates return-distribution functions.** For
return-distribution functions $\eta$ and $\mu$, if $\bar\ell_2(\eta, \mu) = 0$ then $\eta = \mu$.

Source: M. Rowland et al., *An Analysis of Categorical Distributional Reinforcement Learning*,
AISTATS 2018, arXiv:1802.08163v1, Section 4.1, Definition 3, which calls $\bar\ell_2$ a
metric. -/
theorem eq_of_supCramerDistance_eq_zero {η μ : ReturnDistribution S A}
    (h : supCramerDistance η μ = 0) : η = μ := by
  funext x a
  refine eq_of_cramerDistance_eq_zero (le_antisymm ?_ bot_le)
  exact h ▸ le_iSup₂ (f := fun x a ↦ cramerDistance (η x a) (μ x a)) x a

end ReturnDistribution

end Cslib.Algorithms.Lean.MarkovDecision
