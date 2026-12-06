/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# Measurability of the Gamma function

The real Gamma function `Real.Gamma` is differentiable, hence continuous, at every real number
that is not a nonpositive integer. A function continuous off a countable set is measurable, so
`Real.Gamma` is measurable. This makes parametric families built from it, such as the Beta law
with its normalizing constant `Γ(a) Γ(b) / Γ(a + b)`, measurable in their parameters.

## Main results

* `Real.measurable_Gamma`.
-/

@[expose] public section

/-- The real Gamma function is measurable: it is continuous off the nonpositive integers, a
countable set. -/
@[fun_prop]
theorem Real.measurable_Gamma : Measurable Real.Gamma := by
  refine measurable_of_countable_not_continuousAt
    ((Set.countable_range fun n : ℕ ↦ -(n : ℝ)).mono fun s hs ↦ ?_)
  by_contra h
  exact hs (Real.differentiableAt_Gamma fun m hm ↦ h ⟨m, hm.symm⟩).continuousAt
