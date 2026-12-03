/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.ReturnDistribution
import Mathlib.Tactic.NormNum

/-! # Tests for state–action return distributions -/

open Cslib.Algorithms.Lean.MarkovDecision MeasureTheory
open scoped ENNReal

namespace CSLibExtTest.Algorithms.Lean.MDP.ReturnDistribution

private def returns (s a : Bool) : ℝ :=
  if s then (if a then 3 else 2) else (if a then 1 else -1)

private noncomputable def laws : ReturnDistribution Bool Bool :=
  ReturnDistribution.deterministic returns

private theorem secondMoment : laws.HasFiniteMoment 2 :=
  ReturnDistribution.hasFiniteMoment_deterministic returns (by norm_num) ENNReal.ofNat_lt_top

private theorem firstMoment : laws.HasFiniteMoment 1 := secondMoment.mono le_rfl (by norm_num)

-- The mean uses both indices and is the signed return, not its absolute value.
example : laws.mean false false = -1 ∧ laws.mean false true = 1 ∧ laws.mean true false = 2 := by
  simp [laws, returns]

-- Rewriting a family equality under `mean` needs no integrability witness.
example (η ν : ReturnDistribution Bool Bool) (h : η = ν) (s a : Bool) :
    η.mean s a = ν.mean s a := by
  rw [h]

example (η : ReturnDistribution Bool Bool) (s a : Bool)
    (h : ¬ Integrable (id : ℝ → ℝ) (η s a : Measure ℝ)) : η.mean s a = 0 :=
  integral_undef h

-- The jump includes the atom at the threshold; the other component is still below its jump.
example : laws.cdf true true 2 = 0 ∧ laws.cdf true true 3 = 1 ∧ laws.cdf true false 2 = 1 := by
  norm_num [laws, returns]

example : ∀ s a, Integrable (fun x : ℝ ↦ |x| ^ ((2 : ℝ≥0∞).toReal)) (laws s a : Measure ℝ) :=
  (laws.hasFiniteMoment_iff_integrable_abs_rpow (by norm_num) ENNReal.ofNat_lt_top).mp secondMoment

example : ∀ s a, Integrable (id : ℝ → ℝ) (laws s a : Measure ℝ) :=
  laws.hasFiniteMoment_one_iff.mp firstMoment

-- Even a bounded family cannot use the excluded endpoint exponents in this moment API.
example : ¬ laws.HasFiniteMoment ∞ := by simp [ReturnDistribution.HasFiniteMoment]

example : ¬ laws.HasFiniteMoment 0 := by simp [ReturnDistribution.HasFiniteMoment]

end CSLibExtTest.Algorithms.Lean.MDP.ReturnDistribution
