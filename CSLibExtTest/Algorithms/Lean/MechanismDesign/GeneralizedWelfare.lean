/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare
import Mathlib.Tactic.FinCases
meta import CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare

/-!
# Tests for the generalized-welfare single-agent mechanism

Two types and two outcomes `A = 0`, `B = 1` over `ℚ`. Type `0` has utilities `(0, 1)`,
type `1` has utilities `(0, 3)`, and the silent agents value the outcomes `(2, 0)`, so the
objective rows are `(2, 1)` and `(2, 3)`. The prior is uniform.
-/

namespace CSLibExtTest.Algorithms.Lean.MechanismDesign.GeneralizedWelfare

open CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare

/-- The worked instance, with threshold `5 / 2`. -/
def inst : Instance ℚ 2 1 :=
  ⟨![![0, 1], ![0, 3]], ![2, 0], ![1 / 2, 1 / 2], 5 / 2⟩

/-- The same tables with the unattainable threshold `3`. -/
def instHigh : Instance ℚ 2 1 :=
  { inst with threshold := 3 }

theorem inst_prior_nonneg : ∀ θ, 0 ≤ inst.prior θ := by
  intro θ; fin_cases θ <;> simp [inst]

theorem instHigh_prior_nonneg : ∀ θ, 0 ≤ instHigh.prior θ :=
  inst_prior_nonneg

/-! The rowwise choice: `A` for type `0`, `B` for type `1`; payments `2` and `0`. -/

example : chosen inst 0 = 0 := by decide +kernel
example : chosen inst 1 = 1 := by decide +kernel
example : (mechanism inst).pay 0 = 2 := by decide +kernel
example : (mechanism inst).charge 1 = 0 := by decide +kernel

/-! Executable behavior and the exact operation count `(n * m + 1, n * (m + 1) + 2 * n)`. -/

#guard samdDecide inst
#guard !samdDecide instHigh
#guard (samdDecideT inst).ret
#guard (samdDecideT inst).time == (3, 8)
#guard (mechanismT inst).time == (2, 4)

example : (samdDecideT inst).time = (3, 8) := samdDecideT_time inst

/-! The decision equivalence in both directions on concrete inputs. -/

example : SAMDYes inst :=
  (samdDecide_eq_true_iff inst inst_prior_nonneg).mp (by decide +kernel)

/-- No nonmanipulable mechanism, with any payments, reaches expected objective `3`. -/
example : ¬ SAMDYes instHigh := fun h => by
  have := (samdDecide_eq_true_iff instHigh instHigh_prior_nonneg).mpr h
  revert this; decide +kernel

/-! Tie handling: on a constant row the scan returns the first outcome. -/

example : firstArgmax (fun _ : Fin 4 => (7 : ℚ)) = 0 := by decide +kernel
example : firstArgmax (![1, 3, 3, 2] : Fin 4 → ℚ) = 1 := by decide +kernel

/-- Exercise: dropping the silent-agent transfer breaks nonmanipulability. Type `0` truthfully
gets `A` and utility `0`; reporting type `1` gets `B` and utility `1`. -/
example : ¬ IsNonmanipulable inst.u (withoutTransfer (chosen inst)) := by
  intro h
  have h01 := h 0 1
  revert h01
  decide +kernel

/-- With the transfer, the same deviation is unprofitable: `0 + 2 ≥ 1 + 0`. -/
example : IsNonmanipulable inst.u (mechanism inst) := mechanism_isNonmanipulable inst

/-! Objective supplied as a table. -/

/-- The objective table of `inst`, `g θ o = u θ o + v o`. -/
def gInst : GInstance ℚ 2 1 :=
  ⟨inst.u, ![![2, 1], ![2, 3]], inst.prior, inst.threshold⟩

#guard checkGeneralizedWelfare gInst.u gInst.g 0
#guard checkGeneralizedWelfare gInst.u gInst.g 1
#guard samdDecideG gInst 0
example : recoverV gInst.u gInst.g 1 = inst.v := by decide +kernel

/-- A table that is not a generalized social welfare function for `inst.u`: the difference
`g - u` at outcome `B` is `1` for type `0` and `2` for type `1`. -/
def gBad : GInstance ℚ 2 1 :=
  ⟨inst.u, ![![2, 2], ![2, 5]], inst.prior, 0⟩

example : ¬ IsGeneralizedWelfare gBad.u gBad.g := by
  rw [← checkGeneralizedWelfare_iff _ _ 0]
  decide +kernel

/-- Off the promise the total decision procedure answers `false` even at threshold `0`. -/
example : samdDecideG gBad 0 = false := by decide +kernel

/-- Incentives do not depend on the promise. -/
example : IsNonmanipulable gBad.u (mechanism (gBad.toInstance 0)) :=
  mechanism_toInstance_isNonmanipulable gBad 0

/-! Real-valued instances and the dominant-strategy bridge. -/

example (I : Instance ℝ 3 2) :
    MathlibExt.GameTheory.MechanismDesign.IsDominantStrategyIncentiveCompatible
      (ι := Unit) (Θ := fun _ => Fin 3) (O := Fin 3 × ℝ)
      (fun _ θ x => I.u θ x.1 + x.2)
      (fun θ => ((mechanism I).outcome (θ ()), (mechanism I).pay (θ ()))) :=
  (isNonmanipulable_iff_isDominantStrategyIncentiveCompatible I.u (mechanism I)).mp
    (mechanism_isNonmanipulable I)

/-- Off the welfare promise the constant rule selecting `A` is still truthful and reaches the
threshold. Thus the table yes-predicate need not agree with the promise-checking algorithm. -/
example : gBad.SAMDYes := by
  refine ⟨⟨fun _ => 0, fun _ => 0⟩, ?_, ?_⟩
  · intro θ θ'; exact le_rfl
  · decide +kernel

/-- One negative type weight reverses the ranking of outcomes scored `0` and `1`. -/
private def signedInput : GInstance ℚ 1 1 := ⟨![![0, 1]], ![![0, 1]], ![-1], 0⟩

example : IsGeneralizedWelfare signedInput.u signedInput.g ∧
    samdDecideG signedInput 0 = false ∧ signedInput.SAMDYes := by
  refine ⟨(checkGeneralizedWelfare_iff _ _ 0).mp (by decide +kernel), by decide +kernel,
    ⟨fun _ => 0, fun _ => 0⟩, ?_, ?_⟩
  · intro θ θ'; exact le_rfl
  · decide +kernel

/-- The weighted score of a constant one is two at weight two, but one under the normalized
single-type prior. The threshold two distinguishes the two calculations. -/
example :
    let j : GInstance ℚ 1 0 := ⟨![![0]], ![![1]], ![2], 2⟩
    samdDecideG j 0 = true ∧ samdDecideG { j with prior := ![1] } 0 = false := by
  decide +kernel

end CSLibExtTest.Algorithms.Lean.MechanismDesign.GeneralizedWelfare
