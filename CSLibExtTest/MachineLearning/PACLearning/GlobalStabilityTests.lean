/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.PACLearning.GlobalStability

/-!
# Global stability and list replicability tests

On the two-point domain `Bool`: the empty class has `ρ = ⊤` and `LR = 0`; a constant learning
rule is `1`-globally stable for every class; the class `{id}` has `ρ = 1` and `LR = 1`, so both
finite-class bounds are attained; and the class `{id, not}` has `ρ ≥ 1 / 2` and `LR ≤ 2`.
-/

namespace Cslib.MachineLearning.PACLearning

open MeasureTheory Set
open scoped ENNReal

/-- The empty class has global stability parameter `⊤`: no distribution is realizable. -/
example : globalStabilityParameter (∅ : ConceptClass Bool Bool) = ⊤ := by
  have h := inv_card_le_globalStabilityParameter (∅ : Finset (Bool → Bool))
  simpa using h

/-- The empty class has list replicability number `0`. -/
example : listReplicabilityNumber (∅ : ConceptClass Bool Bool) = 0 := by
  have h := listReplicabilityNumber_le_card (∅ : Finset (Bool → Bool))
  simpa using h

/-- A constant learning rule is `1`-globally stable for every class. -/
example (H : ConceptClass Bool Bool) (n : ℕ) (h : Bool → Bool) :
    IsGloballyStable H 1 (fun _ : LabeledSample Bool Bool n => h) := by
  intro D _ _
  exact ⟨h, by simp⟩

/-- Under the point mass at `(true, true)`, the identity has error `0`, so that distribution is
realizable by `{id}`. -/
private theorem optimalError_dirac_id :
    optimalError (Measure.dirac ((true, true) : Bool × Bool)) ({id} : ConceptClass Bool Bool) = 0 :=
  by simp [optimalError, error]

/-- The class `{id}` has global stability parameter exactly `1`. -/
example : globalStabilityParameter ({id} : ConceptClass Bool Bool) = 1 := by
  refine le_antisymm (sSup_le fun η hη => ?_) ?_
  · obtain ⟨n, A, hA⟩ := hη 1 one_pos
    obtain ⟨h, -, hle⟩ := hA (Measure.dirac (true, true)) optimalError_dirac_id
    exact hle.trans prob_le_one
  · have h := inv_card_le_globalStabilityParameter ({id} : Finset (Bool → Bool))
    simpa using h

/-- The class `{id}` has list replicability number exactly `1`: a list of length `0` never holds
the output. -/
example : listReplicabilityNumber ({id} : ConceptClass Bool Bool) = 1 := by
  refine le_antisymm ?_ (le_iInf₂ fun L hL => ?_)
  · have h := listReplicabilityNumber_le_card ({id} : Finset (Bool → Bool))
    simpa using h
  · rcases Nat.eq_zero_or_pos L with rfl | hL0
    · exfalso
      obtain ⟨A, hA⟩ := hL 1 one_pos
      obtain ⟨n, hn⟩ := hA (1 / 2) (by norm_num)
      obtain ⟨hs, -, hle⟩ := hn (Measure.dirac (true, true)) optimalError_dirac_id
      have hempty : {S : LabeledSample Bool Bool n | A n S ∈ range hs} = ∅ := by
        ext S
        simp
      rw [hempty, measure_empty] at hle
      norm_num at hle
    · exact_mod_cast hL0

/-- The class `{id, not}` has `ρ ≥ 1 / 2` and `LR ≤ 2`. -/
example : (2 : ℝ≥0∞)⁻¹ ≤ globalStabilityParameter ({id, not} : ConceptClass Bool Bool) ∧
    listReplicabilityNumber ({id, not} : ConceptClass Bool Bool) ≤ 2 := by
  have hne : (id : Bool → Bool) ≠ not := fun h => by simpa using congrFun h true
  have hcard : ({id, not} : Finset (Bool → Bool)).card = 2 := Finset.card_pair hne
  have h1 := inv_card_le_globalStabilityParameter ({id, not} : Finset (Bool → Bool))
  have h2 := listReplicabilityNumber_le_card ({id, not} : Finset (Bool → Bool))
  rw [hcard] at h1 h2
  push_cast at h1 h2
  exact ⟨by simpa using h1, by simpa using h2⟩

end Cslib.MachineLearning.PACLearning
