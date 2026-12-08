/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.PCP.TwoProverGame
import Mathlib.Tactic.NormNum

/-! # Tests for two-prover games -/

namespace Cslib.Complexity.PCP

open Cslib.Crypto.Framework (twoPoint winProb winProb_pure winProb_twoPoint_bind)

private noncomputable def reject : TwoProverGame Unit Unit Bool Bool where
  questionLaw := PMF.pure ((), ())
  accept := fun _ _ _ _ => false

private noncomputable def onlyTrue : TwoProverGame Unit Unit Bool Bool where
  questionLaw := PMF.pure ((), ())
  accept := fun _ _ a b => a && b

private def yes : (Unit → Bool) × (Unit → Bool) := (fun _ => true, fun _ => true)
private def no : (Unit → Bool) × (Unit → Bool) := (fun _ => false, fun _ => true)

private theorem reject_score (σ : (Unit → Bool) × (Unit → Bool)) : reject.successProb σ = 0 := by
  rw [reject.successProb_of_questionLaw_eq_pure σ ((), ()) rfl]
  rfl

private theorem onlyTrue_score (σ : (Unit → Bool) × (Unit → Bool)) :
    onlyTrue.successProb σ = if σ.1 () && σ.2 () then 1 else 0 := by
  rw [onlyTrue.successProb_of_questionLaw_eq_pure σ ((), ()) rfl]
  rfl

example : reject.value = 0 := by
  obtain ⟨σ, hσ⟩ := reject.isGreatest_successProb.1
  exact hσ.symm.trans (reject_score σ)

private theorem onlyTrue_value : onlyTrue.value = 1 := by
  obtain ⟨⟨σ, hσ⟩, hmax⟩ := onlyTrue.isGreatest_successProb
  apply le_antisymm
  · rw [← hσ, onlyTrue_score]
    split <;> norm_num
  · have h : onlyTrue.successProb yes = 1 := by rw [onlyTrue_score]; rfl
    rw [← h]
    exact hmax (Set.mem_range_self yes)

-- Compute the mixed score from the two point-mass experiments, not from the maximum theorem.
private theorem half_score :
    winProb ((twoPoint yes no).bind fun σ => onlyTrue.questionLaw.map fun q =>
      onlyTrue.accept q.1 q.2 (σ.1 q.1) (σ.2 q.2)) = 1 / 2 := by
  rw [winProb_twoPoint_bind]
  have acceptYes : (onlyTrue.questionLaw.map fun q =>
      onlyTrue.accept q.1 q.2 (yes.1 q.1) (yes.2 q.2)) = PMF.pure true := by
    change (PMF.pure ((), ())).map _ = _
    rw [PMF.pure_map]
    rfl
  have rejectNo : (onlyTrue.questionLaw.map fun q =>
      onlyTrue.accept q.1 q.2 (no.1 q.1) (no.2 q.2)) = PMF.pure false := by
    change (PMF.pure ((), ())).map _ = _
    rw [PMF.pure_map]
    rfl
  rw [acceptYes, rejectNo]
  norm_num

example :
    winProb ((twoPoint yes no).bind fun σ => onlyTrue.questionLaw.map fun q =>
      onlyTrue.accept q.1 q.2 (σ.1 q.1) (σ.2 q.2)) < onlyTrue.value := by
  rw [half_score, onlyTrue_value]
  norm_num

-- Client: the same mixed strategy is bounded by the public shared-randomness maximum.
example :
    winProb ((twoPoint yes no).bind fun σ => onlyTrue.questionLaw.map fun q =>
      onlyTrue.accept q.1 q.2 (σ.1 q.1) (σ.2 q.2)) ≤ onlyTrue.value :=
  onlyTrue.isGreatest_shared_randomness.2 (Set.mem_range_self (twoPoint yes no))

-- Client: the bundled value theorem yields an optimal deterministic pair.
example : ∃ σ, onlyTrue.successProb σ = onlyTrue.value :=
  onlyTrue.isGreatest_successProb_and_shared_randomness.1.1

end Cslib.Complexity.PCP
