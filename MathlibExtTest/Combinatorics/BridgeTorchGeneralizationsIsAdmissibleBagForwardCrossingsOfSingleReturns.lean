/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.BridgeTorchGeneralizationsIsAdmissibleBagForwardCrossingsOfSingleReturns
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Combinatorics.BridgeTorchGeneralizationsIsAdmissibleBagForwardCrossingsOfSingleReturns

open MetaMathlibExt.BridgeTorchGeneralizations

-- A single three-person trip gives the one-trip admissible bag of weight three.
example : IsAdmissibleBag 3 ({{1, 2, 3}} : Multiset (Finset ℕ)) ∧
    bagWeight 3 ({{1, 2, 3}} : Multiset (Finset ℕ)) = 3 := by
  have hσ : IsBridgeSchedule 3 3 ([{1, 2, 3}] : List (Finset ℕ)) := by
    unfold IsBridgeSchedule
    decide
  have hret : ∀ A ∈ returnCrossings ([{1, 2, 3}] : List (Finset ℕ)), A.card = 1 := by
    decide
  have h := isAdmissibleBag_forwardCrossings_of_single_returns 3 [{1, 2, 3}] hσ hret
  have hF : forwardCrossings ([{1, 2, 3}] : List (Finset ℕ)) = [{1, 2, 3}] := rfl
  rw [hF] at h
  have hcost : scheduleCost ([{1, 2, 3}] : List (Finset ℕ)) = 3 := by decide
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  rw [hcost] at h2
  norm_num at h2
  simpa using h2.symm

-- A four-person schedule with a singleton return has cost seven, matching its bag weight.
example : IsBridgeSchedule 3 4 ([{1, 2}, {1}, {1, 3, 4}] : List (Finset ℕ)) ∧
    scheduleCost ([{1, 2}, {1}, {1, 3, 4}] : List (Finset ℕ)) = 7 ∧
    bagWeight 4 ((forwardCrossings ([{1, 2}, {1}, {1, 3, 4}] : List (Finset ℕ)) :
      Multiset (Finset ℕ))) = 7 := by
  have hσ : IsBridgeSchedule 3 4 ([{1, 2}, {1}, {1, 3, 4}] : List (Finset ℕ)) := by
    unfold IsBridgeSchedule
    decide
  have hret : ∀ A ∈ returnCrossings ([{1, 2}, {1}, {1, 3, 4}] : List (Finset ℕ)),
      A.card = 1 := by
    decide
  have h := isAdmissibleBag_forwardCrossings_of_single_returns 4
    [{1, 2}, {1}, {1, 3, 4}] hσ hret
  have hcost : scheduleCost ([{1, 2}, {1}, {1, 3, 4}] : List (Finset ℕ)) = 7 := by
    decide
  have h2 := h.2
  rw [hcost] at h2
  norm_num at h2
  exact ⟨hσ, hcost, by simpa using h2.symm⟩

-- Without singleton returns both conclusions fail: cost six versus bag weight seven.
example : IsBridgeSchedule 3 2 ([{1, 2}, {1, 2}, {1, 2}] : List (Finset ℕ)) ∧
    (¬∀ A ∈ returnCrossings ([{1, 2}, {1, 2}, {1, 2}] : List (Finset ℕ)), A.card = 1) ∧
    ¬IsAdmissibleBag 2 ((forwardCrossings ([{1, 2}, {1, 2}, {1, 2}] : List (Finset ℕ)) :
      Multiset (Finset ℕ))) ∧
    scheduleCost ([{1, 2}, {1, 2}, {1, 2}] : List (Finset ℕ)) = 6 ∧
    bagWeight 2 ((forwardCrossings ([{1, 2}, {1, 2}, {1, 2}] : List (Finset ℕ)) :
      Multiset (Finset ℕ))) = 7 := by
  have hσ : IsBridgeSchedule 3 2 ([{1, 2}, {1, 2}, {1, 2}] : List (Finset ℕ)) := by
    unfold IsBridgeSchedule
    decide
  have hret : ¬∀ A ∈ returnCrossings ([{1, 2}, {1, 2}, {1, 2}] : List (Finset ℕ)),
      A.card = 1 := by
    decide
  have hF : forwardCrossings ([{1, 2}, {1, 2}, {1, 2}] : List (Finset ℕ)) =
      [{1, 2}, {1, 2}] := rfl
  have hnadm : ¬IsAdmissibleBag 2 ((forwardCrossings
      ([{1, 2}, {1, 2}, {1, 2}] : List (Finset ℕ)) : Multiset (Finset ℕ))) := by
    rw [hF]
    intro h
    obtain ⟨-, -, hsum⟩ := h
    have hsum2 : ((([{1, 2}, {1, 2}] : List (Finset ℕ)) : Multiset (Finset ℕ)).map
        fun T => T.card - 1).sum = 2 := by decide
    omega
  have hcost : scheduleCost ([{1, 2}, {1, 2}, {1, 2}] : List (Finset ℕ)) = 6 := by
    decide
  have hweight : bagWeight 2 ((forwardCrossings
      ([{1, 2}, {1, 2}, {1, 2}] : List (Finset ℕ)) : Multiset (Finset ℕ))) = 7 := by
    rw [hF]
    unfold bagWeight
    norm_num [Finset.sup_insert, Finset.sum_insert]
  exact ⟨hσ, hret, hnadm, hcost, hweight⟩

end MathlibExtTest.Combinatorics.BridgeTorchGeneralizationsIsAdmissibleBagForwardCrossingsOfSingleReturns
