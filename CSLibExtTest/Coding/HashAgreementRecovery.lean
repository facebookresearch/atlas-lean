/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.HashAgreementRecovery
import Mathlib.Tactic.NormNum

/-! # Exact-threshold ties and correction of a noisy response -/

namespace Cslib.CodingTheory.HashAgreementRecoveryTests

open Cslib.Crypto.BoundedUniversalHashing Cslib.CodingTheory.HashAgreementRecovery Finset

-- The hash vectors are 000 and 011. A single state answers 001, matching each word twice.
private def hash (j : Fin 3) (x : Bool) : Bool := if j = 0 then false else x
private def tie (_ : Unit) (j : Fin 3) : Bool := decide (j = 2)

-- Cardinality is independent of the decision procedure used by the probability definition.
private theorem count_eq {K : Type*} [Fintype K] {p : K → Prop} [d₀ : DecidablePred p] {n : ℕ}
    (h : (univ.filter p).card = n) {d : DecidablePred p} :
    (@Finset.filter K p d univ).card = n := by
  cases Subsingleton.elim d₀ d
  exact h

private theorem collision : IsBoundedUniversal hash (1 / 3) := by
  refine ⟨inferInstance, by norm_num, fun x y hxy ↦ ?_⟩
  have hc : (univ.filter fun j ↦ hash j x = hash j y).card = 1 := by
    revert x y
    decide
  rw [collisionProbability, count_eq hc]
  norm_num

private theorem tie_score (x : Bool) : acceptance hash tie () x = 2 / 3 := by
  have h : (univ.filter fun j ↦ tie () j = hash j x).card = 2 := by revert x; decide
  rw [acceptance, count_eq h]
  norm_num

-- The collision bound holds, but at equality both words pass the same cutoff in the same state.
example : IsBoundedUniversal hash (1 / 3) ∧
    ∀ x : Bool, acceptance hash tie () x = (1 + 1 / 3) / 2 := by
  exact ⟨collision, fun x ↦ by rw [tie_score]; norm_num⟩

-- With a collision-free repetition hash and three challenges, one wrong answer is corrected.
example (s : Bool) : reconstruct (fun (_ : Fin 3) (x : Bool) ↦ x)
    (fun s j ↦ if j = 0 then !s else s) s = s := by
  apply reconstruct_eq_of_lt_acceptance (ε := 0)
  · exact ⟨inferInstance, le_rfl, fun x y hxy ↦ by simp [collisionProbability, hxy]⟩
  · have hc : (univ.filter fun j : Fin 3 ↦ (if j = 0 then !s else s) = s).card = 2 := by
      revert s
      decide
    rw [acceptance, count_eq hc]
    norm_num

end Cslib.CodingTheory.HashAgreementRecoveryTests
