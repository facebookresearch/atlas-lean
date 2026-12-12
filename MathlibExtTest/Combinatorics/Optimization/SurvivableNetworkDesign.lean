/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Optimization.SurvivableNetworkDesign
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Instances of skew-supermodular requirements and of the survivable network design problem. -/

open EndpointMapMultigraph SurvivableNetworkDesign

namespace SurvivableNetworkDesignTest

-- Symmetric demands on three vertices.
private def r : Fin 3 → Fin 3 → ℕ := fun a b => if a = b then 0 else if a = 2 ∨ b = 2 then 1 else 3

private theorem r_symm : ∀ a b, r a b = r b a := by decide

-- The requirement of `{0}` is the larger of `r 0 1 = 3` and `r 0 2 = 1`.
example : pairwiseRequirement r {0} = 3 := by decide

example : pairwiseRequirement r {2} = 1 := by decide

example : IsSkewSupermodular (pairwiseRequirement r) :=
  isSkewSupermodular_pairwiseRequirement r_symm

-- A function that fails both inequalities at `A = {0, 1}` and `B = {1, 2}`.
private def bad : Finset (Fin 3) → ℤ := fun S => if S = {0, 1} ∨ S = {1, 2} then 1 else 0

example : ¬ IsSkewSupermodular bad := by
  intro h
  have := h.2.2 {0, 1} {1, 2}
  revert this
  decide

-- Removing a doubled edge and an edge of a triangle keeps the pairwise requirement
-- skew-supermodular.
example :
    IsSkewSupermodular (residualRequirement (![0, 1, 2] : Fin 3 → Fin 3) ![1, 2, 0]
      (pairwiseRequirement r) ({0, 0, 1} : Multiset (Fin 3))) :=
  isSkewSupermodular_residualRequirement (isSkewSupermodular_pairwiseRequirement r_symm) _ _ _

-- With a negative capacity there is no solution, so the optimal value is `⊤`.
example (c : Unit → ℝ) (f : Finset (Fin 2) → ℤ) :
    optimalValue (fun _ : Unit => (0 : Fin 2)) (fun _ => 1) c (fun _ => -1) f = ⊤ := by
  refine iInf₂_eq_top.mpr fun x hx => ?_
  have h := hx.1 ()
  exact absurd (h.1.trans h.2) (by decide)

-- One edge between two vertices with requirement `2`: two copies give a solution of cost `2 c`.
private theorem cut_eq (S : Finset (Fin 2)) :
    cut (fun _ : Unit => (0 : Fin 2)) (fun _ => 1) S =
      if ((0 : Fin 2) ∈ S) ≠ ((1 : Fin 2) ∈ S) then Finset.univ else ∅ := by
  ext e
  split_ifs with h <;> simp [h]

private theorem isSolution_two (f : Finset (Fin 2) → ℤ) (hf : ∀ S, f S ≤ 2)
    (h0 : f ∅ ≤ 0) (huniv : f Finset.univ ≤ 0) :
    IsSolution (fun _ : Unit => (0 : Fin 2)) (fun _ => 1) (fun _ => 3) f (fun _ => 2) := by
  refine ⟨fun _ => by simp, fun S => ?_⟩
  rw [cut_eq]
  split_ifs with h
  · simpa using hf S
  · have hS : S = ∅ ∨ S = Finset.univ := by
      by_cases h0S : (0 : Fin 2) ∈ S
      · right
        ext v
        fin_cases v <;> simp_all
      · left
        ext v
        fin_cases v <;> simp_all
    rcases hS with rfl | rfl
    · simpa using h0
    · simpa using huniv

private def two : Fin 2 → Fin 2 → ℕ := fun a b => if a = b then 0 else 2

example (c : ℝ) :
    lpOptimalValue (fun _ : Unit => (0 : Fin 2)) (fun _ => 1) (fun _ => c) (fun _ => 3)
        (pairwiseRequirement two) ≤ ((2 * c : ℝ) : EReal) := by
  refine (lpOptimalValue_le_optimalValue _ _ _ _ _).trans ?_
  have hle : ∀ S, pairwiseRequirement two S ≤ 2 := fun S => by
    unfold pairwiseRequirement
    exact_mod_cast Finset.sup_le fun p _ => by unfold two; split_ifs <;> omega
  refine (iInf₂_le (fun _ => 2)
    (isSolution_two (pairwiseRequirement two) hle (by decide) (by decide))).trans ?_
  simp [mul_comm]

end SurvivableNetworkDesignTest
