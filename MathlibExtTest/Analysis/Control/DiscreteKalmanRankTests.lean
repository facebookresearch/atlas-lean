/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Control.DiscreteKalmanRank
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix ControlTheory

namespace MathlibExt.Analysis.Control

private def swap : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 1, 0]
private def actuator : Matrix (Fin 2) (Fin 1) ℚ := !![1; 0]

private theorem swap_mulVec (x : Fin 2 → ℚ) : swap *ᵥ x = ![x 1, x 0] := by
  ext i
  fin_cases i <;> simp [swap, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem actuator_mulVec (u : Fin 1 → ℚ) : actuator *ᵥ u = ![u 0, 0] := by
  ext i
  fin_cases i <;> simp [actuator, Matrix.mulVec, dotProduct]

private theorem swap_sq : swap ^ 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pow_two, swap, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

-- At zero steps the input has no effect, and the column space is zero.
example (x : Fin 2 → ℚ) (u : ℕ → Fin 1 → ℚ) :
    tvTraj (fun _ => swap) (fun _ => actuator) u x 0 = x ∧
    Submodule.span ℚ (Set.range (reachabilityMatrix swap actuator 0).col) = ⊥ ∧
    (reachabilityMatrix swap actuator 0).rank = 0 := by
  refine ⟨?_, ?_⟩
  · simp [tvTraj_eq_orderedProd, orderedProd_self]
  · have h : Set.range (reachabilityMatrix swap actuator 0).col = ∅ := Set.range_eq_empty _
    simp [Matrix.rank_eq_finrank_span_cols, h]

-- With no state coordinates every target is reached, even with no input and no time.
example (A : Matrix (Fin 0) (Fin 0) ℚ) (B : Matrix (Fin 0) (Fin 1) ℚ)
    (N : ℕ) (x z : Fin 0 → ℚ) :
    ∃ u, tvTraj (fun _ => A) (fun _ => B) u x N = z :=
  ⟨0, Subsingleton.elim _ _⟩

private theorem swap_R_one (v : Fin 1 × Fin 1 → ℚ) :
    reachabilityMatrix swap actuator 1 *ᵥ v = ![v (0, 0), 0] := by
  rw [reachabilityMatrix_mulVec, Fin.sum_univ_one, Fin.val_zero, pow_zero, Matrix.one_mul,
    actuator_mulVec]

private theorem swap_R_two (v : Fin 2 × Fin 1 → ℚ) :
    reachabilityMatrix swap actuator 2 *ᵥ v = ![v (0, 0), v (1, 0)] := by
  rw [reachabilityMatrix_mulVec, Fin.sum_univ_two, Fin.val_zero, pow_zero, Matrix.one_mul,
    Fin.val_one, pow_one, ← Matrix.mulVec_mulVec, actuator_mulVec, actuator_mulVec,
    swap_mulVec]
  ext i
  fin_cases i <;> simp

-- The one-step image is the first coordinate axis; in particular the second basis vector is missed.
example : Set.range (reachabilityMatrix swap actuator 1).mulVec = {z | z 1 = 0} := by
  ext z
  constructor
  · rintro ⟨v, rfl⟩
    simp [swap_R_one]
  · intro hz
    refine ⟨fun _ => z 0, ?_⟩
    rw [swap_R_one]
    ext i
    fin_cases i <;> simp_all

private theorem swap_R_two_surjective : Function.Surjective (reachabilityMatrix swap actuator 2).mulVec := by
  intro z
  refine ⟨fun c => z c.1, ?_⟩
  rw [swap_R_two]
  ext i
  fin_cases i <;> simp

-- At two steps both basis vectors are available. At step three the extra block is the first again.
example : (reachabilityMatrix swap actuator 1).rank = 1 ∧
    (reachabilityMatrix swap actuator 2).rank = 2 ∧
    Submodule.span ℚ (Set.range (reachabilityMatrix swap actuator 3).col) =
      Submodule.span ℚ (Set.range (reachabilityMatrix swap actuator 2).col) := by
  have h1 : (reachabilityMatrix swap actuator 1).rank ≤ 1 := by
    simpa using (reachabilityMatrix swap actuator 1).rank_le_card_width
  have hne : (reachabilityMatrix swap actuator 1).rank ≠ 0 := by
    rw [Matrix.rank_eq_finrank_span_cols, ← Matrix.range_mulVecLin]
    intro h
    have hr := Submodule.finrank_eq_zero.mp h
    have hmem : ![1, 0] ∈ LinearMap.range (reachabilityMatrix swap actuator 1).mulVecLin :=
      ⟨1, by simp [swap_R_one]⟩
    rw [hr, Submodule.mem_bot] at hmem
    have := congrFun hmem 0
    norm_num at this
  refine ⟨by omega, by simpa using Matrix.mulVec_surjective_iff_rank_eq_card.mp swap_R_two_surjective, ?_⟩
  have h3 (v : Fin 3 × Fin 1 → ℚ) :
      reachabilityMatrix swap actuator 3 *ᵥ v = ![v (0, 0) + v (2, 0), v (1, 0)] := by
    rw [reachabilityMatrix_mulVec, Fin.sum_univ_three, Fin.val_zero, pow_zero, Matrix.one_mul,
      Fin.val_one, pow_one, ← Matrix.mulVec_mulVec, show ((2 : Fin 3) : ℕ) = 2 from rfl,
      swap_sq, Matrix.one_mul, actuator_mulVec, actuator_mulVec, actuator_mulVec, swap_mulVec]
    ext i
    fin_cases i <;> simp
  have h3surj : Function.Surjective (reachabilityMatrix swap actuator 3).mulVec := by
    intro z
    refine ⟨fun c => ![z 0, z 1, 0] c.1, ?_⟩
    rw [h3]
    ext i
    fin_cases i <;> simp
  rw [← Matrix.range_mulVecLin, ← Matrix.range_mulVecLin,
    LinearMap.range_eq_top.mpr h3surj, LinearMap.range_eq_top.mpr swap_R_two_surjective]

private theorem swap_endpoint_two (u : ℕ → Fin 1 → ℚ) (x : Fin 2 → ℚ) :
    tvTraj (fun _ => swap) (fun _ => actuator) u x 2 = ![x 0 + u 1 0, x 1 + u 0 0] := by
  rw [tvTraj_eq_orderedProd, orderedProd_const, swap_sq, one_mulVec, Finset.sum_range_succ,
    Finset.sum_range_one, orderedProd_self]
  rw [orderedProd_succ_of_le _ (show 0 + 1 ≤ 1 by decide), orderedProd_self, mul_one,
    actuator_mulVec, actuator_mulVec, swap_mulVec, one_mulVec]
  ext i
  fin_cases i <;> simp

-- Starting at (4, 7), inputs 2 then 5 give (9, 4) then (9, 9).
-- Distinct input blocks distinguish chronological from reversed multiplication.
example : let u : ℕ → Fin 1 → ℚ := fun t _ => if t = 0 then 2 else 5
    tvTraj (fun _ => swap) (fun _ => actuator) u ![4, 7] 2 = ![9, 9] ∧
      swap ^ 2 *ᵥ ![4, 7] +
        reachabilityMatrix swap actuator 2 *ᵥ (fun c => u (c.1.rev : Fin 2) c.2) = ![9, 9] := by
  dsimp only
  constructor
  · rw [swap_endpoint_two]
    norm_num
  · rw [swap_sq, one_mulVec, swap_R_two]
    ext i
    fin_cases i <;> norm_num [Fin.rev]

-- Independently compute a right inverse and steer (4, 7) to (11, 13) with inputs 6 then 7.
example : ∃ S : Matrix (Fin 2 × Fin 1) (Fin 2) ℚ,
    reachabilityMatrix swap actuator 2 * S = 1 ∧
    tvTraj (fun _ => swap) (fun _ => actuator)
      (fun t a => if h : t < 2 then
        (S *ᵥ (![11, 13] - swap ^ 2 *ᵥ ![4, 7])) ((⟨t, h⟩ : Fin 2).rev, a) else 0)
      ![4, 7] 2 = ![11, 13] := by
  let S : Matrix (Fin 2 × Fin 1) (Fin 2) ℚ := Matrix.of fun c => (1 : Matrix (Fin 2) (Fin 2) ℚ) c.1
  have hS (v : Fin 2 → ℚ) : S *ᵥ v = fun c => v c.1 := by
    funext c
    change ((1 : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ v) c.1 = v c.1
    rw [Matrix.one_mulVec]
  refine ⟨S, ?_, ?_⟩
  · apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec, hS, swap_R_two, Matrix.one_mulVec]
    ext j
    fin_cases j <;> rfl
  · rw [swap_endpoint_two, swap_sq, Matrix.one_mulVec, hS]
    ext i
    fin_cases i <;> norm_num [Fin.rev]

-- Null-controllability without reachability: A = B = 0 in dimension one.
private theorem zero_system_endpoint (N : ℕ) (u : ℕ → Fin 1 → ℚ) (x : Fin 1 → ℚ) :
    tvTraj (fun _ => (0 : Matrix (Fin 1) (Fin 1) ℚ)) (fun _ => 0) u x (N + 1) = 0 := by
  rw [tvTraj_eq_orderedProd, orderedProd_const, zero_pow (Nat.succ_ne_zero N)]
  simp

example (x : Fin 1 → ℚ) :
    tvTraj (fun _ => (0 : Matrix (Fin 1) (Fin 1) ℚ)) (fun _ => 0) (0 : ℕ → Fin 1 → ℚ) x 1 = 0 :=
  zero_system_endpoint 0 _ x

example (N : ℕ) : (reachabilityMatrix (0 : Matrix (Fin 1) (Fin 1) ℚ)
    (0 : Matrix (Fin 1) (Fin 1) ℚ) N).rank = 0 := by
  have h : reachabilityMatrix (0 : Matrix (Fin 1) (Fin 1) ℚ)
      (0 : Matrix (Fin 1) (Fin 1) ℚ) N = 0 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [reachabilityMatrix_mulVec]
    simp
  rw [h, Matrix.rank_zero]

example (N : ℕ) (u : ℕ → Fin 1 → ℚ) :
    tvTraj (fun _ => (0 : Matrix (Fin 1) (Fin 1) ℚ)) (fun _ => 0) u 0 N = 0 := by
  cases N with
  | zero => simp [tvTraj_eq_orderedProd, orderedProd_self]
  | succ N => exact zero_system_endpoint N u 0

local notation "I₁" => (1 : Matrix (Fin 1) (Fin 1) ℝ)
local notation "B₀" => (0 : Matrix (Fin 1) (Fin 1) ℝ)

-- A = I, B = 0: at horizon one the state 1 stays at 1, regardless of the input.
example (u : ℕ → Fin 1 → ℝ) : tvTraj (fun _ => I₁) (fun _ => B₀) u 1 1 = 1 := by
  rw [tvTraj_eq_orderedProd, orderedProd_const]
  simp

-- The reachability image is zero, while the image of A contains the nonzero vector 1.
-- This fails if the containment is tested in the opposite direction.
private theorem identity_system_image_not_le :
    ¬ Submodule.span ℝ (Set.range (Matrix.col I₁)) ≤
      Submodule.span ℝ (Set.range (reachabilityMatrix I₁ B₀ 1).col) := by
  rw [← Matrix.range_mulVecLin, ← Matrix.range_mulVecLin]
  intro h
  have hOne : (1 : Fin 1 → ℝ) ∈ LinearMap.range (Matrix.mulVecLin I₁) := ⟨1, by simp⟩
  obtain ⟨v, hv⟩ := h hOne
  rw [Matrix.mulVecLin_apply, reachabilityMatrix_mulVec] at hv
  have h01 := congrFun hv 0
  simp at h01

-- Client: the page-facing null-controllability test rejects this real system at step one.
example : ¬ (∀ x : Fin 1 → ℝ, ∃ u, tvTraj (fun _ => I₁) (fun _ => B₀) u x 1 = 0) := by
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ :=
    discrete_reachability_and_null_controllability I₁ B₀ (by decide)
  apply (not_congr (h 1)).mpr
  simpa only [pow_one] using identity_system_image_not_le

-- Client: use the general rank criterion over ℚ to steer to any target at step two.
example (x z : Fin 2 → ℚ) : ∃ u, tvTraj (fun _ => swap) (fun _ => actuator) u x 2 = z := by
  obtain ⟨_, _, _, _, h, _, _, _, _⟩ :=
    discrete_reachability_and_null_controllability_of_field swap actuator
  exact (h 2).mpr (by simpa using Matrix.mulVec_surjective_iff_rank_eq_card.mp swap_R_two_surjective) x z

end MathlibExt.Analysis.Control
