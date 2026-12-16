/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Demography.LifetimeReproductiveOutput

/-!
# Tests for the moments of lifetime reproductive output

A non-vacuity witness for `IsRewardProcess`: one living and one dead state, `U = 0` and `M = 1`,
so an individual dies at its first transition and collects the reward `2` on it. Its law is the
point mass at the path `(inl 0, 2), (inr 0, 0), (inr 0, 0), …`. The moment recursion then gives
`ρ₁ = Nᵀ Z (P ∘ R₁)ᵀ 1 = 2`, the lifetime output of that path.
-/

namespace DomainsTest.Biology.Demography.LifetimeReproductiveOutput

open MeasureTheory Domains.Biology.Demography.LifetimeReproductiveOutput
open scoped ENNReal Matrix

noncomputable section

-- The path: living at time `0` with reward `2`, dead with reward `0` afterwards.
def path : RewardPath 1 1 := fun t => if t = 0 then (Sum.inl 0, 2) else (Sum.inr 0, 0)

-- The reward laws: `2` on a transition out of the living state, `0` out of the dead one.
def q : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) (Measure ℝ) := fun _ s =>
  match s with
  | Sum.inl _ => Measure.dirac 2
  | Sum.inr _ => Measure.dirac 0

def μ : Fin 1 → Measure (RewardPath 1 1) := fun _ => Measure.dirac path

-- The transition matrix `[0 0; 1 1]`.
def P : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.fromBlocks 0 0 1 1

theorem path_zero : path 0 = (Sum.inl 0, 2) := rfl

theorem path_succ (t : ℕ) : path (t + 1) = (Sum.inr 0, 0) := rfl

open Classical in
-- The cylinder probabilities of the point mass at `path`, by induction on the length.
theorem cylinder (n : ℕ) (x : Fin (n + 1) → Fin 1 ⊕ Fin 1) (B : Fin n → Set ℝ) :
    (if (∀ t : Fin (n + 1), (path t.val).1 = x t) ∧ (∀ t : Fin n, (path t.val).2 ∈ B t)
      then (1 : ℝ≥0∞) else 0) =
      (if x 0 = Sum.inl 0 then 1 else 0) *
        ∏ t : Fin n, ENNReal.ofReal (P (x t.succ) (x t.castSucc)) *
          q (x t.succ) (x t.castSucc) (B t) := by
  induction n with
  | zero => simp [path_zero, eq_comm]
  | succ n ih =>
    have hih := ih (Fin.init x) (Fin.init B)
    simp only [Fin.init, Fin.castSucc_zero, ← Fin.succ_castSucc] at hih
    rw [Fin.prod_univ_castSucc, ← mul_assoc]
    refine Eq.trans ?_ (congrArg (fun y => y * _) hih)
    simp only [Fin.forall_fin_succ' (P := fun t : Fin (n + 2) => (path t.val).1 = x t),
      Fin.forall_fin_succ' (P := fun t : Fin (n + 1) => (path t.val).2 ∈ B t),
      Fin.val_castSucc, Fin.val_last, Fin.succ_last, Nat.succ_eq_add_one]
    by_cases hC : (∀ t : Fin (n + 1), (path t.val).1 = x t.castSucc) ∧
        ∀ t : Fin n, (path t.val).2 ∈ B t.castSucc
    · have hxn : x (Fin.last n).castSucc = (path n).1 := by
        simpa using (hC.1 (Fin.last n)).symm
      simp only [hC, hxn]
      rcases h : x (Fin.last (n + 1)) with i | a
      · rw [Fin.fin_one_eq_zero i]
        rcases n with _ | n <;> simp [path, P]
      · rw [Fin.fin_one_eq_zero a]
        rcases n with _ | n <;> simp [path, P, q, Measure.dirac_apply, Set.indicator_apply]
    · have hC' : ¬(((∀ t : Fin (n + 1), (path t.val).1 = x t.castSucc) ∧
          (path (n + 1)).1 = x (Fin.last (n + 1))) ∧
          ((∀ t : Fin n, (path t.val).2 ∈ B t.castSucc) ∧ (path n).2 ∈ B (Fin.last n))) :=
        fun h => hC ⟨h.1.1, h.2.1⟩
      simp only [hC, hC', ite_false, zero_mul]

open Classical in
theorem isRewardProcess : IsRewardProcess P q μ := by
  refine ⟨fun i j => ?_, fun j => ?_, fun i a => rfl, fun k _ i j => ?_, ?_⟩
  · cases j <;> simp only [q] <;> infer_instance
  · simp only [μ]
    infer_instance
  · exact integrable_dirac (by simp)
  · intro j n x B _
    rw [Fin.fin_one_eq_zero j, μ, Measure.dirac_apply, Set.indicator_apply]
    simpa using cylinder n x B

theorem colStochastic : P ∈ Matrix.colStochastic ℝ (Fin 1 ⊕ Fin 1) := by
  refine Matrix.mem_colStochastic_iff_sum.2 ⟨fun i j => ?_, fun j => ?_⟩
  · rcases i with i | i <;> rcases j with j | j <;> simp [P, Subsingleton.elim i j]
  · rcases j with j | j <;> simp [P, Fintype.sum_sum_type, Matrix.one_apply, Subsingleton.elim j 0]

theorem spectralRadius_lt :
    spectralRadius ℂ ((0 : Matrix (Fin 1) (Fin 1) ℝ).map Complex.ofReal) < 1 := by
  simp [spectrum.spectralRadius_zero]

-- The lifetime output of the witness is `2`, so every moment is a power of `2`,
theorem lifetimeMoments_eq (m : ℕ) : lifetimeMoments μ m 0 = 2 ^ m := by
  have hL : lifetimeOutput path = 2 := by
    rw [lifetimeOutput, tsum_eq_single 0]
    · rfl
    · intro t ht
      obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
      rfl
  simp [lifetimeMoments, μ, integral_dirac, hL]

-- and the recursion's first moment agrees.
example : lifetimeMoments μ 1 0 = 2 := by
  have h := lifetime_reproductive_output_moments 1 1 one_pos one_pos 0 1 colStochastic
    spectralRadius_lt q μ isRewardProcess
  dsimp only at h
  have h1 := congrFun h.2.2.2.1 0
  rw [h1]
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.hadamard_apply, rewardMoments, q,
    integral_dirac]

end

end DomainsTest.Biology.Demography.LifetimeReproductiveOutput
