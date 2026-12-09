/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.HedgeGameDynamics
public import MathlibExt.GameTheory.AffineCongestionGame
public import MathlibExt.GameTheory.EmpiricalDeviationsMixed

/-!
# Hedge dynamics in affine congestion games

WORK IN PROGRESS
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.Hedge

open Finset Real
open scoped BigOperators
open MathlibExt.GameTheory.CorrelatedEquilibrium (pureCost productDist othersWeight
  isDistribution_productDist)
open MathlibExt.GameTheory.NoRegretDynamics (socialCost IsSmooth IsDistribution)
open MathlibExt.GameTheory.PotentialGame (CongestionGame)
open MathlibExt.GameTheory.EmpiricalDeviations (mixedLoss expectedLoss_sub_cumulativeLoss_mixed
  isDistribution_expect_productDist sum_productDist_mul_update)
open MathlibExt.GameTheory.Regret (expectedLoss cumulativeLoss)

/-! ### Rescaled losses -/

section Rescale

variable {n : ℕ}

-- Dividing the losses by `M` and multiplying the rate by `M` leaves the Hedge weights unchanged.
private theorem weights_div {η M : ℝ} (hM : M ≠ 0) :
    ∀ (ls : List (Fin n → ℝ)) (w : Fin n → ℝ),
      weights η ls w = weights (η * M) (ls.map fun ℓ j => ℓ j / M) w
  | [], _ => rfl
  | ℓ :: ls, w => by
    have hu : update η w ℓ = update (η * M) w fun j => ℓ j / M := by
      funext j
      simp only [update]
      congr 2
      field_simp
    simp only [weights, List.map_cons, hu]
    exact weights_div hM ls _

-- Dividing the losses by `M` and multiplying the rate by `M` divides the algorithm's loss by `M`.
private theorem algLoss_div {η M : ℝ} (hM : M ≠ 0) :
    ∀ (ls : List (Fin n → ℝ)) (w : Fin n → ℝ),
      algLoss η ls w = M * algLoss (η * M) (ls.map fun ℓ j => ℓ j / M) w
  | [], _ => by simp [algLoss]
  | ℓ :: ls, w => by
    have hu : update η w ℓ = update (η * M) w fun j => ℓ j / M := by
      funext j
      simp only [update]
      congr 2
      field_simp
    have hr : roundLoss w ℓ = M * roundLoss w fun j => ℓ j / M := by
      simp only [roundLoss, mul_div_assoc', mul_sum]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      field_simp
    simp only [algLoss, List.map_cons, hu, hr, algLoss_div hM ls, mul_add]

private theorem expertLoss_div {M : ℝ} (i : Fin n) (ls : List (Fin n → ℝ)) :
    expertLoss i (ls.map fun ℓ j => ℓ j / M) = expertLoss i ls / M := by
  simp only [expertLoss, List.map_map]
  induction ls with
  | nil => simp
  | cons ℓ ls ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply] at ih ⊢
    rw [ih, add_div]

-- Hedge's regret for losses in `[0, M]` with rate `√(log n / T) / M`.
private theorem regret_le_two_mul_sqrt {M : ℝ} (hM : 0 < M) (ls : List (Fin n → ℝ))
    (hb : ∀ ℓ ∈ ls, ∀ j, 0 ≤ ℓ j ∧ ℓ j ≤ M) (hT : 0 < ls.length) (hn : 1 < n) (i : Fin n) :
    algLoss (√(log n / ls.length) / M) ls (fun _ => 1) - expertLoss i ls ≤
      2 * M * √(ls.length * log n) := by
  have hb' : Bounded (ls.map fun ℓ j => ℓ j / M) := by
    intro ℓ' hℓ' j
    obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.1 hℓ'
    exact ⟨div_nonneg (hb ℓ hℓ j).1 hM.le, (div_le_one hM).2 (hb ℓ hℓ j).2⟩
  have hlen : (ls.map fun ℓ j => ℓ j / M).length = ls.length := List.length_map _
  have key := regret_le_two_sqrt _ hb' (hlen ▸ hT) hn i
  rw [hlen] at key
  have he : expertLoss i ls = M * expertLoss i (ls.map fun ℓ j => ℓ j / M) := by
    rw [expertLoss_div, mul_div_cancel₀ _ hM.ne']
  rw [algLoss_div hM.ne', div_mul_cancel₀ _ hM.ne', he, ← mul_sub]
  calc M * _ ≤ M * (2 * √(ls.length * log n)) := mul_le_mul_of_nonneg_left key hM.le
    _ = 2 * M * √(ls.length * log n) := by ring

-- With a single expert the algorithm's loss is that expert's loss.
private theorem algLoss_eq_expertLoss_of_unique {η : ℝ} {i : Fin n} (hi : ∀ j, j = i) :
    ∀ (ls : List (Fin n → ℝ)) (w : Fin n → ℝ), (∀ j, 0 < w j) →
      algLoss η ls w = expertLoss i ls
  | [], _, _ => by simp [algLoss, expertLoss]
  | ℓ :: ls, w, hw => by
    have hsum : ∀ f : Fin n → ℝ, ∑ j, f j = f i := fun f => by
      rw [Fintype.sum_eq_single i fun j hj => absurd (hi j) hj]
    have hr : roundLoss w ℓ = ℓ i := by
      rw [roundLoss, total, hsum, hsum]
      field_simp [(hw i).ne']
    simp only [algLoss, hr, algLoss_eq_expertLoss_of_unique hi ls _ (update_pos hw ℓ),
      expertLoss, List.map_cons, List.sum_cons]

end Rescale

end Cslib.MachineLearning.Hedge
