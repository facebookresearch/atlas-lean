/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.AdaptiveContactSAIS
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the mean-field threshold of adaptive-contact SAIS

Two nodes acting on each other in both layers (`wS = wA = swap`), with `β = 3/2`, `δ = 1` and
`κ = 3/2`, so `τ = 3/2` and `κ̄ = 1`:

* the hypotheses of `meanField_threshold` hold (non-vacuity);
* `F z = (1/2) • z` at `z = (1, 1)`, and the theorem's `μ` is `1/2`, with `zᵀ F z = 1/2` for its
  unit eigenvector `z`, so that `τ_c = 1 / ((κ̄ + 1) μ) = 1`;
* `p = q = (1/3, 1/3)` is an equilibrium state with `p > 0`, and satisfies the equilibrium
  relation `p i / (1 - p i) = 1/2`;
* the formula printed in the source's Corollary 1, `1 / ((κ̄ + 1) (zᵀ F z - c))`, with `c = 1/4`
  and `zᵀ F z = 1/2`, gives `2`, but `τ = 3/2 < 2` has a positive equilibrium, as `τ > τ_c = 1`
  predicts;
* an M-connected nonlinear instance, `wS` with all entries `1` and `wA = swap`, with `β = κ = 5`
  and `δ = 6`, so `κ̄ = 1` and `τ = 5/6`: `F (1, 0) + F (0, 1) ≠ F (1, 1) = (2/3) • (1, 1)`, so `F`
  is not linear; the theorem's `μ` is `2/3`, with `zᵀ F z = 2/3` for its unit eigenvector `z`, so
  `τ_c = 3/4`; and `p = (1/10, 1/10)`, `q = (3/5, 3/5)` is a positive equilibrium state, while the
  printed formula with `c = 1/6` gives `1 > 5/6`;
* `p = 0` with any `q` is a (disease-free) equilibrium; at `κ̄ = 0`, `F z = wS z`.
-/

open Matrix

namespace DomainsTest.Biology.Epidemiology.AdaptiveContactSAIS

open Domains.Biology.Epidemiology.AdaptiveContactSAIS ConcavePerronFrobenius

/-- Two nodes acting on each other. -/
def swap : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = j then 0 else 1

theorem swap_nonneg (i j : Fin 2) : 0 ≤ swap i j := by
  fin_cases i <;> fin_cases j <;> simp [swap]

theorem swap_mulVec (x : Fin 2 → ℝ) : swap *ᵥ x = ![x 1, x 0] := by
  ext i; fin_cases i <;> simp [swap, mulVec, dotProduct, Fin.sum_univ_two]

theorem isMConnected_swap : IsMConnected swap swap := by
  refine isMConnected_of_intersection fun a b => ?_
  by_cases hab : a = b
  · subst hab; exact Relation.ReflTransGen.refl
  · refine Relation.ReflTransGen.single ⟨?_, ?_⟩ <;>
      fin_cases a <;> fin_cases b <;> simp_all [swap]

/-- Non-vacuity: the hypotheses of the main theorem hold for this network and these rates. -/
example : ∃ z : Fin 2 → ℝ, ∃ μ : ℝ, (∀ i, 0 < z i) ∧ ∑ i, z i ^ 2 = 1 ∧
    thresholdMap swap swap ((3 / 2 : ℝ) / (3 / 2)) z = μ • z ∧ 0 < μ := by
  obtain ⟨-, -, -, ⟨z, μ, hz, hz1, hFz, hμ, -⟩, -⟩ :=
    meanField_threshold swap_nonneg swap_nonneg isMConnected_swap
      (β := 3 / 2) (δ := 1) (κ := 3 / 2) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨z, μ, hz, hz1, hFz, hμ⟩

/-- At `κ̄ = 1`, `F (1, 1) = (1/2) • (1, 1)`. -/
example : thresholdMap swap swap 1 ![1, 1] = (1 / 2 : ℝ) • ![1, 1] := by
  ext i
  rw [thresholdMap_apply_of_pos swap swap (by rw [swap_mulVec]; fin_cases i <;> simp)]
  rw [swap_mulVec]
  fin_cases i <;> norm_num

/-- The theorem's `μ` is `1/2`, and `zᵀ F z = 1/2` for its unit eigenvector `z` (uniqueness, at
`(1, 1) / √2`). -/
example : ∃ z : Fin 2 → ℝ, ∃ μ : ℝ, (∀ i, 0 < z i) ∧
    thresholdMap swap swap ((3 / 2 : ℝ) / (3 / 2)) z = μ • z ∧ μ = 1 / 2 ∧
    ∑ i, z i * thresholdMap swap swap ((3 / 2 : ℝ) / (3 / 2)) z i = 1 / 2 := by
  obtain ⟨-, -, -, ⟨z, μ, hz, hz1, hFz, -, huniq, -⟩, -⟩ :=
    meanField_threshold swap_nonneg swap_nonneg isMConnected_swap
      (β := 3 / 2) (δ := 1) (κ := 3 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hk : ((3 / 2 : ℝ) / (3 / 2)) = 1 := by norm_num
  set w : Fin 2 → ℝ := fun _ => 1 / √2 with hw
  have hwpos : ∀ i, 0 < w i := fun _ => by positivity
  have hw1 : ∑ i, w i ^ 2 = 1 := by
    simp [hw, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hFw : thresholdMap swap swap ((3 / 2 : ℝ) / (3 / 2)) w = (1 / 2 : ℝ) • w := by
    rw [hk]
    ext i
    have hA : 0 < (swap *ᵥ w) i := by rw [swap_mulVec]; fin_cases i <;> simp [hw]
    rw [thresholdMap_apply_of_pos swap swap hA, swap_mulVec]
    have hs : (0 : ℝ) < √2 := by positivity
    fin_cases i <;> simp [hw] <;> field_simp <;> ring
  obtain ⟨-, hμμ⟩ := huniq w (1 / 2) hwpos hw1 hFw
  refine ⟨z, μ, hz, hFz, hμμ.symm, ?_⟩
  rw [hFz, ← hμμ]
  simp only [Pi.smul_apply, smul_eq_mul]
  calc ∑ i, z i * (1 / 2 * z i) = 1 / 2 * ∑ i, z i ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    _ = 1 / 2 := by rw [hz1, mul_one]

/-- The threshold `1 / ((κ̄ + 1) μ)` with `κ̄ = 1`, `μ = 1/2` is `1`. -/
example : 1 / ((1 + 1) * (1 / 2 : ℝ)) = 1 := by norm_num

/-- The state `p = q = (1/3, 1/3)`. -/
theorem isState_third : IsState (fun _ : Fin 2 => (1 / 3 : ℝ)) (fun _ => 1 / 3) :=
  fun _ => ⟨by norm_num, by norm_num, by norm_num⟩

/-- It is an equilibrium for `β = 3/2`, `δ = 1`, `κ = 3/2`. -/
theorem isEquilibrium_third : IsEquilibrium swap swap (3 / 2) 1 (3 / 2)
    (fun _ : Fin 2 => (1 / 3 : ℝ)) (fun _ => 1 / 3) := by
  have h : swap *ᵥ (fun _ : Fin 2 => (1 / 3 : ℝ)) = fun _ => 1 / 3 := by
    rw [swap_mulVec]; ext i; fin_cases i <;> rfl
  refine ⟨?_, ?_⟩ <;> funext i <;> simp only [infectedRate, alertRate, h, Pi.zero_apply] <;>
    norm_num

/-- The equilibrium relation at this equilibrium: both sides are `1/2`. -/
example : (1 / 3 : ℝ) / (1 - 1 / 3) =
    (3 / 2) / 1 * (((3 / 2) / (3 / 2) + 1) * (1 / 3) * (1 / 3) /
      ((3 / 2) / (3 / 2) * (1 / 3) + 1 / 3)) := by norm_num

/-- The formula printed in the source's Corollary 1, with `zᵀ F z = 1/2` and `c = 1/4`, gives
`2`; yet `τ = 3/2 < 2` has the positive equilibrium above. -/
example : 1 / ((1 + 1) * ((1 / 2 : ℝ) - 1 / 4)) = 2 ∧ (3 / 2 : ℝ) / 1 < 2 ∧
    ∃ p q : Fin 2 → ℝ, IsState p q ∧ IsEquilibrium swap swap (3 / 2) 1 (3 / 2) p q ∧
      ∀ i, 0 < p i :=
  ⟨by norm_num, by norm_num, _, _, isState_third, isEquilibrium_third, fun _ => by norm_num⟩

/-! ### A nonlinear instance -/

/-- All entries `1`. -/
def ones : Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => 1

theorem ones_nonneg (i j : Fin 2) : 0 ≤ ones i j := by simp [ones]

theorem ones_mulVec (x : Fin 2 → ℝ) : ones *ᵥ x = ![x 0 + x 1, x 0 + x 1] := by
  ext i; fin_cases i <;> simp [ones, mulVec, dotProduct, Fin.sum_univ_two]

/-- The network `(ones, swap)` is M-connected. -/
theorem isMConnected_ones_swap : IsMConnected ones swap := by
  refine isMConnected_of_intersection fun a b => ?_
  by_cases hab : a = b
  · subst hab; exact Relation.ReflTransGen.refl
  · refine Relation.ReflTransGen.single ⟨?_, ?_⟩ <;>
      fin_cases a <;> fin_cases b <;> simp_all [ones, swap]

/-- `F (1, 1) = (2/3) • (1, 1)` and `F (1, 0) = (0, 1/2)` at `κ̄ = 1`. -/
example : thresholdMap ones swap 1 ![1, 1] = (2 / 3 : ℝ) • ![1, 1] ∧
    thresholdMap ones swap 1 ![1, 0] = ![0, 1 / 2] := by
  constructor
  · ext i
    rw [thresholdMap_apply_of_pos ones swap (by rw [swap_mulVec]; fin_cases i <;> simp)]
    rw [swap_mulVec, ones_mulVec]
    fin_cases i <;> norm_num
  · ext i
    fin_cases i
    · simp [thresholdMap, swap_mulVec, ones_mulVec]
    · rw [thresholdMap_apply_of_pos ones swap (by rw [swap_mulVec]; simp)]
      rw [swap_mulVec, ones_mulVec]
      norm_num

/-- `F (1, 0) + F (0, 1) ≠ F (1, 1)` at `κ̄ = 1`: `F` is not additive, hence not linear. -/
example : thresholdMap ones swap 1 ![1, 0] + thresholdMap ones swap 1 ![0, 1] ≠
    thresholdMap ones swap 1 ![1, 1] := by
  intro h
  have h0 := congr_fun h 0
  simp [thresholdMap, swap_mulVec, ones_mulVec] at h0
  norm_num at h0

/-- The theorem's `μ` is `2/3` (uniqueness, at `(1, 1) / √2`), with `zᵀ F z = 2/3` for its unit
eigenvector `z`, so that `τ_c = 1 / ((κ̄ + 1) μ) = 3/4`. -/
example : ∃ z : Fin 2 → ℝ, ∃ μ : ℝ, (∀ i, 0 < z i) ∧
    thresholdMap ones swap ((5 : ℝ) / 5) z = μ • z ∧ μ = 2 / 3 ∧
    ∑ i, z i * thresholdMap ones swap ((5 : ℝ) / 5) z i = 2 / 3 ∧
    1 / ((5 / 5 + 1) * μ) = 3 / 4 := by
  obtain ⟨-, -, -, ⟨z, μ, hz, hz1, hFz, -, huniq, -⟩, -⟩ :=
    meanField_threshold ones_nonneg swap_nonneg isMConnected_ones_swap
      (β := 5) (δ := 6) (κ := 5) (by norm_num) (by norm_num) (by norm_num)
  have hk : ((5 : ℝ) / 5) = 1 := by norm_num
  set w : Fin 2 → ℝ := fun _ => 1 / √2 with hw
  have hwpos : ∀ i, 0 < w i := fun _ => by positivity
  have hw1 : ∑ i, w i ^ 2 = 1 := by
    simp [hw, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hFw : thresholdMap ones swap ((5 : ℝ) / 5) w = (2 / 3 : ℝ) • w := by
    rw [hk]
    ext i
    have hA : 0 < (swap *ᵥ w) i := by rw [swap_mulVec]; fin_cases i <;> simp [hw]
    rw [thresholdMap_apply_of_pos ones swap hA, swap_mulVec, ones_mulVec]
    have hs : (0 : ℝ) < √2 := by positivity
    fin_cases i <;> simp [hw] <;> field_simp <;> ring
  obtain ⟨-, hμμ⟩ := huniq w (2 / 3) hwpos hw1 hFw
  refine ⟨z, μ, hz, hFz, hμμ.symm, ?_, ?_⟩
  · rw [hFz, ← hμμ]
    simp only [Pi.smul_apply, smul_eq_mul]
    calc ∑ i, z i * (2 / 3 * z i) = 2 / 3 * ∑ i, z i ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = 2 / 3 := by rw [hz1, mul_one]
  · rw [← hμμ]; norm_num

/-- `p = (1/10, 1/10)`, `q = (3/5, 3/5)` is a positive equilibrium state for `β = κ = 5`, `δ = 6`
(`τ = 5/6`), below the value `1 / ((κ̄ + 1) (zᵀ F z - c)) = 1` of the printed formula with
`κ̄ = 1`, `zᵀ F z = 2/3` and `c = 1/6`. -/
example : IsState (fun _ : Fin 2 => (1 / 10 : ℝ)) (fun _ => 3 / 5) ∧
    IsEquilibrium ones swap 5 6 5 (fun _ : Fin 2 => (1 / 10 : ℝ)) (fun _ => 3 / 5) ∧
    (∀ i : Fin 2, 0 < (fun _ : Fin 2 => (1 / 10 : ℝ)) i) ∧
    (5 : ℝ) / 6 < 1 / ((1 + 1) * ((2 / 3 : ℝ) - 1 / 6)) := by
  have hS : ones *ᵥ (fun _ : Fin 2 => (1 / 10 : ℝ)) = fun _ => 1 / 5 := by
    rw [ones_mulVec]; ext i; fin_cases i <;> norm_num
  have hA : swap *ᵥ (fun _ : Fin 2 => (1 / 10 : ℝ)) = fun _ => 1 / 10 := by
    rw [swap_mulVec]; ext i; fin_cases i <;> rfl
  refine ⟨fun _ => ⟨by norm_num, by norm_num, by norm_num⟩, ⟨?_, ?_⟩, fun _ => by norm_num,
    by norm_num⟩ <;>
    funext i <;> simp only [infectedRate, alertRate, hS, hA, Pi.zero_apply] <;> norm_num

/-- `p = 0` with any `q` is an equilibrium. -/
example (wS wA : Matrix (Fin 2) (Fin 2) ℝ) (β δ κ : ℝ) (q : Fin 2 → ℝ) :
    IsEquilibrium wS wA β δ κ 0 q := by
  refine ⟨?_, ?_⟩ <;> funext i <;> simp [infectedRate, alertRate]

/-- At `κ̄ = 0`, `F z = wS z`. -/
example (z : Fin 2 → ℝ) : thresholdMap swap swap 0 z = ![z 1, z 0] := by
  rw [thresholdMap_zero]
  exact swap_mulVec z

end DomainsTest.Biology.Epidemiology.AdaptiveContactSAIS
