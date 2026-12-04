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
* `F z = (1/2) • z` at `z = (1, 1)`, so `μ = 1/2` and `τ_c = 1 / ((κ̄ + 1) μ) = 1`;
* `p = q = (1/3, 1/3)` is an equilibrium state with `p > 0`, and satisfies the equilibrium
  relation `p i / (1 - p i) = 1/2`;
* the formula printed in the source's Corollary 1, `1 / ((κ̄ + 1) (zᵀ F z - c))`, with `c = 1/4`
  and the unit eigenvector `z = (1, 1) / √2` (`zᵀ F z = 1/2`), gives `2`, but `τ = 3/2 < 2` has a
  positive equilibrium, as `τ > τ_c = 1` predicts;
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

/-- `p = 0` with any `q` is an equilibrium. -/
example (wS wA : Matrix (Fin 2) (Fin 2) ℝ) (β δ κ : ℝ) (q : Fin 2 → ℝ) :
    IsEquilibrium wS wA β δ κ 0 q := by
  refine ⟨?_, ?_⟩ <;> funext i <;> simp [infectedRate, alertRate]

/-- At `κ̄ = 0`, `F z = wS z`. -/
example (z : Fin 2 → ℝ) : thresholdMap swap swap 0 z = ![z 1, z 0] := by
  rw [thresholdMap_zero]
  exact swap_mulVec z

end DomainsTest.Biology.Epidemiology.AdaptiveContactSAIS
