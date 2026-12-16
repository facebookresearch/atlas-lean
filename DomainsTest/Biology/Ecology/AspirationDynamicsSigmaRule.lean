/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.AspirationDynamicsSigmaRule
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Tactic.NormNum

/-!
# Tests for the aspiration-independent sigma rule

* Three individuals on the complete graph on three vertices (the triangle, a regular network of
  degree `2` for the three-player game) with the logistic decision function `sigmoid` meet the
  hypotheses of the sigma rule, and a family of stationary distributions exists.
* For the triangle with the logistic decision function, `sigmaCoeff` gives
  `(σ_0, σ_1, σ_2) = (1/32, 1/16, 1/32)`.
* For the payoff entries `a_k = 1`, `b_k = 0` and any aspirations, `∑_k σ_k (a_k - b_{2-k}) = 1/8`
  is positive, and the sigma rule gives `⟨x_A⟩ > 1/2` for every small positive selection
  intensity.
-/

namespace DomainsTest.Biology.Ecology.AspirationDynamicsSigmaRule

open Finset Matrix Real Domains.Biology.Ecology.AspirationDynamics

-- The complete graph on three vertices is regular of degree `3 - 1`.
private theorem top_isRegular : (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree (3 - 1) := by
  simpa using SimpleGraph.IsRegularOfDegree.top (V := Fin 3)

-- The logistic decision function, the same for every individual.
private noncomputable def gLogistic : Fin 3 → ℝ → ℝ := fun _ => sigmoid

private theorem gLogistic_mem (i : Fin 3) (x : ℝ) : gLogistic i x ∈ Set.Ioo 0 1 :=
  ⟨sigmoid_pos x, sigmoid_lt_one x⟩

private theorem gLogistic_differentiableAt (i : Fin 3) : DifferentiableAt ℝ (gLogistic i) 0 :=
  differentiable_sigmoid 0

-- The stationary distribution at selection intensity `β`.
private noncomputable def κ (a b : ℕ → ℝ) (e : Fin 3 → ℝ) (β : ℝ) : (Fin 3 → Bool) → ℝ :=
  (averageAbundance_eq_half (by norm_num) ⊤ top_isRegular a b e gLogistic gLogistic_mem
    β).2.2.2.2.1.exists.choose

private theorem κ_spec (a b : ℕ → ℝ) (e : Fin 3 → ℝ) (β : ℝ) :
    (∀ s, 0 ≤ κ a b e β s) ∧ ∑ s, κ a b e β s = 1 ∧
      κ a b e β ᵥ* transitionMatrix (payoff ⊤ a b) e gLogistic β = κ a b e β :=
  (averageAbundance_eq_half (by norm_num) ⊤ top_isRegular a b e gLogistic gLogistic_mem
    β).2.2.2.2.1.exists.choose_spec

/-! ### The coefficients of the triangle -/

-- The number of pairs `(s, i)` in which `i` plays `A` and has `k` neighbours playing `A`.
private def count (k : ℕ) : ℕ :=
  ∑ s : Fin 3 → Bool, ∑ i : Fin 3,
    if s i = true ∧ #{j ∈ (⊤ : SimpleGraph (Fin 3)).neighborFinset i | s j = true} = k then 1
    else 0

private theorem count_zero : count 0 = 3 := by decide

private theorem count_one : count 1 = 6 := by decide

private theorem count_two : count 2 = 3 := by decide

private theorem deriv_gLogistic (i : Fin 3) : deriv (gLogistic i) 0 = 1 / 4 := by
  simp only [gLogistic, deriv_sigmoid, sigmoid_zero]
  norm_num

private theorem sigmaCoeff_eq (k : ℕ) : sigmaCoeff ⊤ gLogistic k = count k / 96 := by
  simp only [sigmaCoeff, count, deriv_gLogistic]
  simp only [gLogistic, sigmoid_zero]
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> norm_num

example : sigmaCoeff ⊤ gLogistic 0 = 1 / 32 := by
  rw [sigmaCoeff_eq, count_zero]
  norm_num

example : sigmaCoeff ⊤ gLogistic 1 = 1 / 16 := by
  rw [sigmaCoeff_eq, count_one]
  norm_num

example : sigmaCoeff ⊤ gLogistic 2 = 1 / 32 := by
  rw [sigmaCoeff_eq, count_two]
  norm_num

/-! ### The sigma rule on the triangle -/

-- For `a_k = 1` and `b_k = 0`, `A` is more abundant than `B` for small positive `β`.
example (e : Fin 3 → ℝ) : ∃ β₀ > 0, ∀ β, 0 < β → β < β₀ →
    1 / 2 < averageAbundance (κ (fun _ => 1) (fun _ => 0) e β) := by
  obtain ⟨σ, hσ, -⟩ := exists_sigma_rule (by norm_num) ⊤ (d := 3) (by norm_num) top_isRegular
    gLogistic gLogistic_mem gLogistic_differentiableAt
  obtain ⟨hderiv, hpos⟩ := hσ (fun _ => 1) (fun _ => 0) e _ (κ_spec _ _ e)
  apply hpos
  have hexplicit := hasDerivAt_averageAbundance (by norm_num) ⊤ (d := 3) (by norm_num)
    top_isRegular (fun _ => 1) (fun _ => 0) e gLogistic gLogistic_mem gLogistic_differentiableAt
    (κ_spec _ _ e)
  rw [hderiv.unique hexplicit]
  simp only [sum_range_succ, sum_range_zero, sigmaCoeff_eq, count_zero, count_one, count_two]
  norm_num

-- Aspirations `e i` and the homogeneous level `0` give the same derivative at `β = 0`.
example (a b : ℕ → ℝ) (e : Fin 3 → ℝ) :
    deriv (fun β => averageAbundance (κ a b e β)) 0 =
      deriv (fun β => averageAbundance (κ a b (fun _ => 0) β)) 0 := by
  obtain ⟨σ, -, hσ⟩ := exists_sigma_rule (by norm_num) ⊤ (d := 3) (by norm_num) top_isRegular
    gLogistic gLogistic_mem gLogistic_differentiableAt
  exact hσ a b e 0 _ _ (κ_spec a b e) (κ_spec a b _)

end DomainsTest.Biology.Ecology.AspirationDynamicsSigmaRule
