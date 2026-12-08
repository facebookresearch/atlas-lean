/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.PolynomialWeightsMinimax
import Mathlib.Tactic.Linarith
import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Tactic.NormNum

namespace Cslib.MachineLearning.PolynomialWeights.Tests

open Finset Convexity

/-! ### The algorithm -/

-- The first play is uniform, whatever the rate and the losses.
example (η : ℝ) (ℓ : ℕ → Fin 3 → ℝ) (i : Fin 3) : polynomialWeights η ℓ 0 i = 1 / 3 := by
  simp [polynomialWeights, weight]

-- Two experts with losses `1` and `0` in round `0` and rate `1/2`: the weights become `1/2` and
-- `1`, so the play in round `1` is `(1/3, 2/3)`.
example : polynomialWeights (1 / 2 : ℝ) (fun _ (i : Fin 2) => if i = 0 then 1 else 0) 1 0 =
    1 / 3 := by
  simp [polynomialWeights, weight]
  norm_num

example : polynomialWeights (1 / 2 : ℝ) (fun _ (i : Fin 2) => if i = 0 then 1 else 0) 1 1 =
    2 / 3 := by
  simp [polynomialWeights, weight]
  norm_num

-- A rate `1` and a loss `1` for every expert drive every weight to `0`; the play is then read as
-- `0`, not as a distribution.
example : polynomialWeights (1 : ℝ) (fun _ (_ : Fin 2) => 1) 1 0 = 0 := by
  simp [polynomialWeights, weight]

-- With one expert the capped rate is `0`.
example (T : ℕ) : min √(Real.log (Fintype.card (Fin 1)) / T) (1 / 2 : ℝ) = 0 := by
  simp

/-! ### The regret bound -/

-- Item 1 for two experts, rate `1/4`, losses in `[-1, 1]`.
example (ℓ : ℕ → Fin 2 → ℝ) (hℓ : ∀ t j, ℓ t j ∈ Set.Icc (-1 : ℝ) 1) (T : ℕ) :
    ∑ t ∈ range T, ∑ j, polynomialWeights (1 / 4) ℓ t j * ℓ t j ≤
      ∑ t ∈ range T, ℓ t 1 + 1 / 4 * ∑ t ∈ range T, |ℓ t 1| + 4 * Real.log 2 := by
  have h := (polynomialWeights_regret (K := Fin 2)).1 (1 / 4) ℓ T 1 (by norm_num) (by norm_num)
    fun t _ j => hℓ t j
  simp only [Fintype.card_fin, Nat.cast_ofNat] at h
  linarith

-- Item 2 for two experts and losses in `[0, 1]`.
example (ℓ : ℕ → Fin 2 → ℝ) (hℓ : ∀ t j, ℓ t j ∈ Set.Icc (0 : ℝ) 1) (T : ℕ) (hT : 1 ≤ T) :
    ∑ t ∈ range T, ∑ j, polynomialWeights (min √(Real.log 2 / T) (1 / 2)) ℓ t j * ℓ t j -
      ∑ t ∈ range T, ℓ t 0 ≤ 2 * √(T * Real.log 2) := by
  simpa using (polynomialWeights_regret (K := Fin 2)).2 ℓ T 0 hT fun t _ j => hℓ t j

/-! ### Self-play and the minimax theorem -/

-- Matching pennies: the row player pays `1` when the two actions match.
private def pennies : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else 0

private noncomputable def uniform : StdSimplex ℝ (Fin 2) :=
  StdSimplex.ofWeights (fun _ => 1 / 2) (fun _ => by norm_num) (by simp)

private theorem uniform_weights : ⇑uniform.weights = fun _ => 1 / 2 :=
  funext (StdSimplex.ofWeights_weights _ _ _)

-- The uniform strategy secures `1/2` for the column player and concedes `1/2` for the row player.
private theorem rowValue_uniform : rowValue pennies uniform.weights = 1 / 2 := by
  rw [uniform_weights, rowValue]
  have : (fun i => ∑ j, (1 / 2 : ℝ) * pennies i j) = fun _ => 1 / 2 := by
    funext i
    fin_cases i <;> simp [pennies]
  rw [this, inf'_const]

private theorem colValue_uniform : colValue pennies uniform.weights = 1 / 2 := by
  rw [uniform_weights, colValue]
  have : (fun j => ∑ i, (1 / 2 : ℝ) * pennies i j) = fun _ => 1 / 2 := by
    funext j
    fin_cases j <;> simp [pennies]
  rw [this, sup'_const]

-- The theorem gives the value `1/2` of matching pennies, attained on both sides.
example : ∃ (qstar : StdSimplex ℝ (Fin 2)) (pstar : StdSimplex ℝ (Fin 2)),
    rowValue pennies qstar.weights = 1 / 2 ∧ colValue pennies pstar.weights = 1 / 2 := by
  obtain ⟨p, q, hp, hq⟩ := exists_selfPlay pennies 1
  obtain ⟨-, qstar, pstar, hqmax, hpmin, heq, -, -⟩ :=
    minimax_of_selfPlay pennies le_rfl p q (fun t _ => hp t) (fun t _ => hq t)
  have h1 := hqmax uniform
  have h2 := hpmin uniform
  rw [rowValue_uniform] at h1
  rw [colValue_uniform] at h2
  exact ⟨qstar, pstar, by linarith, by linarith⟩

-- A constant matrix has range `0`, so the averages of any run have duality gap at most `0`.
private def constant : Fin 2 → Fin 3 → ℝ := fun _ _ => 5

example (p : ℕ → Fin 2 → ℝ) (q : ℕ → Fin 3 → ℝ) (T : ℕ) (hT : 1 ≤ T)
    (hp : ∀ t < T, p t = polynomialWeights (min √(Real.log (Fintype.card (Fin 2)) / T) (1 / 2))
      (fun s => rowLoss constant (q s)) t)
    (hq : ∀ t < T, q t = polynomialWeights (min √(Real.log (Fintype.card (Fin 3)) / T) (1 / 2))
      (fun s => colLoss constant (p s)) t) :
    colValue constant (fun i => (∑ t ∈ range T, p t i) / T) -
      rowValue constant (fun j => (∑ t ∈ range T, q t j) / T) ≤ 0 := by
  have h := (minimax_of_selfPlay constant hT p q hp hq).1
  simpa [maxEntry, minEntry, constant] using h

end Cslib.MachineLearning.PolynomialWeights.Tests
