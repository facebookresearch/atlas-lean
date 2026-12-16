/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.HedgeTimeVarying

/-!
# Tests for exponential weights with time-varying learning rates

* **Basic values:** the cumulative loss of a constant loss, the weights of the first round, and the
  potential of the zero vector.
* **Lemma 2.3** on equal distances, where both sides are `0`.
* **Theorem 2.3** for two experts and one round, and for the absolute loss on `[0, 1]`.
* **Theorem 2.4** for the absolute loss, and **Corollary 2.4** for the absolute loss and a positive
  loss of the chosen expert.
* **Non-increasing rates:** the general loss bound with a constant rate, and Lemma 2.3 for one
  expert.
-/

namespace CSLibExtTest.MachineLearning.HedgeTimeVarying

open Finset Real Cslib.MachineLearning.Hedge Cslib.MachineLearning.ExponentialWeights

/-- A constant loss `c` accumulates to `t c` before round `t`. -/
example (c : ℝ) (t : ℕ) (i : Fin 3) : cumLoss (fun _ _ ↦ c) t i = t * c := by
  simp [cumLoss]

/-- In the first round all weights are `1`. -/
example (η : ℕ → ℝ) (ℓ : ℕ → Fin 3 → ℝ) (i : Fin 3) : tvWeights η ℓ 0 i = 1 := by
  simp [tvWeights, cumLoss_zero]

/-- The potential of the zero vector is `0`. -/
example (x : ℝ) : potential (0 : Fin 4 → ℝ) x = 0 := potential_zero x

/-- Lemma 2.3 with all distances `0`: the left side is `log (N / N) = 0`. -/
example {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    Real.log ((∑ _i : Fin 2, Real.exp (-α * 0)) / ∑ _j : Fin 2, Real.exp (-β * 0)) ≤
      (β - α) / α * Real.log 2 := by
  have h := log_sum_exp_div_le (n := 2) (by norm_num) hα hαβ (fun _ ↦ 0) (by simp)
  simpa using h

/-- Theorem 2.3 in its linear form for two experts and one round. -/
example (ℓ : ℕ → Fin 2 → ℝ) (hℓ : ∀ t i, ℓ t i ∈ Set.Icc (0 : ℝ) 1) (i : Fin 2) :
    tvAlgLoss (fun t ↦ Real.sqrt (8 * Real.log 2 / (t + 1))) ℓ 1 ≤
      cumLoss ℓ 1 i + 2 * Real.sqrt (1 / 2 * Real.log 2) + Real.sqrt (Real.log 2 / 8) := by
  have h := tvAlgLoss_le_sqrt (n := 2) le_rfl ℓ hℓ one_pos i
  simpa using h

/-- The absolute loss against a binary outcome, `|p - c|` with `c = 1` for `true` and `0` for
`false`. -/
noncomputable def absLoss (p : ℝ) (b : Bool) : ℝ := |p - if b then 1 else 0|

theorem convexOn_absLoss (b : Bool) : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) fun p ↦ absLoss p b := by
  have h : ConvexOn ℝ Set.univ fun p : ℝ ↦ |p - if b then 1 else 0| := by
    have := convexOn_univ_norm.comp_affineMap
      (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ (if b then (1 : ℝ) else 0))
    refine this.congr fun p _ ↦ ?_
    simp [Real.norm_eq_abs]
  exact h.subset (Set.subset_univ _) (convex_Icc 0 1)

theorem absLoss_mem {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    absLoss p b ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := hp
  cases b <;> simp only [absLoss, Bool.false_eq_true, ite_false, ite_true] <;>
    constructor <;> [positivity; (rw [abs_le]; constructor <;> linarith);
      positivity; (rw [abs_le]; constructor <;> linarith)]

/-- Theorem 2.3 for the absolute loss on `[0, 1]` against binary outcomes, with three experts. -/
example (f : ℕ → Fin 3 → ℝ) (hf : ∀ t i, f t i ∈ Set.Icc (0 : ℝ) 1) (y : ℕ → Bool)
    {T : ℕ} (hT : 0 < T) (i : Fin 3) :
    forecasterLoss (fun t ↦ Real.sqrt (8 * Real.log 3 / (t + 1))) absLoss f y T ≤
      cumLoss (fun s j ↦ absLoss (f s j) (y s)) T i + 2 * Real.sqrt (T / 2 * Real.log 3) +
        Real.sqrt (Real.log 3 / 8) :=
  forecasterLoss_le (by norm_num) absLoss convexOn_absLoss (fun _ hp b ↦ absLoss_mem hp b) f hf y
    hT i

/-- Theorem 2.4 for the absolute loss with the rate `1`. -/
example (f : ℕ → Fin 3 → ℝ) (hf : ∀ t i, f t i ∈ Set.Icc (0 : ℝ) 1) (y : ℕ → Bool) (T : ℕ)
    (i : Fin 3) :
    forecasterLoss (fun _ ↦ 1) absLoss f y T ≤
      (1 * cumLoss (fun s j ↦ absLoss (f s j) (y s)) T i + Real.log 3) / (1 - Real.exp (-1)) :=
  forecasterLoss_le_of_const (by norm_num) absLoss convexOn_absLoss
    (fun _ hp b ↦ absLoss_mem hp b) f hf y one_pos T i

/-- Corollary 2.4 for the absolute loss: an expert with positive loss `L` gives the bound
`L + √(2 L log 3) + log 3`. -/
example (f : ℕ → Fin 3 → ℝ) (hf : ∀ t i, f t i ∈ Set.Icc (0 : ℝ) 1) (y : ℕ → Bool) (T : ℕ)
    {L : ℝ} (hL : 0 < L) (hbest : ∃ i, cumLoss (fun s j ↦ absLoss (f s j) (y s)) T i = L) :
    forecasterLoss (fun _ ↦ Real.log (1 + Real.sqrt (2 * Real.log 3 / L))) absLoss f y T ≤
      L + Real.sqrt (2 * L * Real.log 3) + Real.log 3 := by
  have h := forecasterLoss_sub_le_tuned (n := 3) (by norm_num) absLoss convexOn_absLoss
    (fun _ hp b ↦ absLoss_mem hp b) f hf y T hL hbest
  simpa using h

/-- The general bound with the constant rate `1`: the loss over `T ≥ 1` rounds is at most
`L_i + log 2 + T / 8`. -/
example (ℓ : ℕ → Fin 2 → ℝ) (hℓ : ∀ t i, ℓ t i ∈ Set.Icc (0 : ℝ) 1) {T : ℕ} (hT : 0 < T)
    (i : Fin 2) :
    tvAlgLoss (fun _ ↦ 1) ℓ T ≤ cumLoss ℓ T i + Real.log 2 + T / 8 := by
  have h := tvAlgLoss_le (n := 2) (by norm_num) (fun _ ↦ one_pos) antitone_const ℓ hℓ hT i
  simpa using h

/-- Lemma 2.3 for one expert at a nonpositive distance `d`, where the hypothesis
`e^{-α d} ≥ 1` holds and the right side is `0`. -/
example {α β d : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hd : d ≤ 0) :
    Real.log ((∑ _i : Fin 1, Real.exp (-α * d)) / ∑ _j : Fin 1, Real.exp (-β * d)) ≤
      (β - α) / α * Real.log (1 : ℕ) :=
  log_sum_exp_div_le (n := 1) (by norm_num) hα hαβ (fun _ ↦ d)
    (by rw [Fin.sum_univ_one]; exact Real.one_le_exp (by nlinarith))

/-- The forecaster's predictions stay in `[0, 1]`. -/
example (η : ℕ → ℝ) (f : ℕ → Fin 3 → ℝ) (hf : ∀ t i, f t i ∈ Set.Icc (0 : ℝ) 1) (y : ℕ → Bool)
    (t : ℕ) : prediction η absLoss f y t ∈ Set.Icc (0 : ℝ) 1 :=
  prediction_mem (by norm_num) (convex_Icc 0 1) η absLoss f hf y t

end CSLibExtTest.MachineLearning.HedgeTimeVarying
