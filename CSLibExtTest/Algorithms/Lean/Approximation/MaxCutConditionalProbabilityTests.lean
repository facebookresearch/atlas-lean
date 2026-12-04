/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.MaxCutConditionalProbability
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Weighted MAX-CUT as a random variable: tests

* The triangle under the uniform law: the mean cut weight is `3 / 2`, a quarter of the optimum
  `2` above half of it. Given `x 0 = x 1 = false`, an event of probability `1 / 4`, the
  conditional mean is `1`.
* Fair but equal bits: every marginal is fair, yet the mean cut weight of an edge is `0`, not
  `1 / 2`. Pairwise independence cannot be dropped from `integral_cutWeight_of_pairwise`.
* Correlated copies: two copies of one fair bit have an average that is always `1 / 2` away from
  its mean, so the probability of that deviation is `1`, more than the Hoeffding bound
  `2 exp (-1)` for two independent copies. Independence cannot be dropped from Hoeffding's
  inequality.
* Eight independent uniform runs on the triangle all cut nothing with probability at most
  `exp (-4)`.
-/

namespace Cslib.Algorithms.Lean.MaxCut

open MeasureTheory ProbabilityTheory Real

/-! ### The triangle under the uniform law -/

lemma totalWeight_triangle : totalWeight (⊤ : SimpleGraph (Fin 3)) (fun _ => (1 : ℝ)) = 3 := by
  rw [totalWeight, Finset.sum_const, nsmul_one,
    show (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 by decide]
  norm_num

lemma totalWeight_edge : totalWeight (⊤ : SimpleGraph (Fin 2)) (fun _ => (1 : ℝ)) = 1 := by
  rw [totalWeight, Finset.sum_const, nsmul_one,
    show (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 by decide]
  norm_num

/-- The expected cut weight of the triangle is `3 / 2`. -/
example : ∫ x, cutWeight (⊤ : SimpleGraph (Fin 3)) (fun _ => (1 : ℝ)) x ∂fairBits (Fin 3) =
    3 / 2 := by
  rw [integral_cutWeight_fairBits, totalWeight_triangle]

/-- Each vertex bit of the uniform law is fair. -/
example : (fairBits (Fin 3)).real {x | x 0 = true} = 1 / 2 :=
  fairBits_real_eval_eq_true _ 0

/-! ### Conditioning on the fixed bits -/

/-- Given `x 0 = x 1 = false`, two of the eight assignments remain, an event of probability
`1 / 4`. -/
example : (fairBits (Fin 3)).real
    (completions ![some false, some false, none] : Set (Fin 3 → Bool)) = 1 / 4 := by
  rw [fairBits_real_completions,
    show (completions ![some false, some false, none]).card = 2 by decide]
  norm_num

/-- The conditional expected cut weight of the triangle given `x 0 = x 1 = false` is `1`: the edge
`s(0, 1)` is uncut and the other two are cut with conditional probability `1 / 2`. -/
example : ∫ x, cutWeight (⊤ : SimpleGraph (Fin 3)) (fun _ => (1 : ℝ)) x
      ∂(fairBits (Fin 3))[|{x | ∀ v d, ![some false, some false, none] v = some d → x v = d}] =
    1 := by
  rw [← cutScore_eq_integral_cond, cutScore,
    show (⊤ : SimpleGraph (Fin 3)).edgeFinset = {s(0, 1), s(0, 2), s(1, 2)} by decide]
  simp [pairScore]
  norm_num

/-! ### Fair but equal bits -/

/-- A fair coin. -/
noncomputable abbrev coin : Measure Bool := uniformOn Set.univ

lemma coin_real_true : coin.real {ω | ω = true} = 1 / 2 := by
  rw [measureReal_def, show {ω : Bool | ω = true} = {true} by rfl, uniformOn_univ]
  simp

/-- Both endpoints copy one fair coin: each bit is fair... -/
example : ∀ v : Fin 2, coin.real {ω | (fun (_ : Fin 2) (ω : Bool) => ω) v ω = true} = 1 / 2 :=
  fun _ => coin_real_true

/-- ...but the edge is never cut, so the mean cut weight is `0`, not half the total weight. -/
example : ∫ ω, cutWeight (⊤ : SimpleGraph (Fin 2)) (fun _ => (1 : ℝ)) (fun _ => ω) ∂coin = 0 :=
  integral_cutWeight_const _

example : totalWeight (⊤ : SimpleGraph (Fin 2)) (fun _ => (1 : ℝ)) / 2 ≠ 0 := by
  rw [totalWeight_edge]
  norm_num

/-- So fair marginals alone do not give the mean `(∑ w) / 2`. -/
example : ¬ ∀ X : Fin 2 → Bool → Bool, (∀ v, Measurable (X v)) →
    (∀ v, coin.real {ω | X v ω = true} = 1 / 2) →
    ∫ ω, cutWeight (⊤ : SimpleGraph (Fin 2)) (fun _ => (1 : ℝ)) (fun v => X v ω) ∂coin =
      totalWeight (⊤ : SimpleGraph (Fin 2)) (fun _ => (1 : ℝ)) / 2 := by
  intro h
  have h1 := h (fun _ ω => ω) (fun _ => measurable_id) (fun _ => coin_real_true)
  rw [integral_cutWeight_const, totalWeight_edge] at h1
  norm_num at h1

/-! ### Correlated copies break Hoeffding's bound -/

/-- Two copies of the same fair bit. -/
noncomputable abbrev copies : Fin 2 → Bool → ℝ := fun _ ω => if ω then 1 else 0

lemma integral_copies (i : Fin 2) : ∫ ω, copies i ω ∂coin = 1 / 2 := by
  rw [integral_fintype Integrable.of_finite]
  simp [measureReal_def, uniformOn_univ]

/-- The average of the two copies is always `1 / 2` away from its mean. -/
lemma measureReal_copies_deviation :
    coin.real {ω | 1 / 2 ≤
      |(1 / 2 : ℝ) * ∑ i, copies i ω - (1 / 2 : ℝ) * ∑ i, ∫ ω, copies i ω ∂coin|} = 1 := by
  simp only [integral_copies]
  have h : {ω : Bool | 1 / 2 ≤ |(1 / 2 : ℝ) * ∑ i, copies i ω - (1 / 2 : ℝ) * ∑ _i : Fin 2,
      (1 / 2 : ℝ)|} = Set.univ := by
    ext ω
    cases ω <;> norm_num [copies, Fin.sum_univ_two, abs_of_nonneg, abs_of_nonpos]
  rw [h, probReal_univ]

lemma two_mul_exp_neg_one_lt_one : 2 * exp (-1) < 1 := by
  have h := exp_one_gt_d9
  rw [exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos 1)]
  linarith

/-- The Hoeffding bound for two independent `[0, 1]` variables at deviation `1 / 2` would be
`2 exp (-1) < 1`; the correlated copies exceed it. -/
example : ¬ coin.real {ω | 1 / 2 ≤ |(1 / 2 : ℝ) * ∑ i, copies i ω -
      (1 / 2 : ℝ) * ∑ i, ∫ ω, copies i ω ∂coin|} ≤
    2 * exp (-2 * (2 : ℕ) * (1 / 2 : ℝ) ^ 2 / (1 - 0) ^ 2) := by
  rw [measureReal_copies_deviation]
  norm_num
  linarith [two_mul_exp_neg_one_lt_one]

/-! ### Independent repetitions on the triangle -/

/-- Eight independent uniform runs on the triangle all cut nothing with probability at most
`exp (-4)`. -/
example : (Measure.pi fun _ : Fin 8 => fairBits (Fin 3)).real
    {ω | ∀ i, cutWeight (⊤ : SimpleGraph (Fin 3)) (fun _ => (1 : ℝ)) (ω i) ≤ 0} ≤ exp (-4) := by
  have h := measureReal_fairRuns_forall_cutWeight_le_le (G := (⊤ : SimpleGraph (Fin 3)))
    (w := fun _ => (1 : ℝ)) (k := 8) (by norm_num) (fun _ _ => zero_le_one)
    (t := 3 / 2) (by norm_num)
  rw [totalWeight_triangle] at h
  norm_num at h
  exact h

end Cslib.Algorithms.Lean.MaxCut
