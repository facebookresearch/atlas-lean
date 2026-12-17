/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BhattacharyyaCoeff
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Chernoff information of finite distributions

For real vectors `P` and `Q` on a finite type, the Chernoff coefficient is
`∑ y, P y ^ τ * Q y ^ (1 - τ)` and the Chernoff information is

`D*(P, Q) = -inf_{0 ≤ τ ≤ 1} log (∑ y, P y ^ τ * Q y ^ (1 - τ))`.

When a permutation of the alphabet exchanges two nonnegative vectors `P` and `Q`, the infimum
is attained at `τ = 1/2`, so `D*(P, Q)` is minus the logarithm of the Bhattacharyya coefficient
`∑ y, √(P y * Q y)`. For the pair Bernoulli(`θ`), Bernoulli(`1 - θ`) with `0 < θ < 1` this value
is `KL(1/2 ‖ θ) = (1/2) log ((1/2) / θ) + (1/2) log ((1/2) / (1 - θ))`, and
`exp (-KL(1/2 ‖ θ)) = 2 √(θ (1 - θ))`.

## Main definitions

* `chernoffCoeff P Q τ = ∑ y, P y ^ τ * Q y ^ (1 - τ)`.
* `chernoffInformation P Q = -⨅ τ ∈ [0, 1], log (chernoffCoeff P Q τ)`.
* `bernoulliMass θ`: the vector `true ↦ θ`, `false ↦ 1 - θ` on `Bool`.
* `bernoulliKL a b = a log (a / b) + (1 - a) log ((1 - a) / (1 - b))`.

## Main results

* `chernoffInformation_eq_of_swap`: for nonnegative `P` and `Q` with positive Bhattacharyya
  coefficient and a permutation `σ` with `P (σ y) = Q y` and `Q (σ y) = P y` for every `y`,
  `chernoffInformation P Q = -log (bhattacharyyaCoeff P Q)`.
* `exp_neg_chernoffInformation_eq_of_swap`: under the same hypotheses,
  `exp (-chernoffInformation P Q) = bhattacharyyaCoeff P Q`.
* `chernoffInformation_bernoulliMass`: for `0 < θ < 1`, the Chernoff information of
  `bernoulliMass θ` and `bernoulliMass (1 - θ)` is `bernoulliKL (1/2) θ`.
* `exp_neg_bernoulliKL_half`: for `0 < θ < 1`, `exp (-bernoulliKL (1/2) θ) = 2 √(θ (1 - θ))`.
* `bernoulliKL_half_pos`: for `0 < θ < 1` with `θ ≠ 1/2`, `0 < bernoulliKL (1/2) θ`.

## References

* Yuxin Chen, Govinda Kamath, Changho Suh and David Tse, "Community Recovery in Graphs with
  Locality", ICML 2016, PMLR 48; preprint arXiv:1602.03828, Section 2.4, equations (3) and (4).
-/

@[expose] public section

namespace MathlibExt.InformationTheory

open MathlibExt.Quantum.ClassicalFuchsVanDeGraaf (bhattacharyyaCoeff)

variable {S : Type*} [Fintype S]

/-- **Chernoff coefficient.** For `P Q : S → ℝ` on a finite type and `τ : ℝ`,
`chernoffCoeff P Q τ = ∑ y, P y ^ τ * Q y ^ (1 - τ)`, with real powers (`Real.rpow`, so
`0 ^ 0 = 1` and `0 ^ τ = 0` for `τ ≠ 0`).

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 2.4, equation (3). -/
noncomputable def chernoffCoeff (P Q : S → ℝ) (τ : ℝ) : ℝ :=
  ∑ y, P y ^ τ * Q y ^ (1 - τ)

/-- **Chernoff information.** For `P Q : S → ℝ` on a finite type,
`chernoffInformation P Q = -⨅ τ ∈ [0, 1], log (chernoffCoeff P Q τ)`, that is
`D*(P, Q) = -inf_{0 ≤ τ ≤ 1} log (∑ y, P y ^ τ * Q y ^ (1 - τ))`. Lean conventions:
`Real.log 0 = 0`, `Real.log x = Real.log |x|`, and the real infimum of a family with no lower
bound is `0`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 2.4, equation (3). -/
noncomputable def chernoffInformation (P Q : S → ℝ) : ℝ :=
  -⨅ τ : Set.Icc (0 : ℝ) 1, Real.log (chernoffCoeff P Q τ)

/-- **Bernoulli mass vector.** For a real `θ`, `bernoulliMass θ true = θ` and
`bernoulliMass θ false = 1 - θ`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 2.4, the pair Bernoulli(`θ`), Bernoulli(`1 - θ`) before equation (4). -/
noncomputable def bernoulliMass (θ : ℝ) : Bool → ℝ := fun b => if b then θ else 1 - θ

/-- **Bernoulli Kullback–Leibler divergence.** For reals `a` and `b`,
`bernoulliKL a b = a * log (a / b) + (1 - a) * log ((1 - a) / (1 - b))`, the expression written
`KL(a ‖ b)` for Bernoulli(`a`) and Bernoulli(`b`). Lean conventions: `x / 0 = 0` and
`Real.log 0 = 0`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 2.4, equation (4) (the case `a = 1/2`). -/
noncomputable def bernoulliKL (a b : ℝ) : ℝ :=
  a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b))

private theorem two_sqrt_mul_le_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * √(a * b) ≤ a + b := by
  rw [Real.sqrt_mul ha]
  nlinarith [sq_nonneg (√a - √b), Real.sq_sqrt ha, Real.sq_sqrt hb]

private theorem rpow_mul_rpow_one_sub {x : ℝ} (hx : 0 ≤ x) (τ : ℝ) :
    x ^ τ * x ^ (1 - τ) = x := by
  have h : τ + (1 - τ) = 1 := by ring
  rw [← Real.rpow_add' hx (by rw [h]; norm_num), h, Real.rpow_one]

/-- **Chernoff coefficient at one half.** For `P Q : S → ℝ` on a finite type with `P`
nonnegative, `chernoffCoeff P Q (1/2)` equals the Bhattacharyya coefficient `∑ y, √(P y * Q y)`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 2.4, equation (3) at `τ = 1/2`. -/
theorem chernoffCoeff_half {P Q : S → ℝ} (hP : ∀ y, 0 ≤ P y) :
    chernoffCoeff P Q (1 / 2) = bhattacharyyaCoeff P Q := by
  unfold chernoffCoeff bhattacharyyaCoeff
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.sqrt_mul (hP y), Real.sqrt_eq_rpow,
    Real.sqrt_eq_rpow]

/-- **Chernoff coefficient of an exchanged pair is symmetric.** For `P Q : S → ℝ` on a finite
type and a permutation `σ` of `S` with `P (σ y) = Q y` and `Q (σ y) = P y` for every `y`,
`chernoffCoeff P Q (1 - τ) = chernoffCoeff P Q τ` for every real `τ`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 2.4, equation (3). -/
theorem chernoffCoeff_one_sub_of_swap {P Q : S → ℝ} (σ : S ≃ S) (hσP : ∀ y, P (σ y) = Q y)
    (hσQ : ∀ y, Q (σ y) = P y) (τ : ℝ) :
    chernoffCoeff P Q (1 - τ) = chernoffCoeff P Q τ := by
  unfold chernoffCoeff
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hσP, hσQ, sub_sub_cancel, mul_comm]

/-- **Bhattacharyya bound for an exchanged pair.** For nonnegative `P` and `Q` on a finite type
and a permutation `σ` of `S` with `P (σ y) = Q y` and `Q (σ y) = P y` for every `y`, the
Bhattacharyya coefficient `∑ y, √(P y * Q y)` is at most `chernoffCoeff P Q τ` for every real
`τ`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 2.4, equation (3). -/
theorem bhattacharyyaCoeff_le_chernoffCoeff_of_swap {P Q : S → ℝ} (hP : ∀ y, 0 ≤ P y)
    (hQ : ∀ y, 0 ≤ Q y) (σ : S ≃ S) (hσP : ∀ y, P (σ y) = Q y) (hσQ : ∀ y, Q (σ y) = P y)
    (τ : ℝ) : bhattacharyyaCoeff P Q ≤ chernoffCoeff P Q τ := by
  have key : 2 * bhattacharyyaCoeff P Q ≤ chernoffCoeff P Q τ + chernoffCoeff P Q (1 - τ) := by
    unfold bhattacharyyaCoeff chernoffCoeff
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    have hprod : (P y ^ τ * Q y ^ (1 - τ)) * (P y ^ (1 - τ) * Q y ^ (1 - (1 - τ))) =
        P y * Q y := by
      rw [sub_sub_cancel]
      calc (P y ^ τ * Q y ^ (1 - τ)) * (P y ^ (1 - τ) * Q y ^ τ)
          = (P y ^ τ * P y ^ (1 - τ)) * (Q y ^ τ * Q y ^ (1 - τ)) := by ring
        _ = P y * Q y := by rw [rpow_mul_rpow_one_sub (hP y), rpow_mul_rpow_one_sub (hQ y)]
    rw [← hprod]
    exact two_sqrt_mul_le_add
      (mul_nonneg (Real.rpow_nonneg (hP y) _) (Real.rpow_nonneg (hQ y) _))
      (mul_nonneg (Real.rpow_nonneg (hP y) _) (Real.rpow_nonneg (hQ y) _))
  rw [chernoffCoeff_one_sub_of_swap σ hσP hσQ] at key
  linarith

/-- **Chernoff information of an exchanged pair.** For nonnegative `P` and `Q` on a finite type
whose Bhattacharyya coefficient `∑ y, √(P y * Q y)` is positive, and a permutation `σ` of `S`
with `P (σ y) = Q y` and `Q (σ y) = P y` for every `y`,
`chernoffInformation P Q = -log (∑ y, √(P y * Q y))`, the value at `τ = 1/2` of
`-log (chernoffCoeff P Q τ)`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 2.4, equation (3), and Theorem 5, equation (16). -/
theorem chernoffInformation_eq_of_swap {P Q : S → ℝ} (hP : ∀ y, 0 ≤ P y) (hQ : ∀ y, 0 ≤ Q y)
    (σ : S ≃ S) (hσP : ∀ y, P (σ y) = Q y) (hσQ : ∀ y, Q (σ y) = P y)
    (hB : 0 < bhattacharyyaCoeff P Q) :
    chernoffInformation P Q = -Real.log (bhattacharyyaCoeff P Q) := by
  unfold chernoffInformation
  congr 1
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, le_refl 0, zero_le_one⟩⟩
  have hlow : ∀ τ : Set.Icc (0 : ℝ) 1,
      Real.log (bhattacharyyaCoeff P Q) ≤ Real.log (chernoffCoeff P Q τ) := fun τ =>
    Real.log_le_log hB (bhattacharyyaCoeff_le_chernoffCoeff_of_swap hP hQ σ hσP hσQ τ)
  have hbdd : BddBelow (Set.range fun τ : Set.Icc (0 : ℝ) 1 =>
      Real.log (chernoffCoeff P Q τ)) := ⟨_, by rintro _ ⟨τ, rfl⟩; exact hlow τ⟩
  apply le_antisymm
  · calc (⨅ τ : Set.Icc (0 : ℝ) 1, Real.log (chernoffCoeff P Q τ))
        ≤ Real.log (chernoffCoeff P Q ((⟨1 / 2, by norm_num, by norm_num⟩ :
            Set.Icc (0 : ℝ) 1) : ℝ)) := ciInf_le hbdd _
      _ = Real.log (bhattacharyyaCoeff P Q) := by rw [← chernoffCoeff_half hP]
  · exact le_ciInf hlow

/-- **Exponential of minus the Chernoff information of an exchanged pair.** For nonnegative `P`
and `Q` on a finite type whose Bhattacharyya coefficient is positive, and a permutation `σ` of `S`
with `P (σ y) = Q y` and `Q (σ y) = P y` for every `y`,
`exp (-chernoffInformation P Q) = ∑ y, √(P y * Q y)`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 2.4, equation (3). -/
theorem exp_neg_chernoffInformation_eq_of_swap {P Q : S → ℝ} (hP : ∀ y, 0 ≤ P y)
    (hQ : ∀ y, 0 ≤ Q y) (σ : S ≃ S) (hσP : ∀ y, P (σ y) = Q y) (hσQ : ∀ y, Q (σ y) = P y)
    (hB : 0 < bhattacharyyaCoeff P Q) :
    Real.exp (-chernoffInformation P Q) = bhattacharyyaCoeff P Q := by
  rw [chernoffInformation_eq_of_swap hP hQ σ hσP hσQ hB, neg_neg, Real.exp_log hB]

/-- **Bhattacharyya coefficient of a Bernoulli pair.** For every real `θ`, the Bhattacharyya
coefficient of `bernoulliMass θ` and `bernoulliMass (1 - θ)` is `2 √(θ (1 - θ))`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 2.4, equation (4). -/
theorem bhattacharyyaCoeff_bernoulliMass (θ : ℝ) :
    bhattacharyyaCoeff (bernoulliMass θ) (bernoulliMass (1 - θ)) = 2 * √(θ * (1 - θ)) := by
  simp only [bhattacharyyaCoeff, bernoulliMass, Fintype.sum_bool, ↓reduceIte,
    Bool.false_eq_true]
  rw [sub_sub_cancel, mul_comm (1 - θ) θ]
  ring

/-- **Kullback–Leibler divergence from one half, closed form.** For `0 < θ < 1`,
`bernoulliKL (1/2) θ = -log (2 √(θ (1 - θ)))`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 2.4, equation (4). -/
theorem bernoulliKL_half_eq {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    bernoulliKL (1 / 2) θ = -Real.log (2 * √(θ * (1 - θ))) := by
  have h1' : 0 < 1 - θ := by linarith
  have hA : Real.log (1 / 2 / θ) = -Real.log 2 - Real.log θ := by
    rw [Real.log_div (by norm_num) h0.ne', one_div, Real.log_inv]
  have hB : Real.log ((1 - 1 / 2) / (1 - θ)) = -Real.log 2 - Real.log (1 - θ) := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.log_div (by norm_num) h1'.ne', one_div,
      Real.log_inv]
  have hC : Real.log (2 * √(θ * (1 - θ))) = Real.log 2 + (Real.log θ + Real.log (1 - θ)) / 2 := by
    rw [Real.log_mul two_ne_zero (Real.sqrt_pos.mpr (mul_pos h0 h1')).ne',
      Real.log_sqrt (mul_pos h0 h1').le, Real.log_mul h0.ne' h1'.ne']
  unfold bernoulliKL
  rw [hA, hB, hC]
  ring

/-- **Exponential of minus the divergence from one half.** For `0 < θ < 1`,
`exp (-bernoulliKL (1/2) θ) = 2 √(θ (1 - θ))`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 2.4, equation (4). -/
theorem exp_neg_bernoulliKL_half {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    Real.exp (-bernoulliKL (1 / 2) θ) = 2 * √(θ * (1 - θ)) := by
  rw [bernoulliKL_half_eq h0 h1, neg_neg,
    Real.exp_log (mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos h0 (by linarith))))]

/-- **Chernoff information of Bernoulli(`θ`) and Bernoulli(`1 - θ`).** For `0 < θ < 1`, the
Chernoff information of `bernoulliMass θ` and `bernoulliMass (1 - θ)` is
`bernoulliKL (1/2) θ = (1/2) log ((1/2) / θ) + (1/2) log ((1/2) / (1 - θ))`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 2.4, equation (4). -/
theorem chernoffInformation_bernoulliMass {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    chernoffInformation (bernoulliMass θ) (bernoulliMass (1 - θ)) = bernoulliKL (1 / 2) θ := by
  have hB : 0 < bhattacharyyaCoeff (bernoulliMass θ) (bernoulliMass (1 - θ)) := by
    rw [bhattacharyyaCoeff_bernoulliMass]
    exact mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos h0 (by linarith)))
  have hP : ∀ b, 0 ≤ bernoulliMass θ b := fun b => by
    cases b <;> simp only [bernoulliMass, ↓reduceIte, Bool.false_eq_true] <;> linarith
  have hQ : ∀ b, 0 ≤ bernoulliMass (1 - θ) b := fun b => by
    cases b <;> simp only [bernoulliMass, ↓reduceIte, Bool.false_eq_true] <;> linarith
  rw [chernoffInformation_eq_of_swap hP hQ
      ⟨fun b => !b, fun b => !b, Bool.not_not, Bool.not_not⟩
      (fun b => by cases b <;> simp [bernoulliMass])
      (fun b => by cases b <;> simp [bernoulliMass]) hB,
    bhattacharyyaCoeff_bernoulliMass, bernoulliKL_half_eq h0 h1]

/-- **Positivity of the divergence from one half.** For `0 < θ < 1` with `θ ≠ 1/2`,
`0 < bernoulliKL (1/2) θ`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 2.4, equation (4). -/
theorem bernoulliKL_half_pos {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (hne : θ ≠ 1 / 2) :
    0 < bernoulliKL (1 / 2) θ := by
  rw [bernoulliKL_half_eq h0 h1, neg_pos]
  have hpos : 0 < θ * (1 - θ) := mul_pos h0 (by linarith)
  have hsq : 0 < (θ - 1 / 2) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hne)))
  have hlt : θ * (1 - θ) < (1 / 2) ^ 2 := by nlinarith
  have hs := Real.sqrt_lt_sqrt hpos.le hlt
  rw [Real.sqrt_sq (by norm_num)] at hs
  exact Real.log_neg (mul_pos two_pos (Real.sqrt_pos.mpr hpos)) (by linarith)

end MathlibExt.InformationTheory

end
