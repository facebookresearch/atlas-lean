/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import MathlibExt.Probability.Distributions.Multinomial
import Mathlib.Tactic.Ring

/-!
# Signed trend scores for two-row contingency tables

The row contrast and the pooled, centered score products are defined for any finite column set.
For three columns they have pairwise-difference formulas, which do not require division by a
row or column total. In particular a zero count does not require dropping a column.
-/

@[expose] public section

namespace ContingencyTable

/-- For real rows `r,s` on a finite column set and real scores `w`, the unstandardized trend
contrast is `∑ᵢ wᵢ (S rᵢ − R sᵢ)`, where `R = ∑ᵢ rᵢ` and `S = ∑ᵢ sᵢ`.

Sources:
- Z. Chen, *BMC Genomics* 15:358 (2014), Methods, CATT display (finite-column form). -/
noncomputable def trendContrast {ι : Type*} [Fintype ι] (r s w : ι → ℝ) : ℝ :=
  ∑ i, w i * ((∑ j, s j) * r i - (∑ j, r j) * s i)

/-- For real masses `n` and two real score vectors `w,v` on a finite set, the centered cross
product is `N ∑ᵢ nᵢ wᵢ vᵢ − (∑ᵢ nᵢ wᵢ)(∑ᵢ nᵢ vᵢ)`, where `N = ∑ᵢ nᵢ`. For nonnegative masses
and positive `N` this is `N²` times the covariance under the weights `nᵢ/N`.

Sources:
- Z. Chen, *BMC Genomics* 15:358 (2014), Methods, CATT denominator (polarized here). -/
noncomputable def scoreProduct {ι : Type*} [Fintype ι] (n w v : ι → ℝ) : ℝ :=
  (∑ i, n i) * (∑ i, n i * w i * v i) - (∑ i, n i * w i) * ∑ i, n i * v i

/-- The signed Cochran–Armitage statistic of real rows `r,s` on a finite column set with real
scores `w` is `√N U / √(R S V)`, where `R,S` are row sums, `N = R + S`, `U` is their trend
contrast, and `V` is the pooled centered score product of `w` with itself. The statistical
formula is for counts and a positive denominator; division by zero gives zero here.

Sources:
- Z. Chen, *BMC Genomics* 15:358 (2014), Methods, CATT display (finite-column form). -/
noncomputable def trendZ {ι : Type*} [Fintype ι] (r s w : ι → ℝ) : ℝ :=
  √((∑ i, r i) + ∑ i, s i) * trendContrast r s w /
    √((∑ i, r i) * (∑ i, s i) * scoreProduct (r + s) w w)

/-- For real column masses `n` and scores `w,v` on a finite set, normalize their centered
product by the square root of the product of the two centered self-products. For nonnegative
masses with both variances positive this is the weighted Pearson correlation; the algebraic
extension gives zero when either variance vanishes.

Sources:
- Z. Chen, *BMC Genomics* 15:358 (2014), Methods, MERT correlation (generalized here). -/
noncomputable def scoreCorrelation {ι : Type*} [Fintype ι] (n w v : ι → ℝ) : ℝ :=
  scoreProduct n w v / √(scoreProduct n w w * scoreProduct n v v)

/-- For any two real three-column rows and real scores, the trend contrast is the sum over the
three pairs `i < j` of `(wⱼ − wᵢ)(rⱼ sᵢ − rᵢ sⱼ)`.

Sources:
- Derived here from Chen, *BMC Genomics* 15:358 (2014), Methods, CATT numerator. -/
theorem trendContrast_three (r s w : Fin 3 → ℝ) :
    trendContrast r s w = (w 1 - w 0) * (r 1 * s 0 - r 0 * s 1) +
      (w 2 - w 0) * (r 2 * s 0 - r 0 * s 2) + (w 2 - w 1) * (r 2 * s 1 - r 1 * s 2) := by
  simp only [trendContrast, Fin.sum_univ_three]
  ring

/-- For any real masses and scores on three columns the centered cross product is the sum
of `nᵢ nⱼ (wⱼ − wᵢ)(vⱼ − vᵢ)` over the three unordered pairs.

Sources:
- Derived here from Chen, *BMC Genomics* 15:358 (2014), Methods, CATT denominator. -/
theorem scoreProduct_three (n w v : Fin 3 → ℝ) :
    scoreProduct n w v = n 0 * n 1 * (w 1 - w 0) * (v 1 - v 0) +
      n 0 * n 2 * (w 2 - w 0) * (v 2 - v 0) + n 1 * n 2 * (w 2 - w 1) * (v 2 - v 1) := by
  simp only [scoreProduct, Fin.sum_univ_three]
  ring

/-- With two nonnegative real three-column rows, the squared signed statistic is the rational
expression `N U² / (R S V)` for every real score vector. This includes zero margins and zero
pooled variance, where division by zero is zero.

Sources:
- Derived here from Chen, *BMC Genomics* 15:358 (2014), Methods, CATT display. -/
theorem trendZ_sq {r s : Fin 3 → ℝ} (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, 0 ≤ s i)
    (w : Fin 3 → ℝ) :
    trendZ r s w ^ 2 = ((∑ i, r i) + ∑ i, s i) * trendContrast r s w ^ 2 /
      ((∑ i, r i) * (∑ i, s i) * scoreProduct (r + s) w w) := by
  have hV : 0 ≤ scoreProduct (r + s) w w := by
    rw [scoreProduct_three]
    have hn (i : Fin 3) : 0 ≤ (r + s) i := add_nonneg (hr i) (hs i)
    simpa only [sq, mul_assoc] using
      add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (hn 0) (hn 1)) (sq_nonneg (w 1 - w 0)))
        (mul_nonneg (mul_nonneg (hn 0) (hn 2)) (sq_nonneg (w 2 - w 0))))
        (mul_nonneg (mul_nonneg (hn 1) (hn 2)) (sq_nonneg (w 2 - w 1)))
  have hR := Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ hr i)
  have hS := Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ hs i)
  rw [trendZ, div_pow, mul_pow, Real.sq_sqrt (add_nonneg hR hS),
    Real.sq_sqrt (mul_nonneg (mul_nonneg hR hS) hV)]

/-- For real rows on a finite column set with both row sums nonzero, the trend contrast equals
`R S` times the difference of the row mean scores, `∑ᵢ wᵢ (rᵢ/R − sᵢ/S)`.

Sources:
- Derived here from Chen, *BMC Genomics* 15:358 (2014), Methods, CATT numerator. -/
theorem trendContrast_eq_scaled_mean_difference {ι : Type*} [Fintype ι] (r s w : ι → ℝ)
    (hr : (∑ i, r i) ≠ 0) (hs : (∑ i, s i) ≠ 0) :
    trendContrast r s w = (∑ i, r i) * (∑ i, s i) *
      ∑ i, w i * (r i / (∑ j, r j) - s i / (∑ j, s j)) := by
  rw [trendContrast, Finset.mul_sum Finset.univ _ ((∑ i, r i) * ∑ i, s i)]
  exact Finset.sum_congr rfl fun i _ ↦ by field_simp; ring

/-- The signed trend statistic of two real rows `r,s` on a finite column set equals `√(R+S)`
times the pooled score–row-indicator correlation. The joint cells have masses `rᵢ,sᵢ`; the
score is `wᵢ` in both rows and the indicator is one in the first row and zero in the second.
The identity includes zero denominators, interpreted as zero. The Pearson interpretation is for
nonnegative masses with positive total and positive variances.

Sources:
- Armitage, *Biometrics* 11 (1955), 375–386; signed form derived here from the CATT. -/
theorem trendZ_eq_sqrt_mul_scoreCorrelation {ι : Type*} [Fintype ι] (r s w : ι → ℝ) :
    trendZ r s w = √((∑ i, r i) + ∑ i, s i) * scoreCorrelation (Sum.elim r s)
      (Sum.elim w w) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) := by
  let m := Sum.elim r s
  let W := Sum.elim w w
  let Y : ι ⊕ ι → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
  have hu : trendContrast r s w = (∑ i, r i * w i) * (∑ i, s i) -
      (∑ i, s i * w i) * ∑ i, r i := by
    rw [trendContrast, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hc : scoreProduct m W Y = trendContrast r s w := by
    simp [scoreProduct, m, W, Y, Fintype.sum_sum_type, hu]
    ring
  have hw : scoreProduct m W W = scoreProduct (r + s) w w := by
    simp [scoreProduct, m, W, Fintype.sum_sum_type, add_mul, Finset.sum_add_distrib]
  have hy : scoreProduct m Y Y = (∑ i, r i) * ∑ i, s i := by
    simp [scoreProduct, m, Y, Fintype.sum_sum_type]
    ring
  change trendZ r s w = _ * (scoreProduct m W Y / √(scoreProduct m W W * scoreProduct m Y Y))
  rw [hc, hw, hy, trendZ, mul_comm (scoreProduct (r + s) w w), mul_div_assoc]

open Finset ProbabilityTheory in
private theorem weighted_count_mean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ℕ) {p : ι → ℝ} (hp : ∑ i, p i = 1) (hp₀ : ∀ i, 0 ≤ p i) (w : ι → ℝ) :
    ∑ a ∈ piAntidiag univ N, (∑ i, w i * (a i : ℝ)) * multinomialReal N p a =
      N * ∑ i, w i * p i := by
  calc _ = ∑ i, w i * ∑ a ∈ piAntidiag univ N, (a i : ℝ) * multinomialReal N p a := by
          simp only [sum_mul, mul_sum, mul_assoc]
          rw [sum_comm]
    _ = _ := by
      simp only [sum_mul_multinomialReal hp hp₀, mul_sum]
      exact sum_congr rfl fun i _ ↦ by ring

open Finset ProbabilityTheory in
/-- For finite columns, two independent multinomial rows of sizes `R,S`, nonnegative cell
probabilities `p,q` each summing to one, and real scores `w`, the mean unstandardized trend
contrast is `R S ∑ᵢ wᵢ (pᵢ − qᵢ)`. The expectation is the finite sum against the actual
product mass function, including zero row sizes or zero cell probabilities.

Sources:
- Derived here from Chen, *BMC Genomics* 15:358 (2014), Methods, trinomial sampling. -/
theorem mean_trendContrast {ι : Type*} [Fintype ι] [DecidableEq ι] (R S : ℕ)
    {p q : ι → ℝ} (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1)
    (hp₀ : ∀ i, 0 ≤ p i) (hq₀ : ∀ i, 0 ≤ q i) (w : ι → ℝ) :
    ∑ a ∈ piAntidiag univ R, ∑ b ∈ piAntidiag univ S,
        trendContrast (fun i ↦ (a i : ℝ)) (fun i ↦ (b i : ℝ)) w *
          multinomialReal R p a * multinomialReal S q b =
      (R : ℝ) * S * ∑ i, w i * (p i - q i) := by
  let X (a : ι → ℕ) := ∑ i, w i * (a i : ℝ)
  have hrow {M : ℕ} {a : ι → ℕ} (ha : a ∈ piAntidiag univ M) : ∑ i, (a i : ℝ) = M := by
    exact_mod_cast (mem_piAntidiag.mp ha).1
  have huv {a b : ι → ℕ} (ha : a ∈ piAntidiag univ R) (hb : b ∈ piAntidiag univ S) :
      trendContrast (fun i ↦ (a i : ℝ)) (fun i ↦ (b i : ℝ)) w = S * X a - R * X b := by
    simp only [trendContrast, hrow ha, hrow hb, X, mul_sub, sum_sub_distrib, mul_sum]
    congr 1 <;> exact sum_congr rfl fun i _ ↦ by ring
  have inner {a : ι → ℕ} (ha : a ∈ piAntidiag univ R) :
      (∑ b ∈ piAntidiag univ S, trendContrast (fun i ↦ (a i : ℝ)) (fun i ↦ (b i : ℝ)) w *
        multinomialReal R p a * multinomialReal S q b) =
        (S * X a * multinomialReal R p a) * (∑ b ∈ piAntidiag univ S, multinomialReal S q b) -
        (R * multinomialReal R p a) * ∑ b ∈ piAntidiag univ S, X b * multinomialReal S q b := by
    rw [mul_sum (piAntidiag univ S) (multinomialReal S q),
      mul_sum (piAntidiag univ S) (fun b ↦ X b * multinomialReal S q b), ← sum_sub_distrib]
    exact sum_congr rfl fun b hb ↦ by rw [huv ha hb]; ring
  rw [sum_congr rfl (fun a ha ↦ inner ha)]
  simp only [sum_multinomialReal hq, mul_one, X, weighted_count_mean S hq hq₀, sum_sub_distrib]
  rw [show (∑ a ∈ piAntidiag univ R, S * (∑ i, w i * (a i : ℝ)) * multinomialReal R p a) =
      S * ∑ a ∈ piAntidiag univ R, (∑ i, w i * (a i : ℝ)) * multinomialReal R p a by
        rw [mul_sum (piAntidiag univ R)]
        exact sum_congr rfl fun a _ ↦ mul_assoc _ _ _, weighted_count_mean R hp hp₀]
  rw [show (∑ a ∈ piAntidiag univ R, R * multinomialReal R p a * (S * ∑ i, w i * q i)) =
      (R * (S * ∑ i, w i * q i)) * ∑ a ∈ piAntidiag univ R, multinomialReal R p a by
        rw [mul_sum (piAntidiag univ R) (multinomialReal R p)]
        exact sum_congr rfl fun a _ ↦ by ring, sum_multinomialReal hp]
  simp only [mul_sub, sum_sub_distrib]
  ring

end ContingencyTable
