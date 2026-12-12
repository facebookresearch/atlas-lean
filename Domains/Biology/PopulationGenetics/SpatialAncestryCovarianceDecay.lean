/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import MathlibExt.Probability.HoeffdingBounded
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Estimating a spatial allele-frequency covariance from diploid genotypes -/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

namespace SpatialAncestry

noncomputable section

private abbrev halfDose (x : Fin 3) : ℝ := (x.val : ℝ) / 2
private abbrev factorialDose (x : Fin 3) : ℝ := ((x.val : ℝ) ^ 2 - x.val) / 2

/-- For a column of diploid genotypes taking values in `{0,1,2}`, the estimated allele frequency
is the average half-dosage. The empty-column convention is zero.

Sources:
- A. Bhaskar, A. Javanmard, T. A. Courtade and D. Tse, Bioinformatics 33 (2017), 879–885,
  doi:10.1093/bioinformatics/btw720, Supplementary Theorem 1, equation (11). -/
def alleleMean {n : ℕ} (x : Fin n → Fin 3) : ℝ := 𝔼 i, halfDose (x i)

/-- For a genotype column at each locus and individuals `i,j`, average the product of their
half-dosages centered by the column's estimated allele frequency. An empty average is zero.

Sources:
- Bhaskar, Javanmard, Courtade and Tse, doi:10.1093/bioinformatics/btw720,
  Supplementary Theorem 1, equation (12). -/
def pairEstimate {n p : ℕ} (x : Fin p → Fin n → Fin 3) (i j : Fin n) : ℝ :=
  𝔼 l, (halfDose (x l i) - alleleMean (x l)) * (halfDose (x l j) - alleleMean (x l))

/-- For diploid counts `x` at each individual and locus, estimate the common zero-lag covariance
by averaging over loci the difference between the within-locus average of `(x²-x)/2` and the
squared estimated allele frequency. An empty average is zero.

Sources:
- Bhaskar, Javanmard, Courtade and Tse, doi:10.1093/bioinformatics/btw720,
  Supplementary Theorem 1, equation (13). -/
def originEstimate {n p : ℕ} (x : Fin p → Fin n → Fin 3) : ℝ :=
  𝔼 l, (𝔼 i, factorialDose (x l i)) - alleleMean (x l) ^ 2

private abbrev MomentIndex (n : ℕ) := (Fin n × Fin n) ⊕ Fin n

private def raw {n : ℕ} (a : MomentIndex n) (x : Fin n → Fin 3) : ℝ :=
  a.elim (fun ij ↦ halfDose (x ij.1) * halfDose (x ij.2)) (fun i ↦ factorialDose (x i))

private lemma raw_mem {n : ℕ} (a : MomentIndex n) (x : Fin n → Fin 3) : raw a x ∈ Set.Icc 0 1 := by
  have hy (i : Fin n) : halfDose (x i) ∈ Set.Icc 0 1 := by
    obtain ⟨k, hk⟩ := x i
    interval_cases k <;> norm_num [halfDose, Set.mem_Icc]
  cases a with
  | inl ij => exact ⟨mul_nonneg (hy _).1 (hy _).1, mul_le_one₀ (hy _).2 (hy _).1 (hy _).2⟩
  | inr i =>
    change factorialDose (x i) ∈ Set.Icc 0 1
    obtain ⟨k, hk⟩ := x i
    interval_cases k <;> norm_num [factorialDose, Set.mem_Icc]

-- A common two-sided error bound for all raw second and factorial moments. Keeping the
-- two types of moment separate is important: squaring a single half-dose adds sampling noise.
private lemma raw_failure_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n p : ℕ} (hp : 0 < p) (hn : 0 < n)
    {X : Fin p → Ω → Fin n → Fin 3} (hX : iIndepFun X P) (hm : ∀ l, Measurable (X l)) :
    let t := Real.sqrt (2 * Real.log (n + 1) / p)
    let bad (a : MomentIndex n) := {ω | 5 / 4 * t ≤
      |(𝔼 l, raw a (X l ω)) - (𝔼 l, ∫ w, raw a (X l w) ∂P)|}
    P.real (⋃ a, bad a) ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
  intro t bad
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hN : (0 : ℝ) < n + 1 := by positivity
  have hlog : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  have ht : t ^ 2 = 2 * Real.log (n + 1) / p := Real.sq_sqrt (by positivity)
  have hpt : (p : ℝ) * t ^ 2 = 2 * Real.log (n + 1) := by rw [ht]; field_simp
  have htail (a : MomentIndex n) : P.real (bad a) ≤ 2 / ((n : ℝ) + 1) ^ 5 := by
    have hme : Measurable (raw a) := Measurable.of_discrete
    have h := MathlibExt.Probability.HoeffdingBounded.measureReal_abs_avg_sub_ge_le
      (hX.comp (fun _ ↦ raw a) (fun _ ↦ hme)) (fun l ↦ (hme.comp (hm l)).aemeasurable)
      (a := 0) (b := 1) (fun l ↦ ae_of_all _ fun ω ↦ raw_mem a (X l ω))
      (t := 5 / 4 * t) (by dsimp [t]; positivity)
    have he : -2 * (p : ℝ) * (5 / 4 * t) ^ 2 ≤ -5 * Real.log ((n : ℝ) + 1) := by
      nlinarith only [hpt, hlog]
    have hexp : Real.exp (-5 * Real.log ((n : ℝ) + 1)) = (((n : ℝ) + 1) ^ 5)⁻¹ := by
      rw [show -5 * Real.log ((n : ℝ) + 1) = -(5 * Real.log ((n : ℝ) + 1)) by ring,
        Real.exp_neg, show 5 * Real.log ((n : ℝ) + 1) = (5 : ℕ) * Real.log (n + 1) by norm_num,
        Real.exp_nat_mul, Real.exp_log hN]
    have ha := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by norm_num : (0 : ℝ) ≤ 2)
    rw [hexp] at ha
    simpa [bad, Fintype.expect_eq_sum_div_card, div_eq_inv_mul, Function.comp_def, mul_comm] using
      h.trans (by simpa [div_eq_mul_inv] using ha)
  calc P.real (⋃ a, bad a) ≤ ∑ a, P.real (bad a) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _a : MomentIndex n, 2 / ((n : ℝ) + 1) ^ 5 := sum_le_sum fun a _ ↦ htail a
    _ ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
      simp only [sum_const, card_univ, MomentIndex, Fintype.card_sum, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul]
      field_simp
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ n by positivity) 3,
        pow_nonneg (show (0 : ℝ) ≤ n by positivity) 4,
        pow_nonneg (show (0 : ℝ) ≤ n by positivity) 5]

end

end SpatialAncestry
