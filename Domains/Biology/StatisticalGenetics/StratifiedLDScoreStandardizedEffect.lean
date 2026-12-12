/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.StratifiedLDScore
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Probability.Moments.Variance

/-!
# Properties of the standardized annotation effect size

This module defines the population annotation standard deviation `annotationSD` and the
standardized annotation effect size `standardizedEffect` of stratified LD-score regression, and
proves `standardizedEffect_spec`: under linear per-SNP effect variances and nonzero total
heritability over `S`, over a probability measure with mean-zero effects the variances expand
in the annotations; for a standardized
genotype matrix with `N ≠ 0` and residual variance `σ²_e = N b + 1`, the expected chi-squared
statistics follow the stratified LD-score regression equation; and the standardized effect has
the closed form `τ*_c = M_h sd_c τ_c / h_g²`, is the normalized one-standard-deviation change
in linear per-SNP heritability, and is invariant under positive annotation rescaling with
inverse coefficient rescaling, under annotation shifts with a compensating all-ones base
coefficient for a base annotation distinct from the shifted one, and under nonzero trait
rescaling.

## References

* S. Gazal, H. K. Finucane, N. A. Furlotte et al., "Linkage disequilibrium-dependent
  architecture of human complex traits shows action of negative selection", Nature Genetics
  49 (2017), 1421–1427, https://doi.org/10.1038/ng.3954, equations (1) and (6)–(8) and the
  Online Methods quintile-heritability formula (preprint numbering).
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.StratifiedLDScoreStandardizedEffectWanted

open MeasureTheory
open MathlibExt.Biology.StatisticalGenetics

/-- The population standard deviation of annotation `c` over the heritability SNP set `S`:
the square root of the mean squared deviation from its finite mean. -/
noncomputable def annotationSD {M : ℕ} {ι : Type*} (S : Finset (Fin M))
    (a : Fin M → ι → ℝ) (c : ι) : ℝ :=
  Real.sqrt (S.expect fun j => (a j c - S.expect (fun k => a k c)) ^ 2)

/-- The change in linear per-SNP heritability when annotation `c` increases from zero by
one standard deviation, with the other annotations fixed at zero, divided by the mean
model-implied per-SNP heritability over `S`. -/
noncomputable def standardizedEffect {M : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset (Fin M)) (a : Fin M → ι → ℝ) (τ : ι → ℝ) (c : ι) : ℝ :=
  (dotProduct τ (Function.update (fun _ => 0) c (annotationSD S a c)) -
    dotProduct τ (fun _ => 0)) / S.expect (fun j => dotProduct τ (a j))

/-- `dotProduct` against a point-updated vector differs from the original only at `c`. -/
private theorem dotProduct_update_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u x : ι → ℝ) (c : ι) (v : ℝ) :
    dotProduct u (Function.update x c v) - dotProduct u x = u c * (v - x c) := by
  have h0 : ∀ b ∈ Finset.univ, b ≠ c →
      (u b * Function.update x c v b - u b * x b) = 0 := by
    intro b _ hb
    rw [Function.update_of_ne hb _ _]
    exact sub_self _
  simp only [dotProduct, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ c) h0, Function.update_self]
  ring

/-- `dotProduct` with a point-updated left vector differs only at `c`. -/
private theorem update_dotProduct_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u y : ι → ℝ) (c : ι) (w : ℝ) :
    dotProduct (Function.update u c w) y - dotProduct u y = (w - u c) * y c := by
  have h0 : ∀ b ∈ Finset.univ, b ≠ c →
      (Function.update u c w b * y b - u b * y b) = 0 := by
    intro b _ hb
    rw [Function.update_of_ne hb _ _]
    exact sub_self _
  simp only [dotProduct, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ c) h0, Function.update_self]
  ring

/-- Per-SNP variances sum to the annotation expansion over any SNP set. -/
private theorem sum_sigma2_eq {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ι : Type*} [Fintype ι]
    (D : StratifiedLDScore.Model μ N M) (a : Fin M → ι → ℝ) (τ : ι → ℝ)
    (hσ : ∀ j, D.sigma2 j = ∑ c, τ c * a j c) (C : Finset (Fin M)) :
    (∑ j ∈ C, D.sigma2 j) = ∑ j ∈ C, ∑ c, a j c * τ c := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hσ j]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

/-- The model-implied per-SNP heritability equals the per-SNP variance. -/
private theorem dotProduct_eq_sigma2 {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ι : Type*} [Fintype ι]
    (D : StratifiedLDScore.Model μ N M) (a : Fin M → ι → ℝ) (τ : ι → ℝ)
    (hσ : ∀ j, D.sigma2 j = ∑ c, τ c * a j c) (j : Fin M) :
    dotProduct τ (a j) = D.sigma2 j := by
  simp only [dotProduct]
  exact (hσ j).symm

/-- The mean of per-SNP values over `S` is the total over `S` divided by the SNP count,
whenever each value equals the per-SNP variance on `S`. -/
private theorem expect_eq_of_forall_eq {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (D : StratifiedLDScore.Model μ N M)
    (S : Finset (Fin M)) (f : Fin M → ℝ)
    (h : ∀ j ∈ S, f j = D.sigma2 j) :
    S.expect (fun j => f j) = (∑ j ∈ S, D.sigma2 j) / (S.card : ℝ) := by
  rw [Finset.expect_eq_sum_div_card]
  congr 1
  exact Finset.sum_congr rfl h

/-- The numerator of the standardized effect: only coordinate `c` contributes. -/
private theorem standardizedEffect_num {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : ι → ℝ) (c : ι) (v : ℝ) :
    dotProduct τ (Function.update (fun _ => 0) c v) - dotProduct τ (fun _ => 0) =
      τ c * v := by
  rw [show Function.update (fun _ => 0) c v = Pi.single (M := fun _ => ℝ) c v from rfl,
    show (fun _ => 0 : ι → ℝ) = 0 from rfl, dotProduct_single, dotProduct_zero,
    sub_zero]

/-- The standardized effect as a ratio, when the model-implied values match the variances. -/
private theorem standardizedEffect_eq_div {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : StratifiedLDScore.Model μ N M) (S : Finset (Fin M))
    (a : Fin M → ι → ℝ) (τ : ι → ℝ)
    (hσ' : ∀ j, dotProduct τ (a j) = D.sigma2 j) (c : ι) :
    standardizedEffect S a τ c =
      (τ c * annotationSD S a c) / ((∑ j ∈ S, D.sigma2 j) / (S.card : ℝ)) := by
  have hnum : dotProduct τ (Function.update (fun _ => 0) c (annotationSD S a c)) -
      dotProduct τ (fun _ => 0) = τ c * annotationSD S a c :=
    standardizedEffect_num τ c _
  have hden : S.expect (fun j => dotProduct τ (a j)) =
      (∑ j ∈ S, D.sigma2 j) / (S.card : ℝ) :=
    expect_eq_of_forall_eq D S _ (fun j _ => hσ' j)
  simp only [standardizedEffect]
  rw [hnum, hden]

/-- Closed form `τ*_c = M_h sd_c τ_c / h_g²` with SNP count, SD and heritability on `S`. -/
private theorem closed_form {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : StratifiedLDScore.Model μ N M) (S : Finset (Fin M))
    (a : Fin M → ι → ℝ) (τ : ι → ℝ)
    (hσ : ∀ j, D.sigma2 j = ∑ c, τ c * a j c) (c : ι) :
    standardizedEffect S a τ c =
      ((S.card : ℝ) * annotationSD S a c / (∑ j ∈ S, D.sigma2 j)) * τ c := by
  have hσ' : ∀ j, dotProduct τ (a j) = D.sigma2 j :=
    fun j => dotProduct_eq_sigma2 D a τ hσ j
  have hbase : standardizedEffect S a τ c =
      (τ c * annotationSD S a c) / ((∑ j ∈ S, D.sigma2 j) / (S.card : ℝ)) :=
    standardizedEffect_eq_div D S a τ hσ' c
  rw [hbase]
  simp only [div_eq_mul_inv, _root_.mul_inv_rev, inv_inv]
  ring

/-- From any annotation vector `x`, raising annotation `c` by one standard deviation
changes the linear per-SNP heritability by `τ c * sd_c`; divided by the mean per-SNP
heritability, this change equals the standardized effect. -/
private theorem oneSD_change {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : StratifiedLDScore.Model μ N M) (S : Finset (Fin M))
    (a : Fin M → ι → ℝ) (τ : ι → ℝ)
    (hσ : ∀ j, D.sigma2 j = ∑ c, τ c * a j c) (c : ι) (x : ι → ℝ) :
    (dotProduct τ (Function.update x c (x c + annotationSD S a c)) - dotProduct τ x) /
      ((∑ j ∈ S, D.sigma2 j) / (S.card : ℝ)) = standardizedEffect S a τ c := by
  have hσ' : ∀ j, dotProduct τ (a j) = D.sigma2 j :=
    fun j => dotProduct_eq_sigma2 D a τ hσ j
  have hbase : standardizedEffect S a τ c =
      (τ c * annotationSD S a c) / ((∑ j ∈ S, D.sigma2 j) / (S.card : ℝ)) :=
    standardizedEffect_eq_div D S a τ hσ' c
  have hnum : dotProduct τ (Function.update x c (x c + annotationSD S a c)) -
      dotProduct τ x = τ c * annotationSD S a c := by
    have h := dotProduct_update_sub τ x c (x c + annotationSD S a c)
    have hβ : (x c + annotationSD S a c) - x c = annotationSD S a c := by ring
    rwa [hβ] at h
  rw [hnum, hbase]

/-- Positive annotation rescaling with inverse coefficient rescaling preserves variances. -/
private theorem rescale_dotProduct {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : StratifiedLDScore.Model μ N M) (a : Fin M → ι → ℝ) (τ : ι → ℝ)
    (hσ : ∀ j, D.sigma2 j = ∑ c, τ c * a j c)
    (c : ι) (α : ℝ) (hα : 0 < α) (j : Fin M) :
    dotProduct (Function.update τ c (τ c / α))
        (Function.update (a j) c (α * a j c)) = D.sigma2 j := by
  have hα0 : α ≠ 0 := ne_of_gt hα
  have hterm : ∀ i, Function.update τ c (τ c / α) i *
      Function.update (a j) c (α * a j c) i = τ i * a j i := by
    intro i
    by_cases hi : i = c
    · subst hi
      simp only [Function.update_self]
      field_simp
    · simp only [Function.update_of_ne hi]
  simp only [dotProduct]
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  exact (hσ j).symm

/-- Rescaling annotation `c` by `α > 0` scales its SD by `α`. -/
private theorem rescale_SD_same {M : ℕ} {ι : Type*} [DecidableEq ι]
    (S : Finset (Fin M)) (a : Fin M → ι → ℝ) (c : ι) (α : ℝ) (hα : 0 < α) :
    annotationSD S (fun j => Function.update (a j) c (α * a j c)) c =
      α * annotationSD S a c := by
  have h1 : ∀ j, (fun j => Function.update (a j) c (α * a j c)) j c = α * a j c :=
    fun j => Function.update_self c _ _
  have hmean : S.expect (fun j => (fun j => Function.update (a j) c (α * a j c)) j c) =
      α * S.expect (fun j => a j c) := by
    have e : (fun j => (fun j => Function.update (a j) c (α * a j c)) j c) =
        (fun j => α * a j c) := funext h1
    rw [e]
    exact (Finset.mul_expect S _ _).symm
  have hdev : ∀ j, ((fun j => Function.update (a j) c (α * a j c)) j c -
      S.expect (fun j => (fun j => Function.update (a j) c (α * a j c)) j c)) ^ 2 =
      α ^ 2 * (a j c - S.expect (fun j => a j c)) ^ 2 := by
    intro j
    rw [h1 j, hmean]
    ring
  have e : (fun j => ((fun j => Function.update (a j) c (α * a j c)) j c -
      S.expect (fun j => (fun j => Function.update (a j) c (α * a j c)) j c)) ^ 2) =
      (fun j => α ^ 2 * (a j c - S.expect (fun j => a j c)) ^ 2) := funext hdev
  have hexp : S.expect (fun j => ((fun j => Function.update (a j) c (α * a j c)) j c -
      S.expect (fun j => (fun j => Function.update (a j) c (α * a j c)) j c)) ^ 2) =
      α ^ 2 * S.expect (fun j => (a j c - S.expect (fun j => a j c)) ^ 2) := by
    rw [e]
    exact (Finset.mul_expect S _ _).symm
  simp only [annotationSD]
  rw [hexp, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα.le]

/-- Rescaling annotation `c` leaves every other annotation's SD unchanged. -/
private theorem rescale_SD_other {M : ℕ} {ι : Type*} [DecidableEq ι]
    (S : Finset (Fin M)) (a : Fin M → ι → ℝ) (c : ι) (α : ℝ) (d : ι) (hd : d ≠ c) :
    annotationSD S (fun j => Function.update (a j) c (α * a j c)) d =
      annotationSD S a d := by
  have h1 : ∀ j, (fun j => Function.update (a j) c (α * a j c)) j d = a j d :=
    fun j => Function.update_of_ne hd _ _
  simp only [annotationSD, h1]

/-- Positive annotation rescaling with inverse coefficient rescaling preserves effects. -/
private theorem rescale_effect {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : StratifiedLDScore.Model μ N M) (S : Finset (Fin M))
    (a : Fin M → ι → ℝ) (τ : ι → ℝ)
    (hσ : ∀ j, D.sigma2 j = ∑ c, τ c * a j c)
    (c : ι) (α : ℝ) (hα : 0 < α) (d : ι) :
    standardizedEffect S (fun j => Function.update (a j) c (α * a j c))
      (Function.update τ c (τ c / α)) d = standardizedEffect S a τ d := by
  have hα0 : α ≠ 0 := ne_of_gt hα
  have hσ' : ∀ j, dotProduct τ (a j) = D.sigma2 j :=
    fun j => dotProduct_eq_sigma2 D a τ hσ j
  have hσR : ∀ j, dotProduct (Function.update τ c (τ c / α))
      ((fun j => Function.update (a j) c (α * a j c)) j) = D.sigma2 j := fun j =>
    rescale_dotProduct D a τ hσ c α hα j
  have hL : standardizedEffect S (fun j => Function.update (a j) c (α * a j c))
      (Function.update τ c (τ c / α)) d =
      ((Function.update τ c (τ c / α)) d *
        annotationSD S (fun j => Function.update (a j) c (α * a j c)) d) /
        ((∑ j ∈ S, D.sigma2 j) / (S.card : ℝ)) :=
    standardizedEffect_eq_div D S _ _ hσR d
  have hR : standardizedEffect S a τ d =
      (τ d * annotationSD S a d) / ((∑ j ∈ S, D.sigma2 j) / (S.card : ℝ)) :=
    standardizedEffect_eq_div D S a τ hσ' d
  rw [hL, hR]
  by_cases hd : d = c
  · rw [hd]
    have hτc : Function.update τ c (τ c / α) c = τ c / α :=
      Function.update_self c _ _
    have hSDc := rescale_SD_same S a c α hα
    rw [hτc, hSDc]
    congr 1
    field_simp
  · have hτd : Function.update τ c (τ c / α) d = τ d :=
      Function.update_of_ne hd _ _
    have hSDd := rescale_SD_other S a c α d hd
    rw [hτd, hSDd]

/-- Annotation shifts with a compensating all-ones base coefficient preserve variances. -/
private theorem shift_dotProduct {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : StratifiedLDScore.Model μ N M) (a : Fin M → ι → ℝ) (τ : ι → ℝ)
    (hσ : ∀ j, D.sigma2 j = ∑ c, τ c * a j c)
    (c base : ι) (hcb : c ≠ base) (haj : ∀ j, a j base = 1) (β : ℝ) (j : Fin M) :
    dotProduct (Function.update τ base (τ base - β * τ c))
      (Function.update (a j) c (a j c + β)) = D.sigma2 j := by
  have e1 : dotProduct (Function.update τ base (τ base - β * τ c))
      (Function.update (a j) c (a j c + β)) =
      dotProduct (Function.update τ base (τ base - β * τ c)) (a j) +
        Function.update τ base (τ base - β * τ c) c * β := by
    have h := dotProduct_update_sub (Function.update τ base (τ base - β * τ c))
      (a j) c (a j c + β)
    have hβ : (a j c + β) - a j c = β := by ring
    rw [hβ] at h
    linarith
  have e2 : dotProduct (Function.update τ base (τ base - β * τ c)) (a j) =
      dotProduct τ (a j) + ((τ base - β * τ c) - τ base) * a j base := by
    have h := update_dotProduct_sub τ (a j) base (τ base - β * τ c)
    linarith
  have e3 : dotProduct τ (a j) = D.sigma2 j := dotProduct_eq_sigma2 D a τ hσ j
  have e4 : Function.update τ base (τ base - β * τ c) c = τ c :=
    Function.update_of_ne hcb _ _
  rw [e1, e2, e3, e4, haj j]
  ring

/-- Shifting annotation `c` leaves its SD unchanged (for a nonempty SNP set). -/
private theorem shift_SD_same {M : ℕ} {ι : Type*} [DecidableEq ι]
    (S : Finset (Fin M)) (a : Fin M → ι → ℝ) (c : ι) (β : ℝ)
    (hcard : (S.card : ℝ) ≠ 0) :
    annotationSD S (fun j => Function.update (a j) c (a j c + β)) c =
      annotationSD S a c := by
  have h1 : ∀ j, (fun j => Function.update (a j) c (a j c + β)) j c = a j c + β :=
    fun j => Function.update_self c _ _
  have hmean : S.expect (fun j => (fun j => Function.update (a j) c (a j c + β)) j c) =
      S.expect (fun j => a j c) + β := by
    have e : (fun j => (fun j => Function.update (a j) c (a j c + β)) j c) =
        (fun j => a j c + β) := funext h1
    rw [e]
    simp only [Finset.expect_eq_sum_div_card, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul]
    rw [add_div]
    congr 1
    rw [div_eq_iff hcard]
    ring
  have hdev : ∀ j, ((fun j => Function.update (a j) c (a j c + β)) j c -
      S.expect (fun j => (fun j => Function.update (a j) c (a j c + β)) j c)) ^ 2 =
      (a j c - S.expect (fun j => a j c)) ^ 2 := by
    intro j
    rw [h1 j, hmean]
    ring
  have e : (fun j => ((fun j => Function.update (a j) c (a j c + β)) j c -
      S.expect (fun j => (fun j => Function.update (a j) c (a j c + β)) j c)) ^ 2) =
      (fun j => (a j c - S.expect (fun j => a j c)) ^ 2) := funext hdev
  simp only [annotationSD]
  rw [e]

/-- Shifting annotation `c` leaves every other annotation's SD unchanged. -/
private theorem shift_SD_other {M : ℕ} {ι : Type*} [DecidableEq ι]
    (S : Finset (Fin M)) (a : Fin M → ι → ℝ) (c : ι) (β : ℝ) (d : ι) (hd : d ≠ c) :
    annotationSD S (fun j => Function.update (a j) c (a j c + β)) d =
      annotationSD S a d := by
  have h1 : ∀ j, (fun j => Function.update (a j) c (a j c + β)) j d = a j d :=
    fun j => Function.update_of_ne hd _ _
  simp only [annotationSD, h1]

/-- A constant all-ones annotation has zero SD (for a nonempty SNP set). -/
private theorem SD_of_const_one {M : ℕ} {ι : Type*}
    (S : Finset (Fin M)) (f : Fin M → ι → ℝ) (d : ι)
    (hf : ∀ j, f j d = 1) (hcard : (S.card : ℝ) ≠ 0) :
    annotationSD S f d = 0 := by
  have hmean : S.expect (fun k => f k d) = 1 := by
    have e : (fun k => f k d) = (fun _ => 1) := funext hf
    rw [e, Finset.expect_eq_sum_div_card, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact div_self hcard
  have e2 : (fun j => (f j d - S.expect (fun k => f k d)) ^ 2) = (fun _ => 0) := by
    funext j
    simp only [hf j, hmean]
    norm_num
  simp only [annotationSD]
  rw [e2, Finset.expect_const_zero, Real.sqrt_zero]

/-- Annotation shifts with a compensating all-ones base coefficient preserve effects. -/
private theorem shift_effect {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : StratifiedLDScore.Model μ N M) (S : Finset (Fin M))
    (a : Fin M → ι → ℝ) (τ : ι → ℝ)
    (hσ : ∀ j, D.sigma2 j = ∑ c, τ c * a j c)
    (c base : ι) (hcb : c ≠ base) (haj : ∀ j, a j base = 1) (β : ℝ) (d : ι) :
    standardizedEffect S (fun j => Function.update (a j) c (a j c + β))
      (Function.update τ base (τ base - β * τ c)) d =
      standardizedEffect S a τ d := by
  by_cases hcard : (S.card : ℝ) = 0
  · have hz : ∀ f : Fin M → ℝ, S.expect (fun j => f j) = 0 := by
      intro f
      rw [Finset.expect_eq_sum_div_card, hcard, div_zero]
    simp only [standardizedEffect, hz, div_zero]
  · have hσ' : ∀ j, dotProduct τ (a j) = D.sigma2 j :=
      fun j => dotProduct_eq_sigma2 D a τ hσ j
    have hσS : ∀ j, dotProduct (Function.update τ base (τ base - β * τ c))
        ((fun j => Function.update (a j) c (a j c + β)) j) = D.sigma2 j := fun j =>
      shift_dotProduct D a τ hσ c base hcb haj β j
    have hL : standardizedEffect S (fun j => Function.update (a j) c (a j c + β))
        (Function.update τ base (τ base - β * τ c)) d =
        ((Function.update τ base (τ base - β * τ c)) d *
          annotationSD S (fun j => Function.update (a j) c (a j c + β)) d) /
          ((∑ j ∈ S, D.sigma2 j) / (S.card : ℝ)) :=
      standardizedEffect_eq_div D S _ _ hσS d
    have hR : standardizedEffect S a τ d =
        (τ d * annotationSD S a d) / ((∑ j ∈ S, D.sigma2 j) / (S.card : ℝ)) :=
      standardizedEffect_eq_div D S a τ hσ' d
    rw [hL, hR]
    by_cases hd : d = c
    · rw [hd]
      have hτc : Function.update τ base (τ base - β * τ c) c = τ c :=
        Function.update_of_ne hcb _ _
      have hSDc := shift_SD_same S a c β hcard
      rw [hτc, hSDc]
    · by_cases hdb : d = base
      · rw [hdb]
        have hSD0 : annotationSD S a base = 0 := SD_of_const_one S a base haj hcard
        have hSD0' : annotationSD S (fun j => Function.update (a j) c (a j c + β))
            base = 0 :=
          SD_of_const_one S _ base
            (fun j => (Function.update_of_ne (Ne.symm hcb) _ _).trans (haj j)) hcard
        rw [hSD0, hSD0', mul_zero, mul_zero]
      · have hτd : Function.update τ base (τ base - β * τ c) d = τ d :=
          Function.update_of_ne hdb _ _
        have hSDd := shift_SD_other S a c β d hd
        rw [hτd, hSDd]

/-- Nonzero trait rescaling scales per-SNP variances by `t ^ 2`. -/
private theorem trait_dotProduct {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ι : Type*} [Fintype ι]
    (D : StratifiedLDScore.Model μ N M) (a : Fin M → ι → ℝ) (τ : ι → ℝ)
    (hσ : ∀ j, D.sigma2 j = ∑ c, τ c * a j c) (t : ℝ) (_ht : t ≠ 0) (j : Fin M) :
    dotProduct (fun c => t ^ 2 * τ c) (a j) = t ^ 2 * D.sigma2 j := by
  simp only [dotProduct]
  change ∑ c, (t ^ 2 * τ c) * a j c = t ^ 2 * D.sigma2 j
  have hterm : ∀ c ∈ Finset.univ, (t ^ 2 * τ c) * a j c = t ^ 2 * (τ c * a j c) := by
    intro c _
    ring
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.mul_sum, ← hσ j]

/-- Nonzero trait rescaling preserves standardized effects. -/
private theorem trait_effect {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : StratifiedLDScore.Model μ N M) (S : Finset (Fin M))
    (a : Fin M → ι → ℝ) (τ : ι → ℝ)
    (hσ : ∀ j, D.sigma2 j = ∑ c, τ c * a j c) (t : ℝ) (ht : t ≠ 0) (c : ι) :
    standardizedEffect S a (fun c => t ^ 2 * τ c) c =
      standardizedEffect S a τ c := by
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  have hnum : (fun c => t ^ 2 * τ c) c * annotationSD S a c =
      t ^ 2 * (τ c * annotationSD S a c) := by ring
  have hden : S.expect (fun j => dotProduct (fun c => t ^ 2 * τ c) (a j)) =
      t ^ 2 * ((∑ j ∈ S, D.sigma2 j) / (S.card : ℝ)) := by
    have e : (fun j => dotProduct (fun c => t ^ 2 * τ c) (a j)) =
        (fun j => t ^ 2 * D.sigma2 j) :=
      funext (fun j => trait_dotProduct D a τ hσ t ht j)
    rw [e]
    rw [(Finset.mul_expect S _ _).symm, Finset.expect_eq_sum_div_card]
  have hσ' : ∀ j, dotProduct τ (a j) = D.sigma2 j :=
    fun j => dotProduct_eq_sigma2 D a τ hσ j
  have hR : standardizedEffect S a τ c =
      (τ c * annotationSD S a c) / ((∑ j ∈ S, D.sigma2 j) / (S.card : ℝ)) :=
    standardizedEffect_eq_div D S a τ hσ' c
  have hnumL : dotProduct (fun c => t ^ 2 * τ c)
      (Function.update (fun _ => 0) c (annotationSD S a c)) -
      dotProduct (fun c => t ^ 2 * τ c) (fun _ => 0) =
      (fun c => t ^ 2 * τ c) c * annotationSD S a c :=
    standardizedEffect_num _ c _
  have hL : standardizedEffect S a (fun c => t ^ 2 * τ c) c =
      (t ^ 2 * (τ c * annotationSD S a c)) /
        (t ^ 2 * ((∑ j ∈ S, D.sigma2 j) / (S.card : ℝ))) := by
    simp only [standardizedEffect]
    rw [hnumL, hnum, hden]
  rw [hL, hR]
  exact mul_div_mul_left _ _ ht2

/-- **Properties of the standardized annotation effect size**: if the per-SNP effect variances are
linear in the annotations, `σ²_j = ∑_c τ_c a_{jc}` for every SNP `j`, then
`τ*_c = M_h² sd_c τ_c / h_g²`, where the SNP count, total heritability and population standard
deviation all use the same SNP set `S`. This is the one-standard-deviation change in the linear
per-SNP heritability, holding other annotations fixed, divided by mean per-SNP heritability. It is
invariant under positive annotation rescaling with inverse coefficient rescaling, annotation shifts
with a compensating all-ones base coefficient, and nonzero trait rescaling. For every SNP set `C`,
`∑_{j ∈ C} σ²_j = ∑_{j ∈ C} ∑_c a_{jc} τ_c`.

Under a probability measure with mean-zero effects, `Var(β_j) = ∑_c a_{jc} τ_c` for every SNP `j`.
Nonzero total heritability makes the normalization meaningful and implies `S` is nonempty. A
constant annotation is allowed. The shift clause uses a base annotation distinct from the annotation
being shifted. For a standardized genotype matrix with `N ≠ 0` and residual variance
`σ²_e = N b + 1`, `𝔼[χ²_j] = N ∑_c τ_c ℓ(j, c) + N b + 1` for every SNP `j`.

Source: S. Gazal, H. K. Finucane, N. A. Furlotte et al., "Linkage disequilibrium-dependent
architecture of human complex traits shows action of negative selection", Nature Genetics
49 (2017), 1421–1427, https://doi.org/10.1038/ng.3954, equations (1) and (6)–(8) and the
Online Methods quintile-heritability formula (preprint numbering). -/
public theorem standardizedEffect_spec {N M : ℕ} {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (D : StratifiedLDScore.Model μ N M)
    (a : Fin M → ι → ℝ) (τ : ι → ℝ) (S : Finset (Fin M))
    (hσ : ∀ j, D.sigma2 j = ∑ c, τ c * a j c)
    (hcentered : ∀ j, ∫ ω, D.beta j ω ∂μ = 0)
    (hh : ∑ j ∈ S, D.sigma2 j ≠ 0) :
    (∀ j, ProbabilityTheory.variance (D.beta j) μ = ∑ c, a j c * τ c) ∧
    (∀ (X : Matrix (Fin N) (Fin M) ℝ), N ≠ 0 → LDScore.IsStandardized X →
      ∀ b : ℝ, D.sigmaE2 = N * b + 1 → ∀ j,
        ∫ ω, D.chiSq X j ω ∂μ =
          N * ∑ c, τ c * StratifiedLDScore.annotLDScore X a j c + N * b + 1) ∧
    (∑ j ∈ S, D.sigma2 j) = ∑ j ∈ S, ∑ c, a j c * τ c ∧
    (∀ c, standardizedEffect S a τ c =
      ((S.card : ℝ) * annotationSD S a c / (∑ j ∈ S, D.sigma2 j)) * τ c) ∧
    (∀ c (x : ι → ℝ),
      (dotProduct τ (Function.update x c (x c + annotationSD S a c)) -
        dotProduct τ x) / ((∑ j ∈ S, D.sigma2 j) / (S.card : ℝ)) =
          standardizedEffect S a τ c) ∧
    (∀ c (α : ℝ), 0 < α →
      let a' := fun j => Function.update (a j) c (α * a j c)
      let τ' := Function.update τ c (τ c / α)
      (∀ j, dotProduct τ' (a' j) = D.sigma2 j) ∧
        ∀ d, standardizedEffect S a' τ' d = standardizedEffect S a τ d) ∧
    (∀ c base, c ≠ base → (∀ j, a j base = 1) → ∀ β : ℝ,
      let a' := fun j => Function.update (a j) c (a j c + β)
      let τ' := Function.update τ base (τ base - β * τ c)
      (∀ j, dotProduct τ' (a' j) = D.sigma2 j) ∧
        ∀ d, standardizedEffect S a' τ' d = standardizedEffect S a τ d) ∧
    (∀ t : ℝ, t ≠ 0 →
      let τ' := fun c => t ^ 2 * τ c
      (∀ j, dotProduct τ' (a j) = t ^ 2 * D.sigma2 j) ∧
        ∀ c, standardizedEffect S a τ' c = standardizedEffect S a τ c) ∧
    (∀ C : Finset (Fin M),
      (∑ j ∈ C, D.sigma2 j) = ∑ j ∈ C, ∑ c, a j c * τ c) := by
  have _ := hh
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have hvar : ProbabilityTheory.variance (D.beta j) μ = D.sigma2 j := by
      have hX : AEMeasurable (D.beta j) μ :=
        (D.memLp_beta j).aestronglyMeasurable.aemeasurable
      have h2 : ∫ ω, D.beta j ω * D.beta j ω ∂μ = D.sigma2 j := by
        simpa using D.integral_beta_mul j j
      rw [ProbabilityTheory.variance_of_integral_eq_zero hX (hcentered j)]
      simp only [pow_two]
      exact h2
    rw [hvar, hσ j]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  · intro X hN hX b hb j
    rw [D.integral_chiSq_of_annot X a τ hσ hN j hX, hb]
    ring
  · exact sum_sigma2_eq D a τ hσ S
  · intro c
    exact closed_form D S a τ hσ c
  · intro c x
    exact oneSD_change D S a τ hσ c x
  · intro c α hα
    exact ⟨fun j => rescale_dotProduct D a τ hσ c α hα j,
      fun d => rescale_effect D S a τ hσ c α hα d⟩
  · intro c base hcb haj β
    exact ⟨fun j => shift_dotProduct D a τ hσ c base hcb haj β j,
      fun d => shift_effect D S a τ hσ c base hcb haj β d⟩
  · intro t ht
    exact ⟨fun j => trait_dotProduct D a τ hσ t ht j,
      fun c => trait_effect D S a τ hσ t ht c⟩
  · intro C
    exact sum_sigma2_eq D a τ hσ C

end WantedExt.Biology.StatisticalGenetics.StratifiedLDScoreStandardizedEffectWanted
