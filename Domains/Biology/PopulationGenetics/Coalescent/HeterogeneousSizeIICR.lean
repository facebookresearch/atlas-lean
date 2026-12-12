/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.Coalescent.AncientSizeChange
public import Domains.Biology.PopulationGenetics.Coalescent.InverseInstantaneousCoalescenceRate
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Max
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Module
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!
# IICR of a stationary population with heterogeneous effective size along the genome

`WantedExt.Biology.HeterogeneousSizeIICRWanted.mixTail` and
`WantedExt.Biology.HeterogeneousSizeIICRWanted.mixDens` are finite exponential sums.
`WantedExt.Biology.HeterogeneousSizeIICRWanted.mixDensity` extends the density by zero
on negative times, and `WantedExt.Biology.HeterogeneousSizeIICRWanted.mixLaw` mixes measures.

## Main results

`WantedExt.Biology.HeterogeneousSizeIICRWanted.iicr_heterogeneous_size` identifies the mixture
law, its density and its IICR. For positive weights summing to one and positive sizes with
at least two sizes different, the ratio of the tail to the density numerator is strictly
increasing on nonnegative times, equals the weighted harmonic mean `(Σᵢ aᵢ/λᵢ)⁻¹` at time
zero, and tends to the largest size at infinity, whatever the weight of the classes attaining it.

Source: S. Boitard, A. Arredondo, L. Chikhi and O. Mazet, "Heterogeneity in effective size
across the genome: effects on the inverse instantaneous coalescence rate (IICR) and implications
for demographic inference under linked selection", Genetics 220(3) (2022), Equations 1 to 4,
https://doi.org/10.1093/genetics/iyac008.
-/

@[expose] public section

namespace WantedExt.Biology.HeterogeneousSizeIICRWanted

open MeasureTheory Set
open scoped ENNReal Topology
open Domains.Biology.PopulationGenetics.Coalescent.AncientSizeChange
open WantedExt.Biology.InverseInstantaneousCoalescenceRateWanted

/-- Mixture tail `R(t) = Σᵢ aᵢ exp(-μᵢ t)` with `μᵢ = 1/λᵢ` (taking `1/0 = 0`), for any real
weights `aᵢ`, sizes `λᵢ` and time `t`. -/
noncomputable def mixTail (K : ℕ) (a lam : Fin K → ℝ) (t : ℝ) : ℝ :=
  ∑ i, a i * Real.exp (-(lam i)⁻¹ * t)

/-- Mixture density numerator `D(t) = Σᵢ aᵢ μᵢ exp(-μᵢ t)` with `μᵢ = 1/λᵢ` (taking
`1/0 = 0`), for any real weights `aᵢ`, sizes `λᵢ` and time `t`. Boitard et al. (2022,
Equation 1) write this sum as the density of the pairwise coalescence time at a random locus,
for genome proportions `aᵢ` and relative effective sizes `λᵢ`.

Source: S. Boitard, A. Arredondo, L. Chikhi and O. Mazet, "Heterogeneity in effective size
across the genome: effects on the inverse instantaneous coalescence rate (IICR) and implications
for demographic inference under linked selection", Genetics 220(3) (2022), Equation 1,
https://doi.org/10.1093/genetics/iyac008. -/
noncomputable def mixDens (K : ℕ) (a lam : Fin K → ℝ) (t : ℝ) : ℝ :=
  ∑ i, a i * (lam i)⁻¹ * Real.exp (-(lam i)⁻¹ * t)

/-- Mixture density on nonnegative times, extended by zero to negative times:
$f(t) = \sum_i a_i \mu_i \exp(-\mu_i t)$ with $\mu_i = 1/\lambda_i$ (taking $1/0 = 0$) for
$t \ge 0$, a negative value of the sum being replaced by $0$, and $f(t) = 0$ for $t < 0$, as an
extended-nonnegative-valued function of any real weights $a_i$ and sizes $\lambda_i$. Boitard et al.
(2022, Equation 1) write $f$ as the density of the pairwise coalescence time at a random locus, for
genome proportions $a_i$ and relative effective sizes $\lambda_i$.

Source: S. Boitard, A. Arredondo, L. Chikhi and O. Mazet, "Heterogeneity in effective size
across the genome: effects on the inverse instantaneous coalescence rate (IICR) and implications
for demographic inference under linked selection", Genetics 220(3) (2022), Equation 1,
https://doi.org/10.1093/genetics/iyac008. -/
noncomputable def mixDensity (K : ℕ) (a lam : Fin K → ℝ) : ℝ → ℝ≥0∞ :=
  fun t => if 0 ≤ t then ENNReal.ofReal (mixDens K a lam t) else 0

/-- For a finite family of measures $P_i$ on $\mathbb{R}$ and real weights $a_i$, this is the
measure $\sum_i \mathrm{ENNReal.ofReal}(a_i) \cdot P_i$. Negative weights contribute zero; the
weights need not sum to one. -/
noncomputable def mixLaw (K : ℕ) (a : Fin K → ℝ) (P : Fin K → Measure ℝ) : Measure ℝ :=
  ∑ i, ENNReal.ofReal (a i) • P i

private lemma mixTail_pos (K : ℕ) (hne : Nonempty (Fin K))
    (a lam : Fin K → ℝ) (ha : ∀ i, 0 < a i) (t : ℝ) :
    0 < mixTail K a lam t := by
  exact Finset.sum_pos (fun i _ => mul_pos (ha i) (Real.exp_pos _))
    (Finset.univ_nonempty_iff.mpr hne)
private lemma mixDens_pos (K : ℕ) (hne : Nonempty (Fin K))
    (a lam : Fin K → ℝ) (ha : ∀ i, 0 < a i) (hlam : ∀ i, 0 < lam i) (t : ℝ) :
    0 < mixDens K a lam t := by
  exact Finset.sum_pos (fun i _ =>
    mul_pos (mul_pos (ha i) (inv_pos.mpr (hlam i))) (Real.exp_pos _))
    (Finset.univ_nonempty_iff.mpr hne)
private lemma ratio_zero (K : ℕ) (a lam : Fin K → ℝ) (hsum : ∑ i, a i = 1) :
    mixTail K a lam 0 / mixDens K a lam 0 = (∑ i, a i / lam i)⁻¹ := by
  simp [mixTail, mixDens, hsum, div_eq_mul_inv]
private lemma tail_deriv (K : ℕ) (a lam : Fin K → ℝ) (t : ℝ) :
    HasDerivAt (mixTail K a lam) (-mixDens K a lam t) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    (((hasDerivAt_id t).const_mul (-(lam i)⁻¹)).exp.const_mul (a i)))
  convert h using 1
  · rfl
  · simp only [mixDens, Finset.sum_neg_distrib, id_eq, mul_one, mul_neg, neg_mul, neg_inj]
    apply Finset.sum_congr rfl
    intro i _
    ring
private lemma dens_deriv (K : ℕ) (a lam : Fin K → ℝ) (t : ℝ) :
    HasDerivAt (mixDens K a lam)
      (-(∑ i, a i * (lam i)⁻¹ ^ 2 * Real.exp (-(lam i)⁻¹ * t))) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    (((hasDerivAt_id t).const_mul (-(lam i)⁻¹)).exp.const_mul (a i * (lam i)⁻¹)))
  convert h using 1
  · rfl
  · rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [id_eq, mul_one]
    ring
private lemma variance_pos (K : ℕ) (a lam : Fin K → ℝ)
    (ha : ∀ i, 0 < a i) (hdist : ∃ i j, lam i ≠ lam j) (c t : ℝ) :
    0 < ∑ i, a i * Real.exp (-(lam i)⁻¹ * t) * ((lam i)⁻¹ - c) ^ 2 := by
  obtain ⟨i, j, hij⟩ := hdist
  have hne : (lam i)⁻¹ ≠ (lam j)⁻¹ := fun h => hij (inv_injective h)
  have hex : ∃ k, (lam k)⁻¹ ≠ c := by
    by_cases hi : (lam i)⁻¹ = c
    · exact ⟨j, fun hj => hne (hi.trans hj.symm)⟩
    · exact ⟨i, hi⟩
  obtain ⟨k, hk⟩ := hex
  apply Finset.sum_pos'
  · intro i _
    exact mul_nonneg (mul_pos (ha i) (Real.exp_pos _)).le (sq_nonneg _)
  · exact ⟨k, Finset.mem_univ _,
      mul_pos (mul_pos (ha k) (Real.exp_pos _)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hk))⟩
private lemma ratio_strictMono (K : ℕ) (hne : Nonempty (Fin K))
    (a lam : Fin K → ℝ) (ha : ∀ i, 0 < a i) (hlam : ∀ i, 0 < lam i)
    (hdist : ∃ i j, lam i ≠ lam j) :
    StrictMono (fun t => mixTail K a lam t / mixDens K a lam t) := by
  apply strictMono_of_deriv_pos
  intro t
  have hR := mixTail_pos K hne a lam ha t
  have hD := mixDens_pos K hne a lam ha hlam t
  let R := mixTail K a lam t
  let D := mixDens K a lam t
  let Q := ∑ i, a i * (lam i)⁻¹ ^ 2 * Real.exp (-(lam i)⁻¹ * t)
  have hv := variance_pos K a lam ha hdist (D / R) t
  have heq : (∑ i, a i * Real.exp (-(lam i)⁻¹ * t) * ((lam i)⁻¹ - D / R) ^ 2) =
      Q - 2 * (D / R) * D + (D / R) ^ 2 * R := by
    dsimp [Q, D, R, mixTail, mixDens]
    simp only [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [heq] at hv
  have hidentity : R * (Q - 2 * (D / R) * D + (D / R) ^ 2 * R) = R * Q - D ^ 2 := by
    have hR0 : R ≠ 0 := ne_of_gt hR
    field_simp [hR0]
    ring
  have hnum : 0 < R * Q - D ^ 2 := by
    rw [← hidentity]
    exact mul_pos hR hv
  rw [((tail_deriv K a lam t).fun_div (dens_deriv K a lam t) (ne_of_gt hD)).deriv]
  apply div_pos _ (sq_pos_of_pos hD)
  change 0 < (-D) * D - R * (-Q)
  nlinarith
private lemma ratio_tendsto (K : ℕ) (a lam : Fin K → ℝ)
    (ha : ∀ i, 0 < a i) (hlam : ∀ i, 0 < lam i)
    (m : ℝ) (hm : ∀ i, lam i ≤ m) (hatt : ∃ i, lam i = m) :
    Filter.Tendsto (fun t => mixTail K a lam t / mixDens K a lam t)
      Filter.atTop (𝓝 m) := by
  classical
  obtain ⟨j, hj⟩ := hatt
  have hmpos : 0 < m := hj ▸ hlam j
  let e := fun i t => Real.exp (-((lam i)⁻¹ - m⁻¹) * t)
  let b := fun i => if lam i = m then a i else 0
  let B := ∑ i, b i
  have hB : 0 < B := by
    apply Finset.sum_pos'
    · intro i _
      dsimp [b]
      split_ifs
      · exact (ha i).le
      · exact le_rfl
    · exact ⟨j, Finset.mem_univ _, by simpa [b, hj] using ha j⟩
  have he (i : Fin K) : Filter.Tendsto (e i) Filter.atTop
      (𝓝 (if lam i = m then 1 else 0)) := by
    by_cases hi : lam i = m
    · simp [e, hi]
    · have hgap : 0 < (lam i)⁻¹ - m⁻¹ :=
        sub_pos.mpr ((inv_lt_inv₀ hmpos (hlam i)).mpr (lt_of_le_of_ne (hm i) hi))
      have ht := (Filter.tendsto_const_mul_atTop_of_pos hgap).mpr
        (Filter.tendsto_id : Filter.Tendsto (fun t : ℝ => t) Filter.atTop Filter.atTop)
      simpa only [e, ite_eq_right hi, Function.comp_def, id_eq, neg_mul] using
        Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  have hR : Filter.Tendsto (fun t => ∑ i, a i * e i t) Filter.atTop (𝓝 B) := by
    apply tendsto_finsetSum
    intro i _
    simpa [b] using (he i).const_mul (a i)
  have hD : Filter.Tendsto (fun t => ∑ i, a i * (lam i)⁻¹ * e i t)
      Filter.atTop (𝓝 (m⁻¹ * B)) := by
    change Filter.Tendsto _ _ (𝓝 (m⁻¹ * ∑ i, b i))
    rw [Finset.mul_sum]
    apply tendsto_finsetSum
    intro i _
    convert (he i).const_mul (a i * (lam i)⁻¹) using 1
    by_cases hi : lam i = m <;> simp [b, hi, mul_comm]
  have hlim := hR.div hD (ne_of_gt (mul_pos (inv_pos.mpr hmpos) hB))
  have hval : B / (m⁻¹ * B) = m := by
    field_simp [ne_of_gt hB, ne_of_gt hmpos]
  rw [hval] at hlim
  convert hlim using 1
  funext t
  have hex (i : Fin K) : Real.exp (-(lam i)⁻¹ * t) =
      e i t * Real.exp (-m⁻¹ * t) := by
    change Real.exp _ = Real.exp _ * Real.exp _
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [mixTail, mixDens, hex, ← mul_assoc, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ (ne_of_gt (Real.exp_pos _))
private lemma mixture_probability (K : ℕ) (a : Fin K → ℝ)
    (ha : ∀ i, 0 < a i) (hsum : ∑ i, a i = 1)
    (P : Fin K → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)] :
    IsProbabilityMeasure (mixLaw K a P) := by
  constructor
  simp only [mixLaw, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (ha i).le), hsum, ENNReal.ofReal_one]
private lemma component_eq_exp (P : Measure ℝ) [IsProbabilityMeasure P]
    (r : ℝ) (hr : 0 < r)
    (htail : ∀ t : ℝ, 0 ≤ t → P.real (Ioi t) = Real.exp (-r * t)) :
    P = ProbabilityTheory.expMeasure r := by
  let := ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  apply Measure.ext_of_Iic
  intro t
  apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
  have hzero : P.real (Iic 0) = 0 := by
    rw [← compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi, htail 0 (le_refl 0)]
    simp
  have hcdf := ProbabilityTheory.cdf_expMeasure_eq hr t
  rw [ProbabilityTheory.cdf_eq_real] at hcdf
  rw [hcdf]
  by_cases ht : 0 ≤ t
  · rw [ite_eq_left ht, ← compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi, htail t ht]
    congr 2
    ring
  · rw [ite_eq_right ht]
    apply le_antisymm _ (measureReal_nonneg)
    exact (measureReal_mono (Iic_subset_Iic.mpr (le_of_not_ge ht))).trans hzero.le
private lemma density_sum (K : ℕ) (a lam : Fin K → ℝ)
    (ha : ∀ i, 0 < a i) (hlam : ∀ i, 0 < lam i) (t : ℝ) :
    mixDensity K a lam t = ∑ i, ENNReal.ofReal (a i) *
      ProbabilityTheory.exponentialPDF (lam i)⁻¹ t := by
  by_cases ht : 0 ≤ t
  · simp only [mixDensity, ite_eq_left ht, mixDens,
      ProbabilityTheory.exponentialPDF_of_nonneg ht]
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ =>
      (mul_pos (mul_pos (ha i) (inv_pos.mpr (hlam i))) (Real.exp_pos _)).le)]
    apply Finset.sum_congr rfl
    intro i _
    rw [← ENNReal.ofReal_mul (ha i).le]
    congr 1
    simp only [neg_mul, mul_assoc]
  · simp [mixDensity, ht, ProbabilityTheory.exponentialPDF_of_neg (lt_of_not_ge ht)]
private lemma mixture_density (K : ℕ) (a lam : Fin K → ℝ)
    (ha : ∀ i, 0 < a i) (hlam : ∀ i, 0 < lam i)
    (P : Fin K → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)]
    (htail : ∀ i t, 0 ≤ t → (P i).real (Ioi t) = Real.exp (-(lam i)⁻¹ * t)) :
    volume.withDensity (mixDensity K a lam) = mixLaw K a P := by
  have heq : ∀ i, P i = ProbabilityTheory.expMeasure (lam i)⁻¹ :=
    fun i => component_eq_exp (P i) _ (inv_pos.mpr (hlam i)) (htail i)
  ext s hs
  rw [withDensity_apply _ hs]
  simp only [density_sum K a lam ha hlam]
  rw [lintegral_finsetSum Finset.univ
    (f := fun i x => ENNReal.ofReal (a i) * ProbabilityTheory.exponentialPDF (lam i)⁻¹ x)
    (fun i _ => measurable_const.mul
      ((ProbabilityTheory.measurable_exponentialPDFReal _).ennreal_ofReal))]
  simp only [mixLaw, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [lintegral_const_mul' (ENNReal.ofReal (a i))
    (ProbabilityTheory.exponentialPDF (lam i)⁻¹) ENNReal.ofReal_ne_top, heq i]
  rw [ProbabilityTheory.expMeasure, ProbabilityTheory.gammaMeasure, withDensity_apply _ hs]
  rfl
private lemma mixture_tail (K : ℕ) (a lam : Fin K → ℝ)
    (ha : ∀ i, 0 < a i) (P : Fin K → Measure ℝ)
    [∀ i, IsProbabilityMeasure (P i)]
    (htail : ∀ i t, 0 ≤ t → (P i).real (Ioi t) = Real.exp (-(lam i)⁻¹ * t))
    (t : ℝ) (ht : 0 ≤ t) :
    mixLaw K a P (Ioi t) = ENNReal.ofReal (mixTail K a lam t) := by
  have heq (i : Fin K) : P i (Ioi t) = ENNReal.ofReal (Real.exp (-(lam i)⁻¹ * t)) := by
    rw [← htail i t ht, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp only [mixLaw, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    smul_eq_mul, heq, mixTail]
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => (mul_pos (ha i) (Real.exp_pos _)).le)]
  apply Finset.sum_congr rfl
  intro i _
  exact (ENNReal.ofReal_mul (ha i).le).symm
private lemma ratio_shape (K : ℕ) (hne : Nonempty (Fin K))
    (a lam : Fin K → ℝ) (ha : ∀ i, 0 < a i) (hsum : ∑ i, a i = 1)
    (hlam : ∀ i, 0 < lam i) (hdist : ∃ i j, lam i ≠ lam j) :
    StrictMonoOn (fun t => mixTail K a lam t / mixDens K a lam t) (Ici (0 : ℝ)) ∧
      mixTail K a lam 0 / mixDens K a lam 0 = (∑ i, a i / lam i)⁻¹ ∧
      Filter.Tendsto (fun t => mixTail K a lam t / mixDens K a lam t) Filter.atTop
        (𝓝 ((Finset.univ.image lam).max'
          (Finset.image_nonempty.mpr (Finset.univ_nonempty_iff.mpr hne)))) := by
  classical
  refine ⟨(ratio_strictMono K hne a lam ha hlam hdist).strictMonoOn _,
    ratio_zero K a lam hsum, ratio_tendsto K a lam ha hlam _ ?_ ?_⟩
  · intro i
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem lam (Finset.mem_univ i))
  · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.max'_mem (Finset.univ.image lam)
      (Finset.image_nonempty.mpr (Finset.univ_nonempty_iff.mpr hne)))
    exact ⟨i, hi⟩

/-- The inverse instantaneous coalescence rate (IICR) of the pairwise coalescence time at a
random genomic position in a stationary panmictic population whose genome splits into
finitely many classes, class `i` carrying fraction `aᵢ` of the genome and evolving with
constant relative effective size `λᵢ` (time in coalescent units). Each class has the finite
pairwise coalescence-time law at its constant size, so its coalescence time is exponential
with rate `μᵢ = 1/λᵢ` and the position-averaged time is a mixture of exponentials. On
nonnegative times, with the Equation 1 density, the IICR is the ratio of the mixture tail to
the mixture density numerator. Whenever two of the sizes differ, the IICR is strictly
increasing backward in time, equals the weight-weighted harmonic mean of the sizes at time
zero, and converges to the largest size at infinity regardless of that class's weight.

The `Nonempty (Fin K)` hypothesis supplies the standard nonemptiness tacit in the source
(the classes carry total weight one).

Sources: S. Boitard, A. Arredondo, L. Chikhi and O. Mazet, "Heterogeneity in effective
size across the genome: effects on the inverse instantaneous coalescence rate (IICR) and
implications for demographic inference under linked selection", Genetics 220(3) (2022),
Equations 1 to 4 and the sentence after Equation 2, https://doi.org/10.1093/genetics/iyac008. -/
public theorem iicr_heterogeneous_size
    (K : ℕ) (hne : Nonempty (Fin K))
    (a lam : Fin K → ℝ)
    (ha : ∀ i, 0 < a i) (hsum : ∑ i, a i = 1)
    (hlam : ∀ i, 0 < lam i)
    (P : Fin K → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)]
    (hP : ∀ i, IsPairTimeLaw (fun _ => lam i) (P i)) :
    IsProbabilityMeasure (mixLaw K a P) ∧
    (∀ t : ℝ, 0 ≤ t → survival (mixLaw K a P) t = ENNReal.ofReal (mixTail K a lam t)) ∧
    (volume.withDensity (mixDensity K a lam) = mixLaw K a P) ∧
    (∀ t : ℝ, 0 ≤ t → iicr (mixLaw K a P) (mixDensity K a lam) t =
      some (ENNReal.ofReal (mixTail K a lam t) / ENNReal.ofReal (mixDens K a lam t))) ∧
    ((∃ i j, lam i ≠ lam j) →
      StrictMonoOn (fun t => mixTail K a lam t / mixDens K a lam t) (Ici (0 : ℝ)) ∧
      mixTail K a lam 0 / mixDens K a lam 0 = (∑ i, a i / lam i)⁻¹ ∧
      Filter.Tendsto (fun t => mixTail K a lam t / mixDens K a lam t) Filter.atTop
        (𝓝 ((Finset.univ.image lam).max'
          (Finset.image_nonempty.mpr (Finset.univ_nonempty_iff.mpr hne)))))
    := by
  have htail (i : Fin K) (t : ℝ) (ht : 0 ≤ t) :
      (P i).real (Ioi t) = Real.exp (-(lam i)⁻¹ * t) := by
    simpa [MathlibExt.Biology.PopulationGenetics.Coalescent.VariableSFS.cumRate,
      intervalIntegral.integral_const, smul_eq_mul, mul_comm, neg_mul]
      using (hP i).survival t ht
  have hsurv (t : ℝ) (ht : 0 ≤ t) :
      survival (mixLaw K a P) t = ENNReal.ofReal (mixTail K a lam t) :=
    mixture_tail K a lam ha P htail t ht
  refine ⟨mixture_probability K a ha hsum P, hsurv,
    mixture_density K a lam ha hlam P htail, ?_, fun hdist =>
      ratio_shape K hne a lam ha hsum hlam hdist⟩
  intro t ht
  have hpos : 0 < survival (mixLaw K a P) t := by
    rw [hsurv t ht]
    exact ENNReal.ofReal_pos.mpr (mixTail_pos K hne a lam ha t)
  rw [iicr, ite_eq_left ⟨ht, hpos⟩, hsurv t ht]
  simp [mixDensity, ht]

end WantedExt.Biology.HeterogeneousSizeIICRWanted
