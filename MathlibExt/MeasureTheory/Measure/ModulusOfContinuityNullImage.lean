/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.Real.OfDigits

/-!
# Null images and the inverse-modulus integral

This module copies the proof from this repository's formalization of Iqra Altaf and
Marianna Csörnyei's paper *On the modulus of continuity of functions whose image has
positive measure, and metric embeddings into R^d without shrinking* (arXiv:2504.06488v1),
`FormalizedPapers/Analysis/AltafCsornyei2025/ModulusImage/NullImage.lean`.
The result is Theorem 2, with standing assumptions from section 2.1.
The legacy Lean producer is unverified.
-/

namespace MeasureTheory

open Set MeasureTheory Filter Metric
open scoped ENNReal Topology Convolution NNReal

private noncomputable def gapTail (v : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑' k, (2 : ℝ) ^ k * v (n + k)

private lemma gapTail_summable {v : ℕ → ℝ} (hv : Summable (fun n => (2 : ℝ) ^ n * v n))
    (n : ℕ) : Summable (fun k => (2 : ℝ) ^ k * v (n + k)) := by
  have h := ((summable_nat_add_iff n).2 hv).mul_left ((2 : ℝ) ^ n)⁻¹
  convert h using 1
  ext k
  rw [Nat.add_comm k n, pow_add]
  simp only [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0)),
    one_mul]

private lemma gapTail_nonneg {v : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n) (n : ℕ) : 0 ≤ gapTail v n :=
  tsum_nonneg (fun k => mul_nonneg (by positivity) (hv _))

private lemma gapTail_step {v : ℕ → ℝ} (hv : Summable (fun n => (2 : ℝ) ^ n * v n))
    (n : ℕ) : gapTail v n = v n + 2 * gapTail v (n + 1) := by
  rw [gapTail, (gapTail_summable hv n).tsum_eq_zero_add]
  simp only [pow_zero, Nat.add_zero, one_mul]
  congr 1
  rw [gapTail, ← tsum_mul_left]
  congr 1
  ext k
  rw [show n + (k + 1) = n + 1 + k by omega, pow_succ]
  ring

private lemma gapTail_le_tail {v : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n)
    (hs : Summable (fun n => (2 : ℝ) ^ n * v n)) (n : ℕ) :
    gapTail v n ≤ ∑' k, (2 : ℝ) ^ (k + n) * v (k + n) := by
  refine (gapTail_summable hs n).tsum_le_tsum ?_ ((summable_nat_add_iff n).2 hs)
  intro k
  rw [Nat.add_comm n k]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right k n))
    (hv _)

private lemma gapTail_tendsto {v : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n)
    (hs : Summable (fun n => (2 : ℝ) ^ n * v n)) :
    Tendsto (gapTail v) atTop (𝓝 0) := by
  exact squeeze_zero (gapTail_nonneg hv) (gapTail_le_tail hv hs)
    (tendsto_sum_nat_add (fun n => (2 : ℝ) ^ n * v n))

private noncomputable def gapWeight (v : ℕ → ℝ) (n : ℕ) : ℝ :=
  gapTail v n - gapTail v (n + 1)

private lemma gapWeight_nonneg {v : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n)
    (hs : Summable (fun n => (2 : ℝ) ^ n * v n)) (n : ℕ) :
    0 ≤ gapWeight v n := by
  have h := gapTail_nonneg hv (n + 1)
  rw [gapWeight, gapTail_step hs n]
  linarith [hv n]

private lemma gapWeight_sum {v : ℕ → ℝ} (n : ℕ) :
    ∑ k ∈ Finset.range n, gapWeight v k = gapTail v 0 - gapTail v n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, gapWeight]
    ring

private lemma gapWeight_hasSum {v : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n)
    (hs : Summable (fun n => (2 : ℝ) ^ n * v n)) :
    HasSum (gapWeight v) (gapTail v 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (gapWeight_nonneg hv hs)]
  simp_rw [gapWeight_sum]
  simpa using tendsto_const_nhds.sub (gapTail_tendsto hv hs)

private lemma gapWeight_tail {v : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n)
    (hs : Summable (fun n => (2 : ℝ) ^ n * v n)) (n : ℕ) :
    ∑' k, gapWeight v (k + n) = gapTail v n := by
  have h := (gapWeight_hasSum hv hs).summable.sum_add_tsum_nat_add n
  rw [(gapWeight_hasSum hv hs).tsum_eq, gapWeight_sum] at h
  linarith

private noncomputable def gapCode (v : ℕ → ℝ) (a : ℕ → Fin 2) : ℝ :=
  ∑' n, (a n : ℝ) * gapWeight v n

private lemma gapCode_summable {v : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n)
    (hs : Summable (fun n => (2 : ℝ) ^ n * v n)) (a : ℕ → Fin 2) :
    Summable (fun n => (a n : ℝ) * gapWeight v n) := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity)
    (gapWeight_nonneg hv hs n)) (fun n => ?_) (gapWeight_hasSum hv hs).summable
  have ha : (a n : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ (a n).isLt
  exact mul_le_of_le_one_left (gapWeight_nonneg hv hs n) ha

private lemma gapCode_tail_bounds {v : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n)
    (hs : Summable (fun n => (2 : ℝ) ^ n * v n)) (a : ℕ → Fin 2) (n : ℕ) :
    0 ≤ (∑' k, (a (k + n) : ℝ) * gapWeight v (k + n)) ∧
      (∑' k, (a (k + n) : ℝ) * gapWeight v (k + n)) ≤ gapTail v n := by
  constructor
  · exact tsum_nonneg (fun k => mul_nonneg (by positivity) (gapWeight_nonneg hv hs _))
  · rw [← gapWeight_tail hv hs n]
    apply ((summable_nat_add_iff n).2 (gapCode_summable hv hs a)).tsum_le_tsum
    · intro k
      have ha : (a (k + n) : ℝ) ≤ 1 := by
        exact_mod_cast Nat.le_of_lt_succ (a (k + n)).isLt
      exact mul_le_of_le_one_left (gapWeight_nonneg hv hs _) ha
    · exact (summable_nat_add_iff n).2 (gapWeight_hasSum hv hs).summable

private lemma gapCode_separation {v : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n)
    (hs : Summable (fun n => (2 : ℝ) ^ n * v n))
    {a b : ℕ → Fin 2} {n : ℕ} (heq : ∀ k < n, a k = b k) (hne : a n ≠ b n) :
    v n ≤ |gapCode v a - gapCode v b| := by
  have hsum : ∑ k ∈ Finset.range n, (a k : ℝ) * gapWeight v k =
      ∑ k ∈ Finset.range n, (b k : ℝ) * gapWeight v k :=
    Finset.sum_congr rfl (fun k hk => by rw [heq k (Finset.mem_range.mp hk)])
  have hA := (gapCode_summable hv hs a).sum_add_tsum_nat_add (n + 1)
  have hB := (gapCode_summable hv hs b).sum_add_tsum_nat_add (n + 1)
  rw [Finset.sum_range_succ] at hA hB
  change _ = gapCode v a at hA
  change _ = gapCode v b at hB
  rw [hsum] at hA
  have ha := gapCode_tail_bounds hv hs a (n + 1)
  have hb := gapCode_tail_bounds hv hs b (n + 1)
  have hg := gapTail_step hs n
  have hga : (a n).val < 2 := (a n).isLt
  have hgb : (b n).val < 2 := (b n).isLt
  have hab : (a n).val ≠ (b n).val := fun h => hne (Fin.ext h)
  have hh : ((a n).val = 0 ∧ (b n).val = 1) ∨ ((a n).val = 1 ∧ (b n).val = 0) := by
    omega
  rcases hh with ⟨ha0, hb1⟩ | ⟨ha1, hb0⟩
  · have hca : (a n : ℝ) = 0 := by exact_mod_cast ha0
    have hcb : (b n : ℝ) = 1 := by exact_mod_cast hb1
    rw [hca, zero_mul, add_zero] at hA
    rw [hcb, one_mul] at hB
    have h : v n ≤ gapCode v b - gapCode v a := by
      rw [gapWeight] at hB
      linarith
    exact h.trans (by simpa only [neg_sub] using (neg_le_abs (gapCode v a - gapCode v b)))
  · have hca : (a n : ℝ) = 1 := by exact_mod_cast ha1
    have hcb : (b n : ℝ) = 0 := by exact_mod_cast hb0
    rw [hca, one_mul] at hA
    rw [hcb, zero_mul, add_zero] at hB
    have h : v n ≤ gapCode v a - gapCode v b := by
      rw [gapWeight] at hA
      linarith
    exact h.trans (le_abs_self _)

private noncomputable def gapEmbedding (d : ℕ) (v : ℕ → ℝ) (a : ℕ → Fin 2) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => gapCode (fun k => v (k * d + i)) (fun k => a (k * d + i)))

private lemma gapEmbedding_separation {d : ℕ} (hd : 0 < d) {v : ℕ → ℝ}
    (hv : ∀ n, 0 ≤ v n)
    (hs : ∀ i : Fin d, Summable (fun k => (2 : ℝ) ^ k * v (k * d + i)))
    {a b : ℕ → Fin 2} {n : ℕ} (heq : ∀ k < n, a k = b k) (hne : a n ≠ b n) :
    v n ≤ dist (gapEmbedding d v a) (gapEmbedding d v b) := by
  let i : Fin d := ⟨n % d, Nat.mod_lt n hd⟩
  have hn : n / d * d + i = n := by
    dsimp [i]
    simpa only [Nat.mul_comm] using Nat.div_add_mod n d
  have hbefore : ∀ k < n / d, a (k * d + i) = b (k * d + i) := by
    intro k hk
    apply heq
    calc
      k * d + i < (k + 1) * d := by
        rw [Nat.add_mul, Nat.one_mul]
        have := i.isLt
        omega
      _ ≤ n / d * d := Nat.mul_le_mul_right d (Nat.succ_le_iff.mpr hk)
      _ ≤ n := Nat.div_mul_le_self n d
  have hsep := gapCode_separation (fun k => hv (k * d + i)) (hs i) hbefore
    (show a (n / d * d + i) ≠ b (n / d * d + i) by rwa [hn])
  rw [hn] at hsep
  refine hsep.trans ?_
  simpa only [gapEmbedding, Real.dist_eq] using
    PiLp.dist_apply_le (gapEmbedding d v a) (gapEmbedding d v b) i

private lemma gapEmbedding_injective {d : ℕ} (hd : 0 < d) {v : ℕ → ℝ}
    (hv : ∀ n, 0 < v n)
    (hs : ∀ i : Fin d, Summable (fun k => (2 : ℝ) ^ k * v (k * d + i))) :
    Function.Injective (gapEmbedding d v) := by
  classical
  intro a b hab
  by_contra hne
  have hex : ∃ n, a n ≠ b n := Function.ne_iff.mp hne
  let n := Nat.find hex
  have h0 := gapEmbedding_separation hd (fun k => (hv k).le) hs
    (fun k hk => not_not.mp (Nat.find_min hex hk)) (Nat.find_spec hex)
  rw [hab, dist_self] at h0
  exact (not_le_of_gt (hv n)) h0

private lemma exists_positive_image_of_gaps {d : ℕ} (hd : 0 < d) {v : ℕ → ℝ}
    (hv : ∀ n, 0 < v n)
    (hs : ∀ i : Fin d, Summable (fun k => (2 : ℝ) ^ k * v (k * d + i)))
    {ω : ℝ → ℝ} (hm : MonotoneOn ω (Ici 0)) (hzero : ω 0 = 0)
    (hω : ∀ n, ((2 : ℝ) ^ n)⁻¹ ≤ ω (v n)) :
    ∃ (A : Set (EuclideanSpace ℝ (Fin d))) (f : A → ℝ),
      (∀ x y : A, |f x - f y| ≤ ω (dist x.val y.val)) ∧ volume (range f) ≠ 0 := by
  classical
  let A := range (gapEmbedding d v)
  let lift : A → (ℕ → Fin 2) := fun x => Classical.choose x.property
  have hlift : ∀ x : A, gapEmbedding d v (lift x) = x.val :=
    fun x => Classical.choose_spec x.property
  let f : A → ℝ := fun x => Real.ofDigits (lift x)
  refine ⟨A, f, ?_, ?_⟩
  · intro x y
    by_cases heq : lift x = lift y
    · simp only [f, heq, sub_self, abs_zero]
      exact hzero ▸ hm (show 0 ∈ Ici (0 : ℝ) by simp)
        (dist_nonneg : 0 ≤ dist x.val y.val) dist_nonneg
    · have hex : ∃ n, lift x n ≠ lift y n := Function.ne_iff.mp heq
      let n := Nat.find hex
      have hearly : ∀ k < n, lift x k = lift y k :=
        fun k hk => not_not.mp (Nat.find_min hex hk)
      have hsep := gapEmbedding_separation hd (fun k => (hv k).le) hs hearly
        (Nat.find_spec hex)
      rw [hlift, hlift] at hsep
      exact (Real.abs_ofDigits_sub_ofDigits_le hearly).trans
        ((hω n).trans (hm (hv n).le dist_nonneg hsep))
  · have hsubset : Icc (0 : ℝ) 1 ⊆ range f := by
      intro z hz
      obtain ⟨a, _, ha⟩ := Real.ofDigits_SurjOn (by norm_num : 1 < (2 : ℕ)) hz
      let x : A := ⟨gapEmbedding d v a, ⟨a, rfl⟩⟩
      refine ⟨x, ?_⟩
      have hla : lift x = a := gapEmbedding_injective hd hv hs (hlift x)
      simpa only [f, hla] using ha
    intro hnull
    have := measure_mono_null hsubset hnull
    simp only [Real.volume_Icc, sub_zero, ENNReal.ofReal_one, one_ne_zero] at this

private lemma bump_lipschitz_derivative {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {C : ℝ≥0} (hf : LipschitzWith C f)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x =
      ∫ t, φ.normed volume t • fderiv ℝ f (x - t) := by
  let F := fun (y t : EuclideanSpace ℝ (Fin d)) => φ.normed volume t * f (y - t)
  let D := fun t => φ.normed volume t • fderiv ℝ f (x - t)
  have hφ : Integrable (φ.normed volume) volume :=
    φ.continuous_normed.integrable_of_hasCompactSupport φ.hasCompactSupport_normed
  have hF : ∀ y, Integrable (F y) volume := by
    intro y
    exact (φ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right
      (ContinuousLinearMap.lsmul ℝ ℝ) φ.continuous_normed.locallyIntegrable hf.continuous y).integrable
  have hD : AEStronglyMeasurable D volume := by
    apply Measurable.aestronglyMeasurable
    exact φ.continuous_normed.measurable.smul
      ((measurable_fderiv ℝ f).comp (measurable_const.sub measurable_id))
  have hdiff : ∀ᵐ t, HasFDerivAt (fun y => F y t) (D t) x := by
    have hh := hf.ae_differentiableAt (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    have hh' : ∀ᵐ t, DifferentiableAt ℝ f (x - t) := by
      exact (volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae hh
    filter_upwards [hh'] with t ht
    simpa only [F, D, Function.comp_def, Pi.smul_def, id_eq, smul_eq_mul,
      ContinuousLinearMap.comp_id] using
      ((ht.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const t)).const_smul (φ.normed volume t))
  have hbound : ∀ᵐ t, LipschitzOnWith (Real.nnabs (φ.normed volume t * C))
      (fun y => F y t) univ := by
    apply Filter.Eventually.of_forall
    intro t
    apply LipschitzWith.lipschitzOnWith
    rw [lipschitzWith_iff_dist_le_mul]
    intro y z
    dsimp [F]
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_mul,
      abs_of_nonneg C.coe_nonneg, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    simpa only [Real.dist_eq, dist_sub_right] using hf.dist_le_mul (y - t) (z - t)
  have hh := hasFDerivAt_integral_of_dominated_loc_of_lip
    (μ := volume) (𝕜 := ℝ) (F := F) (F' := D) (s := univ) (bound := fun t => φ.normed volume t * C)
    (by simp) (Filter.Eventually.of_forall fun y => (hF y).aestronglyMeasurable)
    (hF x) hD hbound (hφ.mul_const C) hdiff
  exact hh.2.fderiv

private lemma bump_lipschitz_energy {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {C : ℝ≥0} (hf : LipschitzWith C f)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) :
    (∫⁻ x, ‖fderiv ℝ (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x‖ₑ) ≤
      ∫⁻ x, ‖fderiv ℝ f x‖ₑ := by
  calc
    _ ≤ ∫⁻ x, ∫⁻ t, ‖φ.normed volume t • fderiv ℝ f (x - t)‖ₑ := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [bump_lipschitz_derivative hf φ x]
      exact eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ t, ∫⁻ x, ‖φ.normed volume t‖ₑ * ‖fderiv ℝ f (x - t)‖ₑ := by
      simp_rw [eNorm_smul]
      apply lintegral_lintegral_swap
      apply Measurable.aemeasurable
      exact (φ.continuous_normed.measurable.comp measurable_snd).eNorm.mul
        (((measurable_fderiv ℝ f).comp (measurable_fst.sub measurable_snd)).eNorm)
    _ = ∫⁻ t, ‖φ.normed volume t‖ₑ * ∫⁻ x, ‖fderiv ℝ f x‖ₑ := by
      apply lintegral_congr
      intro t
      rw [lintegral_const_mul _ (by fun_prop)]
      congr 1
      exact lintegral_sub_right_eq_self (fun x => ‖fderiv ℝ f x‖ₑ) t
    _ = (∫⁻ t, ‖φ.normed volume t‖ₑ) * ∫⁻ x, ‖fderiv ℝ f x‖ₑ := by
      rw [lintegral_mul_const _ φ.continuous_normed.measurable.eNorm]
    _ = ∫⁻ x, ‖fderiv ℝ f x‖ₑ := by
      have hφ : Integrable (φ.normed volume) volume :=
        φ.continuous_normed.integrable_of_hasCompactSupport φ.hasCompactSupport_normed
      have h : (∫⁻ t, ‖φ.normed volume t‖ₑ) = 1 := by
        simp_rw [Real.eNorm_of_nonneg (φ.nonneg_normed _)]
        rw [← ofReal_integral_eq_lintegral_ofReal hφ (Filter.Eventually.of_forall φ.nonneg_normed),
          φ.integral_normed, ENNReal.ofReal_one]
      rw [h, one_mul]

private lemma lipschitz_sobolev_pow {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {C : ℝ≥0} (hf : LipschitzWith C f) (hfc : HasCompactSupport f)
    {p : ℝ} (hp : Real.HolderConjugate (d : ℝ) p) :
    (∫⁻ x, ‖f x‖ₑ ^ p) ≤
      lintegralPowLePowLIntegralFDerivConst (volume : Measure (EuclideanSpace ℝ (Fin d))) p *
        (∫⁻ x, ‖fderiv ℝ f x‖ₑ) ^ p := by
  let ε : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hε : ∀ n, 0 < ε n := fun n => inv_pos.mpr (by positivity)
  let φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := fun n =>
    ⟨ε n / 2, ε n, half_pos (hε n), half_lt_self (hε n)⟩
  let g := fun n => (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
  have hg : ∀ n, ContDiff ℝ 1 (g n) := fun n =>
    (φ n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (φ n).contDiff_normed hf.continuous.locallyIntegrable
  have hgc : ∀ n, HasCompactSupport (g n) := fun n =>
    (φ n).hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hfc
  have hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp
    exact tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1))
      tendsto_natCast_atTop_atTop
  have hlim : ∀ x, Tendsto (fun n => ‖g n x‖ₑ ^ p) atTop (𝓝 (‖f x‖ₑ ^ p)) := by
    intro x
    apply ENNReal.continuous_rpow_const.continuousAt.tendsto.comp
    exact (ContDiffBump.convolution_tendsto_right_of_continuous hφ hf.continuous x).eNorm
  calc
    _ = ∫⁻ x, liminf (fun n => ‖g n x‖ₑ ^ p) atTop := by
      apply lintegral_congr
      intro x
      exact (hlim x).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ x, ‖g n x‖ₑ ^ p) atTop :=
      lintegral_liminf_le (fun n => (hg n).continuous.measurable.eNorm.pow_const p)
    _ ≤ _ := by
      refine liminf_le_of_frequently_le ?_
      apply Filter.Eventually.frequently
      apply Filter.Eventually.of_forall
      intro n
      have hp' : Real.HolderConjugate (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) p := by
        simpa using hp
      exact (lintegral_pow_le_pow_lintegral_fderiv volume (hg n) (hgc n) hp').trans
        (mul_le_mul le_rfl (ENNReal.rpow_le_rpow (bump_lipschitz_energy hf (φ n)) hp.symm.nonneg)
          (by positivity) (by positivity))

private lemma lipschitz_energy_finite {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {C : ℝ≥0} (hf : LipschitzWith C f) (hfc : HasCompactSupport f) :
    (∫⁻ x, ‖fderiv ℝ f x‖ₑ) < ∞ := by
  have h := (hfc.fderiv ℝ).memLp_of_bound (p := 1) (μ := volume)
    (measurable_fderiv ℝ f).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => norm_fderiv_le_of_lipschitz ℝ hf)
  have hi := memLp_one_iff_integrable.mp h
  exact hi.hasFiniteIntegral

private noncomputable def relaxedEnergy (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ⨅ (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (_ : ∃ C : ℝ≥0, LipschitzWith C u)
    (_ : HasCompactSupport u)
    (_ : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (_ : ∀ x ∈ S, u x = 1), ∫⁻ x, ‖fderiv ℝ u x‖ₑ

private lemma relaxedEnergy_mono {d : ℕ} {S T : Set (EuclideanSpace ℝ (Fin d))} (h : S ⊆ T) :
    relaxedEnergy d S ≤ relaxedEnergy d T := by
  unfold relaxedEnergy
  refine le_iInf fun u => le_iInf fun hu => le_iInf fun hc => le_iInf fun hb => le_iInf fun he => ?_
  exact iInf_le_of_le u (iInf_le_of_le hu (iInf_le_of_le hc
    (iInf_le_of_le hb (iInf_le_of_le (fun x hx => he x (h hx)) le_rfl))))

private lemma relaxedEnergy_le {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ≥0} (hu : LipschitzWith C u)
    (hc : HasCompactSupport u) (hb : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (he : ∀ x ∈ S, u x = 1) :
    relaxedEnergy d S ≤ ∫⁻ x, ‖fderiv ℝ u x‖ₑ := by
  exact iInf_le_of_le u (iInf_le_of_le ⟨C, hu⟩ (iInf_le_of_le hc
    (iInf_le_of_le hb (iInf_le_of_le he le_rfl))))

private lemma ennreal_mul_rpow_iInf {ι : Sort*} {c : ℝ≥0∞} {p : ℝ}
    (hc0 : c ≠ 0) (hct : c ≠ ∞) (hp : 0 < p) (g : ι → ℝ≥0∞) :
    c * (⨅ i, g i) ^ p = ⨅ i, c * (g i) ^ p := by
  exact Monotone.map_iInf_of_continuousAt
    ((ENNReal.continuous_const_mul hct).comp ENNReal.continuous_rpow_const).continuousAt
    (fun a b hab => mul_le_mul le_rfl (ENNReal.rpow_le_rpow hab hp.le)
      (by positivity) (by positivity)) (by simp [hp, hc0])

private lemma relaxedEnergy_volume {d : ℕ} {p : ℝ} (hp : Real.HolderConjugate (d : ℝ) p)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    volume S ≤ (1 + lintegralPowLePowLIntegralFDerivConst
      (volume : Measure (EuclideanSpace ℝ (Fin d))) p : ℝ≥0∞) * (relaxedEnergy d S) ^ p := by
  let c : ℝ≥0∞ := 1 + lintegralPowLePowLIntegralFDerivConst
    (volume : Measure (EuclideanSpace ℝ (Fin d))) p
  have hc0 : c ≠ 0 := by simp [c]
  have hct : c ≠ ∞ := by simp [c]
  have hbound : ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ) {C : ℝ≥0},
      LipschitzWith C u → HasCompactSupport u →
      (∀ x ∈ S, u x = 1) → volume S ≤ c * (∫⁻ x, ‖fderiv ℝ u x‖ₑ) ^ p := by
    intro u C hu hc he
    have h : volume S ≤ ∫⁻ x, ‖u x‖ₑ ^ p := by
      apply meas_le_lintegral₀ (hu.continuous.measurable.eNorm.pow_const p).aemeasurable
      intro x hx
      simp [he x hx]
    exact h.trans ((lipschitz_sobolev_pow hu hc hp).trans
      (mul_le_mul (le_add_left le_rfl) le_rfl (by positivity) (by positivity)))
  change volume S ≤ c * (relaxedEnergy d S) ^ p
  rw [relaxedEnergy]
  simp_rw [ennreal_mul_rpow_iInf hc0 hct hp.symm.pos]
  refine le_iInf fun u => le_iInf fun hu => le_iInf fun hc => le_iInf fun hb => le_iInf fun he => ?_
  obtain ⟨C, hC⟩ := hu
  exact hbound u hC hc he

private lemma fderiv_max_le {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x)
    (hm : DifferentiableAt ℝ (fun y => max (f y) (g y)) x) :
    ‖fderiv ℝ (fun y => max (f y) (g y)) x‖ₑ ≤ ‖fderiv ℝ f x‖ₑ + ‖fderiv ℝ g x‖ₑ := by
  rcases lt_trichotomy (f x) (g x) with hlt | heq | hgt
  · have he : (fun y => max (f y) (g y)) =ᶠ[𝓝 x] g :=
      (hf.continuousAt.eventually_lt hg.continuousAt hlt).mono (fun y hy => max_eq_right hy.le)
    rw [he.fderiv_eq]
    exact le_add_left le_rfl
  · have hmin : IsLocalMin (fun y => max (f y) (g y) - f y) x := by
      apply Filter.Eventually.of_forall
      intro y
      simp [heq]
    have hz := hmin.hasFDerivAt_eq_zero (hm.hasFDerivAt.sub hf.hasFDerivAt)
    have he : fderiv ℝ (fun y => max (f y) (g y)) x = fderiv ℝ f x := sub_eq_zero.mp hz
    rw [he]
    exact le_add_right le_rfl
  · have he : (fun y => max (f y) (g y)) =ᶠ[𝓝 x] f :=
      (hg.continuousAt.eventually_lt hf.continuousAt hgt).mono (fun y hy => max_eq_left hy.le)
    rw [he.fderiv_eq]
    exact le_add_right le_rfl

private lemma lipschitz_energy_max {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {C D : ℝ≥0} (hf : LipschitzWith C f) (hg : LipschitzWith D g) :
    (∫⁻ x, ‖fderiv ℝ (fun y => max (f y) (g y)) x‖ₑ) ≤
      (∫⁻ x, ‖fderiv ℝ f x‖ₑ) + ∫⁻ x, ‖fderiv ℝ g x‖ₑ := by
  rw [← lintegral_add_left (measurable_fderiv ℝ f).eNorm]
  apply lintegral_mono_ae
  filter_upwards [hf.ae_differentiableAt (μ := volume), hg.ae_differentiableAt (μ := volume),
    (hf.max hg).ae_differentiableAt (μ := volume)] with x hfx hgx hmx
  exact fderiv_max_le hfx hgx hmx

private lemma relaxedEnergy_union {d : ℕ} (S T : Set (EuclideanSpace ℝ (Fin d))) :
    relaxedEnergy d (S ∪ T) ≤ relaxedEnergy d S + relaxedEnergy d T := by
  unfold relaxedEnergy
  simp_rw [ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf fun f => le_iInf fun hf => le_iInf fun hfc => le_iInf fun hfb => le_iInf fun hfe =>
    le_iInf fun g => le_iInf fun hg => le_iInf fun hgc => le_iInf fun hgb => le_iInf fun hge => ?_
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  have hmaxc : HasCompactSupport (fun x => max (f x) (g x)) := by
    apply HasCompactSupport.of_support_subset_isCompact (hfc.union hgc)
    intro x hx
    by_contra hn
    simp only [mem_union, not_or] at hn
    have hfx := image_eq_zero_of_notMem_tsupport hn.1
    have hgx := image_eq_zero_of_notMem_tsupport hn.2
    exact hx (by simp [hfx, hgx])
  have hmaxb : ∀ x, 0 ≤ max (f x) (g x) ∧ max (f x) (g x) ≤ 1 := fun x =>
    ⟨(hfb x).1.trans (le_max_left _ _), max_le (hfb x).2 (hgb x).2⟩
  have hmaxe : ∀ x ∈ S ∪ T, max (f x) (g x) = 1 := by
    intro x hx
    rcases hx with hx | hx
    · rw [hfe x hx, max_eq_left (hgb x).2]
    · rw [hge x hx, max_eq_right (hfb x).2]
  exact (relaxedEnergy_le (hC.max hD) hmaxc hmaxb hmaxe).trans (lipschitz_energy_max hC hD)

private lemma relaxedEnergy_empty (d : ℕ) : relaxedEnergy d ∅ = 0 := by
  apply le_antisymm _ (by positivity)
  have h := relaxedEnergy_le (u := fun _ : EuclideanSpace ℝ (Fin d) => (0 : ℝ))
    (S := (∅ : Set (EuclideanSpace ℝ (Fin d))))
    (LipschitzWith.const (0 : ℝ)) (HasCompactSupport.zero)
    (by intro x; simp) (by intro x hx; cases hx)
  simpa only [fderiv_const_apply, eNorm_eq_nnNorm, nnNorm_zero, ENNReal.coe_zero,
    lintegral_zero] using h

private lemma relaxedEnergy_finite_union {d : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → Set (EuclideanSpace ℝ (Fin d))) :
    relaxedEnergy d (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, relaxedEnergy d (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [relaxedEnergy_empty]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.set_biUnion_insert]
    exact (relaxedEnergy_union _ _).trans (add_le_add le_rfl ih)

private noncomputable def collarCutoff {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  max 0 (1 - infDist x S / r)

private lemma collarCutoff_bounds {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) {r : ℝ}
    (hr : 0 < r) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ collarCutoff S r x ∧ collarCutoff S r x ≤ 1 := by
  dsimp [collarCutoff]
  exact ⟨le_max_left _ _, max_le (by norm_num)
    (sub_le_self _ (div_nonneg infDist_nonneg hr.le))⟩

private lemma collarCutoff_one {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))} (r : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S) : collarCutoff S r x = 1 := by
  simp [collarCutoff, infDist_zero_of_mem hx]

private lemma collarCutoff_lipschitz {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) {r : ℝ}
    (hr : 0 < r) : LipschitzWith (Real.toNNReal r⁻¹) (collarCutoff S r) := by
  apply LipschitzWith.const_max
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hr.le), Real.dist_eq, sub_sub_sub_cancel_left,
    ← sub_div, abs_div, abs_of_pos hr, div_eq_mul_inv, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hr.le)
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul, dist_comm y x] using
    (lipschitz_infDist_pt (s := S)).dist_le_mul y x

private lemma collarCutoff_zero {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))} (hS : S.Nonempty)
    {r : ℝ} (hr : 0 < r) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ thickening r S) :
    collarCutoff S r x = 0 := by
  rw [mem_thickening_iff_infDist_lt hS, not_lt] at hx
  dsimp [collarCutoff]
  rw [max_eq_left]
  exact sub_nonpos.mpr ((le_div_iff₀ hr).2 (by simpa using hx))

private lemma collarCutoff_compact {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : S.Nonempty) (hb : Bornology.IsBounded S) {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (collarCutoff S r) := by
  apply HasCompactSupport.of_support_subset_isCompact (hb.cthickening (δ := r)).isCompact_closure
  intro x hx
  apply subset_closure
  apply thickening_subset_cthickening r S
  by_contra hn
  exact hx (collarCutoff_zero hS hr hn)

private lemma relaxedEnergy_finite {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hb : Bornology.IsBounded S) : relaxedEnergy d S < ∞ := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [relaxedEnergy_empty]
  exact (relaxedEnergy_le (collarCutoff_lipschitz S zero_lt_one)
    (collarCutoff_compact hS hb zero_lt_one) (collarCutoff_bounds S zero_lt_one)
    (fun x hx => collarCutoff_one 1 hx)).trans_lt
      (lipschitz_energy_finite (collarCutoff_lipschitz S zero_lt_one)
        (collarCutoff_compact hS hb zero_lt_one))

private lemma compactSupport_max {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    HasCompactSupport (fun x => max (f x) (g x)) := by
  apply HasCompactSupport.of_support_subset_isCompact (hf.union hg)
  intro x hx
  by_contra hn
  simp only [mem_union, not_or] at hn
  have hfx := image_eq_zero_of_notMem_tsupport hn.1
  have hgx := image_eq_zero_of_notMem_tsupport hn.2
  exact hx (by simp [hfx, hgx])

private lemma fderiv_zero_of_zero_nonneg {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ x, 0 ≤ f x) {x : EuclideanSpace ℝ (Fin d)} (hx : f x = 0) :
    fderiv ℝ f x = 0 := by
  apply IsLocalMin.fderiv_eq_zero
  exact Filter.Eventually.of_forall (fun y => by simpa only [hx] using hf y)

private lemma fderiv_zero_of_one_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ x, f x ≤ 1) {x : EuclideanSpace ℝ (Fin d)} (hx : f x = 1) :
    fderiv ℝ f x = 0 := by
  apply IsLocalMax.fderiv_eq_zero
  exact Filter.Eventually.of_forall (fun y => by simpa only [hx] using hf y)

private lemma relaxedEnergy_excision_aux {d : ℕ} {S T : Set (EuclideanSpace ℝ (Fin d))}
    (hS : S.Nonempty) (hb : Bornology.IsBounded S) {r : ℝ} (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ≥0} (hu : LipschitzWith C u)
    (huc : HasCompactSupport u) (hub : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hue : ∀ x ∈ T, u x = 1) :
    relaxedEnergy d S ≤ ENNReal.ofReal r⁻¹ * volume (thickening r S \ (S ∪ T)) +
      ∫⁻ x, ‖fderiv ℝ u x‖ₑ := by
  classical
  let v := collarCutoff S r
  let w := fun x => max (v x) (u x)
  have hv := collarCutoff_lipschitz S hr
  have hvc := collarCutoff_compact hS hb hr
  have hvb := collarCutoff_bounds S hr
  have hw := hv.max hu
  have hwb : ∀ x, 0 ≤ w x ∧ w x ≤ 1 := fun x =>
    ⟨(hvb x).1.trans (le_max_left _ _), max_le (hvb x).2 (hub x).2⟩
  have hwe : ∀ x ∈ S ∪ T, w x = 1 := by
    intro x hx
    rcases hx with hx | hx
    · simp only [w, v, collarCutoff_one r hx, max_eq_left (hub x).2]
    · simp only [w, v, hue x hx, max_eq_right (hvb x).2]
  have hbound : ∀ᵐ x, ‖fderiv ℝ w x‖ₑ ≤
      (thickening r S \ (S ∪ T)).indicator (fun _ => ENNReal.ofReal r⁻¹) x +
        ‖fderiv ℝ u x‖ₑ := by
    filter_upwards [hv.ae_differentiableAt (μ := volume), hu.ae_differentiableAt (μ := volume),
      hw.ae_differentiableAt (μ := volume)] with x hvx hux hwx
    by_cases hx : x ∈ S ∪ T
    · rw [fderiv_zero_of_one_le (fun y => (hwb y).2) (hwe x hx)]
      simp [eNorm_eq_nnNorm]
    · by_cases hxt : x ∈ thickening r S
      · rw [indicator_of_mem (show x ∈ thickening r S \ (S ∪ T) from ⟨hxt, hx⟩)]
        apply (fderiv_max_le hvx hux hwx).trans
        apply add_le_add _ le_rfl
        have hn := norm_fderiv_le_of_lipschitz ℝ hv (x₀ := x)
        rw [Real.coe_toNNReal _ (inv_nonneg.mpr hr.le)] at hn
        simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hn
      · rw [indicator_of_notMem (show x ∉ thickening r S \ (S ∪ T) from fun h => hxt h.1), zero_add]
        have hz : fderiv ℝ v x = 0 :=
          fderiv_zero_of_zero_nonneg (fun y => (hvb y).1) (collarCutoff_zero hS hr hxt)
        have hh := fderiv_max_le hvx hux hwx
        change ‖fderiv ℝ w x‖ₑ ≤ ‖fderiv ℝ v x‖ₑ + ‖fderiv ℝ u x‖ₑ at hh
        simpa only [hz, eNorm_eq_nnNorm, nnNorm_zero, ENNReal.coe_zero, zero_add] using hh
  have hwc := compactSupport_max hvc huc
  apply (relaxedEnergy_le hw hwc hwb (fun x hx => hwe x (Or.inl hx))).trans
  apply (lintegral_mono_ae hbound).trans
  rw [lintegral_add_right _ (measurable_fderiv ℝ u).eNorm]
  exact add_le_add (lintegral_indicator_const_le _ _) le_rfl

private lemma relaxedEnergy_excision {d : ℕ} {S T : Set (EuclideanSpace ℝ (Fin d))}
    (hb : Bornology.IsBounded S) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal r * relaxedEnergy d S ≤ volume (thickening r S \ (S ∪ T)) +
      ENNReal.ofReal r * relaxedEnergy d T := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [relaxedEnergy_empty]
  have h : relaxedEnergy d S ≤ ENNReal.ofReal r⁻¹ * volume (thickening r S \ (S ∪ T)) +
      relaxedEnergy d T := by
    conv_rhs => rw [relaxedEnergy]
    simp_rw [ENNReal.add_iInf]
    refine le_iInf fun u => le_iInf fun hu => le_iInf fun hc => le_iInf fun hub => le_iInf fun he => ?_
    obtain ⟨C, hC⟩ := hu
    exact relaxedEnergy_excision_aux hS hb hr hC hc hub he
  have hm := mul_le_mul le_rfl h (by positivity : (0 : ℝ≥0∞) ≤ relaxedEnergy d S)
    (by positivity : (0 : ℝ≥0∞) ≤ ENNReal.ofReal r)
  rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne', ENNReal.ofReal_one,
    one_mul] at hm
  exact hm

private lemma modulus_pos {ω : ℝ → ℝ} (hm : StrictMonoOn ω (Ici 0)) (hz : ω 0 = 0)
    {r : ℝ} (hr : 0 < r) : 0 < ω r := by
  rw [← hz]
  exact hm (by simp) hr.le hr

private lemma modulus_slope_zero {ω : ℝ → ℝ} (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0)
    {r R : ℝ} (hr : 0 < r) (hR : r ≤ R) : ω r / r ≤ ω R / R := by
  rcases hR.eq_or_lt with rfl | hR
  · exact le_rfl
  have h := hc.slope_mono_adjacent (x := 0) (y := r) (z := R) (by simp) (hr.le.trans hR.le) hr hR
  simp only [hz, sub_zero] at h
  have h' := (div_le_div_iff₀ hr (sub_pos.mpr hR)).mp h
  apply (div_le_div_iff₀ hr (hr.trans hR)).mpr
  nlinarith

private lemma modulus_unbounded {ω : ℝ → ℝ} (hm : StrictMonoOn ω (Ici 0))
    (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0) : Tendsto ω atTop atTop := by
  have hw : 0 < ω 1 := modulus_pos hm hz zero_lt_one
  have hg : Tendsto (fun x : ℝ => ω 1 * x) atTop atTop := tendsto_id.const_mul_atTop hw
  apply tendsto_atTop_mono' atTop _ hg
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have h := modulus_slope_zero hc hz zero_lt_one hr
  simp only [div_one] at h
  exact (le_div_iff₀ (zero_lt_one.trans_le hr)).mp h

private lemma modulus_surjective_nonneg {ω : ℝ → ℝ} (hct : ContinuousOn ω (Ici 0))
    (hm : StrictMonoOn ω (Ici 0)) (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0)
    {t : ℝ} (ht : 0 ≤ t) : ∃ r, 0 ≤ r ∧ ω r = t := by
  have h := intermediate_value_Ici hct (modulus_unbounded hm hc hz)
  have ht' : t ∈ Ici (ω 0) := by simpa only [hz, mem_Ici] using ht
  exact h ht'

private noncomputable def modulusInverse (ω : ℝ → ℝ) (t : ℝ) : ℝ :=
  Function.invFunOn ω (Ici 0) t

private lemma modulusInverse_spec {ω : ℝ → ℝ} (hct : ContinuousOn ω (Ici 0))
    (hm : StrictMonoOn ω (Ici 0)) (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ modulusInverse ω t ∧ ω (modulusInverse ω t) = t := by
  exact Function.invFunOn_pos (s := Ici 0) (modulus_surjective_nonneg hct hm hc hz ht)

private lemma modulusInverse_mono {ω : ℝ → ℝ} (hct : ContinuousOn ω (Ici 0))
    (hm : StrictMonoOn ω (Ici 0)) (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0) :
    StrictMonoOn (modulusInverse ω) (Ici 0) := by
  intro a ha b hb hab
  have h1 := modulusInverse_spec hct hm hc hz ha
  have h2 := modulusInverse_spec hct hm hc hz hb
  apply (hm.lt_iff_lt h1.1 h2.1).mp
  simpa only [h1.2, h2.2] using hab

private lemma modulusInverse_zero {ω : ℝ → ℝ} (hct : ContinuousOn ω (Ici 0))
    (hm : StrictMonoOn ω (Ici 0)) (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0) :
    modulusInverse ω 0 = 0 := by
  have h := modulusInverse_spec hct hm hc hz (le_refl 0)
  exact hm.injOn h.1 (by simp) (h.2.trans hz.symm)

private lemma modulusInverse_pos {ω : ℝ → ℝ} (hct : ContinuousOn ω (Ici 0))
    (hm : StrictMonoOn ω (Ici 0)) (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0)
    {t : ℝ} (ht : 0 < t) : 0 < modulusInverse ω t := by
  rw [← modulusInverse_zero hct hm hc hz]
  exact modulusInverse_mono hct hm hc hz (by simp) ht.le ht

private lemma modulusInverse_le {ω : ℝ → ℝ} (hct : ContinuousOn ω (Ici 0))
    (hm : StrictMonoOn ω (Ici 0)) (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0)
    {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) : modulusInverse ω t ≤ r ↔ t ≤ ω r := by
  have h := modulusInverse_spec hct hm hc hz ht
  simpa only [h.2] using (hm.le_iff_le h.1 hr).symm

private lemma modulus_doubling {d : ℕ} {ω : ℝ → ℝ}
    (hanti : AntitoneOn (fun r => ω r / r ^ d) (Ioi 0))
    {r : ℝ} (hr : 0 < r) : ω (2 * r) ≤ (2 : ℝ) ^ d * ω r := by
  have h2r : 2 * r ∈ Ioi 0 := show (0 : ℝ) < 2 * r from mul_pos (by norm_num) hr
  have h := hanti (show r ∈ Ioi 0 from hr) h2r (by linarith : r ≤ 2 * r)
  have h' := (div_le_div_iff₀ (pow_pos (mul_pos (by norm_num) hr) d) (pow_pos hr d)).mp h
  rw [mul_pow] at h'
  nlinarith [pow_pos hr d]

private lemma modulus_increment_bound {d : ℕ} {ω : ℝ → ℝ}
    (hm : StrictMonoOn ω (Ici 0)) (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0)
    (hanti : AntitoneOn (fun r => ω r / r ^ d) (Ioi 0))
    {r s R : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hsR : s ≤ R) (hR : 0 < R) :
    ω s - ω r ≤ (2 : ℝ) ^ d * (ω R / R) * (s - r) := by
  rcases hrs.eq_or_lt with rfl | hrs
  · simp
  have hs2R : s < 2 * R := hsR.trans_lt (by linarith)
  have hsl := hc.slope_mono_adjacent (x := r) (y := s) (z := 2 * R) hr
    (by linarith : 0 ≤ 2 * R) hrs hs2R
  have h := (div_le_div_iff₀ (sub_pos.mpr hrs) (sub_pos.mpr hs2R)).mp hsl
  have hdbl := modulus_doubling hanti hR
  have hnon : 0 ≤ ω s := by
    rw [← hz]
    exact hm.monotoneOn (by simp) (hr.trans hrs.le) (hr.trans hrs.le)
  have hwR := modulus_pos hm hz hR
  have hdiff : 0 ≤ ω s - ω r := sub_nonneg.mpr (hm.monotoneOn hr (hr.trans hrs.le) hrs.le)
  have hp : 0 < (2 : ℝ) ^ d := by positivity
  have hh : (ω s - ω r) * R ≤ (2 : ℝ) ^ d * ω R * (s - r) := by
    nlinarith
  convert (le_div_iff₀ hR).mpr hh using 1
  ring

private lemma sum_Ico_add_singleton {f : ℕ → ℝ} {n m : ℕ} (h : n ≤ m) :
    ∑ k ∈ Finset.Ico n (m + 1), f k = ∑ k ∈ Finset.Ico n m, f k + f m := by
  rw [Finset.sum_Ico_succ_top h]

private lemma sum_Ico_chain {f : ℕ → ℝ} {n m k : ℕ} (hnm : n ≤ m) (hmk : m ≤ k) :
    ∑ i ∈ Finset.Ico n k, f i =
      ∑ i ∈ Finset.Ico n m, f i + ∑ i ∈ Finset.Ico m k, f i := by
  exact (Finset.sum_Ico_consecutive f hnm hmk).symm

private lemma next_large_exists {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hns : ¬ Summable a)
    {L : ℕ → ℕ → ℝ} {B : ℝ} (hB : ∀ n m, ∑ k ∈ Finset.Ico (n + 1) m, L n k ≤ B)
    (n : ℕ) : ∃ m, n < m ∧ L n m * a n < a m := by
  by_contra hn
  push Not at hn
  apply hns
  refine summable_of_sum_range_le (c := (∑ k ∈ Finset.range (n + 1), a k) + a n * B) ha ?_
  intro m
  by_cases hnm : m ≤ n + 1
  · apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnm)
      (fun i hi hnot => ha i))
    exact le_add_of_nonneg_right (mul_nonneg (ha n) (by
      have := hB n (n + 1)
      simpa using this))
  · have hnm' : n + 1 ≤ m := le_of_not_ge hnm
    rw [← Nat.Ico_zero_eq_range, sum_Ico_chain (Nat.zero_le (n + 1)) hnm']
    rw [Nat.Ico_zero_eq_range]
    apply add_le_add le_rfl
    calc
      ∑ k ∈ Finset.Ico (n + 1) m, a k ≤
          ∑ k ∈ Finset.Ico (n + 1) m, L n k * a n := by
        apply Finset.sum_le_sum
        intro k hk
        exact hn k (Nat.lt_of_succ_le (Finset.mem_Ico.mp hk).1)
      _ = a n * ∑ k ∈ Finset.Ico (n + 1) m, L n k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        ring
      _ ≤ a n * B := mul_le_mul_of_nonneg_left (hB n m) (ha n)

private lemma next_large_spec {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hns : ¬ Summable a)
    {L : ℕ → ℕ → ℝ} {B : ℝ} (hB : ∀ n m, ∑ k ∈ Finset.Ico (n + 1) m, L n k ≤ B)
    (n : ℕ) : ∃ m, n < m ∧ L n m * a n < a m ∧
      (∀ k, n < k → k < m → a k ≤ L n k * a n) := by
  classical
  let h := next_large_exists ha hns hB n
  refine ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2, ?_⟩
  intro k hnk hkm
  have hk := Nat.find_min h hkm
  exact le_of_not_gt (fun hlt => hk ⟨hnk, hlt⟩)

private lemma multiscale_subsequence {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hns : ¬ Summable a)
    {A B : ℝ} (hstep : ∀ n, a (n + 1) ≤ A * a n)
    {L : ℕ → ℕ → ℝ} (hLpos : ∀ n m, n < m → 0 < L n m)
    (hLhalf : ∀ n m, n < m → L n m ≤ 1 / 2)
    (hB : ∀ n m, ∑ k ∈ Finset.Ico (n + 1) m, L n k ≤ B) (n₀ : ℕ) :
    ∃ (u : ℕ → ℕ) (s : ℕ → ℝ),
      u 0 = n₀ ∧ StrictMono u ∧ s 0 = a n₀ ∧ (∀ k, 0 < s k) ∧ Monotone s ∧
      (∀ k, s (k + 1) = s k * (a (u (k + 1)) / a (u k)) / L (u k) (u (k + 1))) ∧
      (∀ k, ∑ i ∈ Finset.Ico n₀ (u (k + 1) + 1), a i ≤ (2 * (B + 1) + A) * s k) ∧
      ¬ BddAbove (range s) := by
  classical
  choose next hn hlarge hsmall using next_large_spec (fun n => (ha n).le) hns hB
  let u : ℕ → ℕ := Nat.rec n₀ (fun _ n => next n)
  have hu0 : u 0 = n₀ := rfl
  have hus : ∀ k, u (k + 1) = next (u k) := fun _ => rfl
  have hu : StrictMono u := strictMono_nat_of_lt_succ (fun k => hn (u k))
  let P := fun k => ∏ i ∈ Finset.range k, L (u i) (u (i + 1))
  have hP0 : P 0 = 1 := by simp [P]
  have hPs : ∀ k, P (k + 1) = P k * L (u k) (u (k + 1)) := by
    intro k
    exact Finset.prod_range_succ _ _
  have hPpos : ∀ k, 0 < P k := by
    intro k
    apply Finset.prod_pos
    intro i hi
    exact hLpos _ _ (hu (Nat.lt_succ_self i))
  have hPbound : ∀ k, P k ≤ (1 / 2 : ℝ) ^ k := by
    intro k
    dsimp [P]
    calc
      _ ≤ ∏ i ∈ Finset.range k, (1 / 2 : ℝ) :=
        Finset.prod_le_prod₀ (fun i hi => (hLpos _ _ (hu (Nat.lt_succ_self i))).le)
          (fun i hi => hLhalf _ _ (hu (Nat.lt_succ_self i)))
      _ = _ := by simp
  let s := fun k => a (u k) / P k
  have hspos : ∀ k, 0 < s k := fun k => div_pos (ha _) (hPpos k)
  have hs0 : s 0 = a n₀ := by simp [s, hu0, hP0]
  have hsstep : ∀ k, s (k + 1) = s k * (a (u (k + 1)) / a (u k)) /
      L (u k) (u (k + 1)) := by
    intro k
    dsimp only [s]
    rw [hPs]
    field_simp [(ha (u k)).ne']
  have hsmono : Monotone s := by
    apply monotone_nat_of_le_succ
    intro k
    have hl := hlarge (u k)
    have hlp := hLpos _ _ (hu (Nat.lt_succ_self k))
    change L (u k) (u (k + 1)) * a (u k) < a (u (k + 1)) at hl
    dsimp only [s]
    rw [hPs]
    apply (div_le_div_iff₀ (hPpos k) (mul_pos (hPpos k) hlp)).mpr
    nlinarith [hPpos k]
  have hblock : ∀ k, ∑ i ∈ Finset.Ico (u k) (u (k + 1)), a i ≤ (B + 1) * a (u k) := by
    intro k
    rw [sum_Ico_chain (Nat.le_succ (u k)) (Nat.succ_le_iff.mpr (hu (Nat.lt_succ_self k)))]
    simp only [Finset.Ico_self, Finset.sum_Ico_succ_top (le_refl (u k)), Finset.sum_empty, zero_add]
    have ht : ∑ i ∈ Finset.Ico (u k + 1) (u (k + 1)), a i ≤ B * a (u k) := by
      calc
        _ ≤ ∑ i ∈ Finset.Ico (u k + 1) (u (k + 1)), L (u k) i * a (u k) := by
          apply Finset.sum_le_sum
          intro i hi
          exact hsmall (u k) i (Nat.lt_of_succ_le (Finset.mem_Ico.mp hi).1)
            (Finset.mem_Ico.mp hi).2
        _ = (∑ i ∈ Finset.Ico (u k + 1) (u (k + 1)), L (u k) i) * a (u k) :=
          (Finset.sum_mul _ _ _).symm
        _ ≤ B * a (u k) := mul_le_mul_of_nonneg_right (hB _ _) (ha _).le
    linarith
  have hb0 : 0 ≤ B := by simpa using hB 0 1
  have hA : 0 < A := by
    have h := (ha 1).trans_le (hstep 0)
    exact pos_of_mul_pos_left h (ha 0).le
  have hjump : ∀ k, a (u (k + 1)) ≤ A * a (u k) := by
    intro k
    have hlt : u k < u (k + 1) := hu (Nat.lt_succ_self k)
    by_cases heq : u (k + 1) = u k + 1
    · rw [heq]
      exact hstep _
    · have hprev : u k < u (k + 1) - 1 := by omega
      have hm := hsmall (u k) (u (k + 1) - 1) hprev (by rw [← hus]; omega)
      have hhalf := hLhalf _ _ hprev
      have hg := hstep (u (k + 1) - 1)
      rw [Nat.sub_add_cancel (by omega)] at hg
      exact hg.trans (mul_le_mul_of_nonneg_left
        (hm.trans ((mul_le_mul_of_nonneg_right hhalf (ha _).le).trans (by linarith [ha (u k)]))) hA.le)
  have hsum : ∀ k, ∑ i ∈ Finset.Ico n₀ (u (k + 1)), a i ≤
      (B + 1) * ∑ j ∈ Finset.range (k + 1), a (u j) := by
    intro k
    induction k with
    | zero => simpa only [hu0, Nat.zero_add, Finset.sum_range_one] using hblock 0
    | succ k ih =>
      rw [sum_Ico_chain (by simpa only [← hu0] using hu.monotone (Nat.zero_le (k + 1)))
        (hu.monotone (Nat.le_succ (k + 1))), Finset.sum_range_succ, mul_add]
      exact add_le_add ih (hblock (k + 1))
  have hsumb : ∀ k, ∑ j ∈ Finset.range (k + 1), a (u j) ≤ 2 * s k := by
    intro k
    calc
      _ ≤ ∑ j ∈ Finset.range (k + 1), s k * (1 / 2 : ℝ) ^ j := by
        apply Finset.sum_le_sum
        intro j hj
        have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        calc
          a (u j) = s j * P j := by dsimp [s]; rw [div_mul_cancel₀ _ (hPpos j).ne']
          _ ≤ s k * (1 / 2 : ℝ) ^ j :=
            mul_le_mul (hsmono hjk) (hPbound j) (hPpos j).le (hspos k).le
      _ = s k * ∑ j ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ j := (Finset.mul_sum _ _ _).symm
      _ ≤ s k * 2 := by
        apply mul_le_mul_of_nonneg_left _ (hspos k).le
        have h := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).sum_le_tsum (Finset.range (k + 1))
            (fun j hj => by positivity)
        norm_num [tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)] at h
        exact h
      _ = 2 * s k := mul_comm _ _
  have hprefix : ∀ k, ∑ i ∈ Finset.Ico n₀ (u (k + 1) + 1), a i ≤ (2 * (B + 1) + A) * s k := by
    intro k
    rw [sum_Ico_add_singleton (by simpa only [← hu0] using hu.monotone (Nat.zero_le (k + 1)))]
    have h1 := (hsum k).trans (mul_le_mul_of_nonneg_left (hsumb k) (by linarith : 0 ≤ B + 1))
    have ha_le : a (u k) ≤ s k := by
      calc
        _ = s k * P k := by dsimp [s]; rw [div_mul_cancel₀ _ (hPpos k).ne']
        _ ≤ s k * 1 := mul_le_mul_of_nonneg_left ((hPbound k).trans
          (pow_le_one₀ (by norm_num) (by norm_num))) (hspos k).le
        _ = _ := mul_one _
    have h2 := (hjump k).trans (mul_le_mul_of_nonneg_left ha_le hA.le)
    nlinarith
  refine ⟨u, s, hu0, hu, hs0, hspos, hsmono, hsstep, hprefix, ?_⟩
  rintro ⟨M, hM⟩
  apply hns
  refine summable_of_sum_range_le
    (c := (∑ i ∈ Finset.Ico 0 n₀, a i) + (2 * (B + 1) + A) * M)
    (fun n => (ha n).le) ?_
  intro m
  have hmu : m ≤ u (m + 1) + 1 := (Nat.le_succ m).trans
    ((hu.id_le (m + 1)).trans (Nat.le_succ _))
  have hsup := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmu)
    (fun i hi hnot => (ha i).le)
  have h0u' : n₀ ≤ u (m + 1) := by simpa only [← hu0] using hu.monotone (Nat.zero_le (m + 1))
  have h0u : n₀ ≤ u (m + 1) + 1 := h0u'.trans (Nat.le_succ _)
  rw [← Nat.Ico_zero_eq_range (u (m + 1) + 1), sum_Ico_chain (Nat.zero_le n₀) h0u] at hsup
  exact hsup.trans (add_le_add le_rfl ((hprefix m).trans
    (mul_le_mul_of_nonneg_left (hM (mem_range_self m)) (by linarith))))

private lemma multiscale_first_failure {a T : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hns : ¬ Summable a)
    {A B c : ℝ} (hc : 0 < c) (hstep : ∀ n, a (n + 1) ≤ A * a n)
    {L : ℕ → ℕ → ℝ} (hLpos : ∀ n m, n < m → 0 < L n m)
    (hLhalf : ∀ n m, n < m → L n m ≤ 1 / 2)
    (hB : ∀ n m, ∑ k ∈ Finset.Ico (n + 1) m, L n k ≤ B)
    (hT : BddAbove (range T)) {n₀ : ℕ} (hstart : a n₀ ≤ c * T n₀) :
    ∃ N M, n₀ ≤ N ∧ N < M ∧
      ∑ k ∈ Finset.Ico n₀ (M + 1), a k ≤
        (2 * (B + 1) + A) * (2 * c) *
          (T N - 2⁻¹ * L N M * T M * a N / a M) := by
  obtain ⟨u, s, hu0, hu, hs0, hspos, hsmono, hsstep, hprefix, hsbad⟩ :=
    multiscale_subsequence ha hns hstep hLpos hLhalf hB n₀
  have hfail : ∃ k, c * T (u k) < s k := by
    by_contra hf
    push Not at hf
    obtain ⟨C, hC⟩ := hT
    apply hsbad
    refine ⟨c * C, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (hf k).trans (mul_le_mul_of_nonneg_left (hC (mem_range_self _)) hc.le)
  let m := Nat.find hfail
  have hm : c * T (u m) < s m := Nat.find_spec hfail
  have hm0 : m ≠ 0 := by
    intro h
    rw [h, hu0, hs0] at hm
    linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hprev : s k ≤ c * T (u k) := by
    apply le_of_not_gt
    exact Nat.find_min hfail (by omega)
  have hm' : c * T (u (k + 1)) < s (k + 1) := by simpa only [hk] using hm
  have hrel := hsstep k
  have hLp := hLpos _ _ (hu (Nat.lt_succ_self k))
  have hrel' : s (k + 1) * L (u k) (u (k + 1)) * a (u k) = s k * a (u (k + 1)) := by
    rw [hrel]
    field_simp [hLp.ne', (ha (u k)).ne']
  have hmain : s k ≤ 2 * c *
      (T (u k) - 2⁻¹ * L (u k) (u (k + 1)) * T (u (k + 1)) * a (u k) / a (u (k + 1))) := by
    have he := mul_lt_mul_of_pos_right hm' (mul_pos hLp (ha (u k)))
    have hb : c * T (u (k + 1)) * (L (u k) (u (k + 1)) * a (u k)) <
        s k * a (u (k + 1)) := by nlinarith [hrel']
    have hden : 2 * c *
        (T (u k) - 2⁻¹ * L (u k) (u (k + 1)) * T (u (k + 1)) * a (u k) / a (u (k + 1))) =
        (2 * c * T (u k) * a (u (k + 1)) -
          c * L (u k) (u (k + 1)) * T (u (k + 1)) * a (u k)) / a (u (k + 1)) := by
      field_simp [(ha (u (k + 1))).ne']
    rw [hden]
    apply (le_div_iff₀ (ha (u (k + 1)))).mpr
    nlinarith [mul_le_mul_of_nonneg_right hprev (ha (u (k + 1))).le]
  have hB0 : 0 ≤ B := by simpa using hB 0 1
  have hA0 : 0 < A := pos_of_mul_pos_left ((ha 1).trans_le (hstep 0)) (ha 0).le
  refine ⟨u k, u (k + 1), ?_, hu (Nat.lt_succ_self k), ?_⟩
  · simpa only [← hu0] using hu.monotone (Nat.zero_le k)
  · exact (hprefix k).trans (by
      have h := mul_le_mul_of_nonneg_left hmain (by linarith : 0 ≤ 2 * (B + 1) + A)
      simpa only [mul_assoc] using h)

private lemma telescoping_summable {a b : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    {K : ℝ} (hK : 0 ≤ K)
    (hstep : ∀ n, ∃ m, n < m ∧ ∑ i ∈ Finset.Ico (n + 1) (m + 1), a i ≤ K * (b n - b m)) :
    Summable a := by
  classical
  choose next hn hnext using hstep
  let u : ℕ → ℕ := Nat.rec 0 (fun _ n => next n)
  have hu0 : u 0 = 0 := rfl
  have hu : StrictMono u := strictMono_nat_of_lt_succ (fun k => hn (u k))
  have hsum : ∀ k, ∑ i ∈ Finset.Ico 1 (u k + 1), a i ≤ K * (b 0 - b (u k)) := by
    intro k
    induction k with
    | zero => simp only [hu0, Nat.zero_add, Finset.Ico_self, Finset.sum_empty, sub_self, mul_zero, le_refl]
    | succ k ih =>
      have h := hnext (u k)
      change ∑ i ∈ Finset.Ico (u k + 1) (u (k + 1) + 1), a i ≤ K * (b (u k) - b (u (k + 1))) at h
      rw [sum_Ico_chain (by omega : 1 ≤ u k + 1)
        (Nat.add_le_add_right (hu.monotone (Nat.le_succ k)) 1)]
      linarith
  refine summable_of_sum_range_le (c := a 0 + K * b 0) ha ?_
  intro m
  have hmu : m ≤ u m + 1 := (hu.id_le m).trans (Nat.le_succ _)
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmu)
    (fun i hi hnot => ha i)
  rw [← Nat.Ico_zero_eq_range (u m + 1), sum_Ico_chain (by omega : 0 ≤ 1)
    (by omega : 1 ≤ u m + 1)] at hle
  have hs := hsum m
  have hK' := mul_nonneg hK (hb (u m))
  norm_num only [Finset.sum_Ico_succ_top (le_refl 0), Finset.Ico_self,
    Finset.sum_empty, zero_add] at hle
  exact hle.trans (by linarith : a 0 + ∑ i ∈ Finset.Ico 1 (u m + 1), a i ≤ a 0 + K * b 0)

private lemma finite_overlap_measure_le {X ι : Type*} [MeasurableSpace X] (μ : Measure X)
    (s : Finset ι) (A : ι → Set X) (T : Set X) (M : ℝ≥0∞)
    (hm : ∀ i ∈ s, MeasurableSet (A i)) (hsub : ∀ i ∈ s, A i ⊆ T)
    (hcount : ∀ x, (∑ i ∈ s, (A i).indicator (fun _ => (1 : ℝ≥0∞)) x) ≤ M) :
    (∑ i ∈ s, μ (A i)) ≤ M * μ T := by
  classical
  calc
    _ = ∫⁻ x, ∑ i ∈ s, (A i).indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ := by
      rw [lintegral_finsetSum]
      · apply Finset.sum_congr rfl
        intro i hi
        simp only [lintegral_indicator_const (hm i hi), one_mul]
      · intro i hi
        exact measurable_const.indicator (hm i hi)
    _ ≤ ∫⁻ x, T.indicator (fun _ => M) x ∂μ := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ T
      · simpa only [indicator_of_mem hx] using hcount x
      · rw [indicator_of_notMem hx]
        have hh : ∀ i ∈ s, x ∉ A i := fun i hi hxi => hx (hsub i hi hxi)
        simp only [Finset.sum_eq_zero (fun i hi => indicator_of_notMem (hh i hi) _), le_refl]
    _ ≤ M * μ T := lintegral_indicator_const_le _ _

private lemma obstacle_sum_le {ι κ : Type*} (s : Finset ι) (t : Finset κ) (R : ι → κ → Prop)
    [DecidableRel R]
    (p : κ → ℝ≥0∞) (C : ℝ≥0∞)
    (hcount : ∀ j ∈ t, (∑ i ∈ s, if R i j then (1 : ℝ≥0∞) else 0) ≤ C) :
    (∑ i ∈ s, ∑ j ∈ t, if R i j then p j else 0) ≤ C * ∑ j ∈ t, p j := by
  classical
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  calc
    _ = (∑ i ∈ s, if R i j then (1 : ℝ≥0∞) else 0) * p j := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      split_ifs <;> simp
    _ ≤ C * p j := mul_le_mul (hcount j hj) le_rfl (by positivity) (by positivity)

private lemma averaged_excision {d : ℕ} {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (E : ι → Set (EuclideanSpace ℝ (Fin d))) (A : κ → Set (EuclideanSpace ℝ (Fin d)))
    (G : Set (EuclideanSpace ℝ (Fin d))) {r : ℝ} (hr : 0 < r)
    (hE : ∀ i ∈ s, Bornology.IsBounded (E i))
    (hmE : ∀ i ∈ s, MeasurableSet (E i)) (hmA : ∀ j ∈ t, MeasurableSet (A j))
    {K C : ℝ≥0∞}
    (hsub : ∀ i ∈ s, thickening r (E i) \ E i ⊆ G)
    (hover : ∀ x, (∑ i ∈ s, (thickening r (E i) \ E i).indicator (fun _ => (1 : ℝ≥0∞)) x) ≤ K)
    (hob : ∀ j ∈ t, (∑ i ∈ s, @ite ℝ≥0∞ (((thickening r (E i) \ E i) ∩ A j).Nonempty)
      (Classical.propDecidable _)
      1 0) ≤ C) :
    ENNReal.ofReal r * (∑ i ∈ s, relaxedEnergy d (E i)) ≤
      K * volume (G \ ⋃ j ∈ t, A j) + C * ENNReal.ofReal r * ∑ j ∈ t, relaxedEnergy d (A j) := by
  classical
  let D := fun i => thickening r (E i) \ E i
  let J := fun i => t.filter (fun j => (D i ∩ A j).Nonempty)
  let U := ⋃ j ∈ t, A j
  have hpoint : ∀ i ∈ s, ENNReal.ofReal r * relaxedEnergy d (E i) ≤
      volume (D i \ U) + ENNReal.ofReal r * ∑ j ∈ t,
        if (D i ∩ A j).Nonempty then relaxedEnergy d (A j) else 0 := by
    intro i hi
    have heq : thickening r (E i) \ (E i ∪ ⋃ j ∈ J i, A j) = D i \ U := by
      ext x
      simp only [Set.mem_sdiff, mem_union, not_or, mem_iUnion, exists_prop, D, U, J, Finset.mem_filter]
      constructor
      · rintro ⟨hxt, hxE, hx⟩
        refine ⟨⟨hxt, hxE⟩, ?_⟩
        rintro ⟨j, hj, hxj⟩
        exact hx ⟨j, ⟨hj, ⟨x, ⟨hxt, hxE⟩, hxj⟩⟩, hxj⟩
      · rintro ⟨⟨hxt, hxE⟩, hx⟩
        refine ⟨hxt, hxE, ?_⟩
        rintro ⟨j, ⟨hj, _⟩, hxj⟩
        exact hx ⟨j, hj, hxj⟩
    have h := relaxedEnergy_excision (T := ⋃ j ∈ J i, A j) (hE i hi) hr
    rw [heq] at h
    apply h.trans
    apply add_le_add le_rfl
    apply mul_le_mul le_rfl _ (by positivity) (by positivity)
    simpa only [J, Finset.sum_filter] using relaxedEnergy_finite_union (J i) A
  have hvol : ∑ i ∈ s, volume (D i \ U) ≤ K * volume (G \ U) := by
    apply finite_overlap_measure_le volume s (fun i => D i \ U) (G \ U) K
    · intro i hi
      exact (isOpen_thickening.measurableSet.diff (hmE i hi)).diff
        (t.measurableSet_biUnion hmA)
    · intro i hi x hx
      exact ⟨hsub i hi hx.1, hx.2⟩
    · intro x
      apply le_trans _ (hover x)
      apply Finset.sum_le_sum
      intro i hi
      exact indicator_le_indicator_of_subset (sdiff_subset) (fun y => by positivity) x
  rw [Finset.mul_sum]
  apply (Finset.sum_le_sum hpoint).trans
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have ho := obstacle_sum_le s t (fun i j => (D i ∩ A j).Nonempty)
    (fun j => relaxedEnergy d (A j)) C hob
  apply add_le_add hvol
  calc
    _ ≤ ENNReal.ofReal r * (C * ∑ j ∈ t, relaxedEnergy d (A j)) :=
      mul_le_mul le_rfl ho (by positivity) (by positivity)
    _ = _ := by ring

private noncomputable def dyadicRadius (ω : ℝ → ℝ) (n : ℕ) : ℝ :=
  modulusInverse ω ((2 : ℝ) ^ n)⁻¹

private lemma dyadicRadius_pos {ω : ℝ → ℝ} (hct : ContinuousOn ω (Ici 0))
    (hm : StrictMonoOn ω (Ici 0)) (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0) (n : ℕ) :
    0 < dyadicRadius ω n := modulusInverse_pos hct hm hc hz (by positivity)

private lemma dyadicRadius_value {ω : ℝ → ℝ} (hct : ContinuousOn ω (Ici 0))
    (hm : StrictMonoOn ω (Ici 0)) (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0) (n : ℕ) :
    ω (dyadicRadius ω n) = ((2 : ℝ) ^ n)⁻¹ :=
  (modulusInverse_spec hct hm hc hz (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹)).2

private lemma dyadicRadius_antitone {ω : ℝ → ℝ} (hct : ContinuousOn ω (Ici 0))
    (hm : StrictMonoOn ω (Ici 0)) (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0) :
    StrictAnti (dyadicRadius ω) := by
  intro n m hnm
  apply modulusInverse_mono hct hm hc hz (show ((2 : ℝ) ^ m)⁻¹ ∈ Ici 0
      from inv_nonneg.mpr (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m))
    (show ((2 : ℝ) ^ n)⁻¹ ∈ Ici 0
      from inv_nonneg.mpr (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n))
  exact (inv_lt_inv₀ (by positivity) (by positivity)).2
    (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hnm)

private lemma dyadicRadius_tendsto {ω : ℝ → ℝ} (hct : ContinuousOn ω (Ici 0))
    (hm : StrictMonoOn ω (Ici 0)) (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0) :
    Tendsto (dyadicRadius ω) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hw := modulus_pos hm hz hε
  filter_upwards [ht.eventually_lt_const hw] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_pos (dyadicRadius_pos hct hm hc hz n)]
  apply (hm.lt_iff_lt (dyadicRadius_pos hct hm hc hz n).le hε.le).mp
  rwa [dyadicRadius_value hct hm hc hz]

private lemma geometric_weight_subsequence {d : ℕ} (hd : 0 < d) {v : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n)
    (hs : Summable (fun n : ℕ => (2 : ℝ) ^ ((n : ℝ) / d) * v n)) (i : Fin d) :
    Summable (fun k => (2 : ℝ) ^ k * v (k * d + i)) := by
  have hinj : Function.Injective (fun k : ℕ => k * d + i) := by
    intro k l hkl
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_right_cancel hkl)
  have hsub := hs.comp_injective hinj
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (hv _)) _ hsub
  intro k
  change (2 : ℝ) ^ k * v (k * d + i) ≤ (2 : ℝ) ^ (((k * d + i : ℕ) : ℝ) / d) * v (k * d + i)
  apply mul_le_mul_of_nonneg_right _ (hv _)
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  apply (le_div_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)).mpr
  push_cast
  exact le_add_of_nonneg_right (by positivity)

private lemma exists_positive_image_of_series {d : ℕ} (hd : 0 < d) {ω : ℝ → ℝ}
    (hct : ContinuousOn ω (Ici 0)) (hm : StrictMonoOn ω (Ici 0))
    (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0)
    (hs : Summable (fun n : ℕ => (2 : ℝ) ^ ((n : ℝ) / d) * dyadicRadius ω n)) :
    ∃ (A : Set (EuclideanSpace ℝ (Fin d))) (f : A → ℝ),
      (∀ x y : A, |f x - f y| ≤ ω (dist x.val y.val)) ∧ volume (range f) ≠ 0 := by
  apply exists_positive_image_of_gaps hd (dyadicRadius_pos hct hm hc hz)
    (geometric_weight_subsequence hd (fun n => (dyadicRadius_pos hct hm hc hz n).le) hs)
    hm.monotoneOn hz
  intro n
  exact (dyadicRadius_value hct hm hc hz n).ge

private noncomputable def labelCell {d : ℕ} (ω : ℝ → ℝ) (F : ℝ → EuclideanSpace ℝ (Fin d))
    (a b : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∃ t, t ∈ Icc 0 1 ∧ a < t ∧ t < b ∧
    dist x (F t) < modulusInverse ω (min (t - a) (b - t)) / 8}

private lemma labelCell_open {d : ℕ} (ω : ℝ → ℝ) (F : ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ) :
    IsOpen (labelCell ω F a b) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨t, ht, ha, hb, hx⟩
  apply mem_of_superset (isOpen_ball.mem_nhds hx)
  intro y hy
  exact ⟨t, ht, ha, hb, hy⟩

private lemma labelCell_mono {d : ℕ} {ω : ℝ → ℝ} (hct : ContinuousOn ω (Ici 0))
    (hm : StrictMonoOn ω (Ici 0)) (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0)
    (F : ℝ → EuclideanSpace ℝ (Fin d)) {a b a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    labelCell ω F a b ⊆ labelCell ω F a' b' := by
  rintro x ⟨t, ht, hat, htb, hxt⟩
  refine ⟨t, ht, ha.trans_lt hat, htb.trans_le hb, hxt.trans_le ?_⟩
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply (modulusInverse_mono hct hm hc hz).monotoneOn
  · exact le_min (sub_nonneg.mpr hat.le) (sub_nonneg.mpr htb.le)
  · change 0 ≤ min (t - a') (b' - t)
    exact le_min (by linarith) (by linarith)
  · exact min_le_min (by linarith) (by linarith)

private lemma labelCell_contains_ball {d : ℕ} (ω : ℝ → ℝ) (F : ℝ → EuclideanSpace ℝ (Fin d))
    {a b t : ℝ} (ht : t ∈ Icc 0 1) (ha : a < t) (hb : t < b) :
    ball (F t) (modulusInverse ω (min (t - a) (b - t)) / 8) ⊆ labelCell ω F a b :=
  fun _x hx => ⟨t, ht, ha, hb, hx⟩

private lemma labelCell_bounded {d : ℕ} {ω : ℝ → ℝ} (hct : ContinuousOn ω (Ici 0))
    (hm : StrictMonoOn ω (Ici 0)) (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0)
    {F : ℝ → EuclideanSpace ℝ (Fin d)} (hF : Bornology.IsBounded (F '' Icc 0 1)) (a b : ℝ) :
    Bornology.IsBounded (labelCell ω F a b) := by
  have hR : 0 ≤ modulusInverse ω (max 0 (b - a)) :=
    (modulusInverse_spec hct hm hc hz (le_max_left _ _)).1
  apply (hF.thickening (δ := modulusInverse ω (max 0 (b - a)) / 8 + 1)).subset
  rintro x ⟨t, ht, hat, htb, hxt⟩
  apply mem_thickening_iff.mpr
  refine ⟨F t, ⟨t, ht, rfl⟩, hxt.trans_le ?_⟩
  have hdep : min (t - a) (b - t) ≤ max 0 (b - a) := by
    exact (min_le_left _ _).trans ((by linarith : t - a ≤ b - a).trans (le_max_right _ _))
  have h := (modulusInverse_mono hct hm hc hz).monotoneOn
    (show min (t - a) (b - t) ∈ Ici 0 from le_min (sub_nonneg.mpr hat.le) (sub_nonneg.mpr htb.le))
    (show max 0 (b - a) ∈ Ici 0 from le_max_left 0 (b - a)) hdep
  linarith

private lemma labelCell_separated {d : ℕ} {ω : ℝ → ℝ} (hct : ContinuousOn ω (Ici 0))
    (hm : StrictMonoOn ω (Ici 0)) (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0)
    {F : ℝ → EuclideanSpace ℝ (Fin d)}
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |s - t| ≤ ω (dist (F s) (F t)))
    {a b a' b' σ : ℝ} (hσ : 0 ≤ σ) (hgap : b + σ ≤ a')
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ labelCell ω F a b)
    (hy : y ∈ labelCell ω F a' b') : modulusInverse ω σ / 2 < dist x y := by
  obtain ⟨s, hs, has, hsb, hxs⟩ := hx
  obtain ⟨t, ht, hat, htb, hyt⟩ := hy
  have hst : s < t := by linarith
  have hσst : σ ≤ t - s := by linarith
  have hdep1 : min (s - a) (b - s) ≤ t - s := by
    apply (min_le_right _ _).trans
    linarith
  have hdep2 : min (t - a') (b' - t) ≤ t - s := by
    apply (min_le_left _ _).trans
    linarith
  have hρ := (modulusInverse_mono hct hm hc hz).monotoneOn
  have h1 := hρ (show min (s - a) (b - s) ∈ Ici 0 from
    le_min (sub_nonneg.mpr has.le) (sub_nonneg.mpr hsb.le)) (sub_nonneg.mpr hst.le) hdep1
  have h2 := hρ (show min (t - a') (b' - t) ∈ Ici 0 from
    le_min (sub_nonneg.mpr hat.le) (sub_nonneg.mpr htb.le)) (sub_nonneg.mpr hst.le) hdep2
  have h3 := hρ hσ (sub_nonneg.mpr hst.le) hσst
  have hd : modulusInverse ω (t - s) ≤ dist (F s) (F t) := by
    apply (modulusInverse_le hct hm hc hz (sub_nonneg.mpr hst.le) dist_nonneg).mpr
    simpa only [abs_of_nonpos (sub_nonpos.mpr hst.le), neg_sub] using hF s hs t ht
  have hp := modulusInverse_pos hct hm hc hz (sub_pos.mpr hst)
  have htri := dist_triangle4 (F s) x y (F t)
  rw [dist_comm (F s) x] at htri
  linarith

private lemma labelCell_disjoint {d : ℕ} {ω : ℝ → ℝ} (hct : ContinuousOn ω (Ici 0))
    (hm : StrictMonoOn ω (Ici 0)) (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0)
    {F : ℝ → EuclideanSpace ℝ (Fin d)}
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |s - t| ≤ ω (dist (F s) (F t)))
    {a b a' b' : ℝ} (hgap : b ≤ a') : Disjoint (labelCell ω F a b) (labelCell ω F a' b') := by
  apply disjoint_left.mpr
  intro x hx hy
  have h := labelCell_separated hct hm hc hz hF (σ := 0) le_rfl (by simpa using hgap) hx hy
  simp only [modulusInverse_zero hct hm hc hz, zero_div, dist_self, lt_self_iff_false] at h

private lemma labelCell_thickening_disjoint {d : ℕ} {ω : ℝ → ℝ} (hct : ContinuousOn ω (Ici 0))
    (hm : StrictMonoOn ω (Ici 0)) (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0)
    {F : ℝ → EuclideanSpace ℝ (Fin d)}
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |s - t| ≤ ω (dist (F s) (F t)))
    {a b a' b' σ : ℝ} (hσ : 0 < σ) (hgap : b + σ ≤ a') :
    Disjoint (thickening (modulusInverse ω σ / 8) (labelCell ω F a b))
      (thickening (modulusInverse ω σ / 8) (labelCell ω F a' b')) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨y, hy', hxy⟩ := mem_thickening_iff.mp hx
  obtain ⟨z, hz', hxz⟩ := mem_thickening_iff.mp hy
  have hsep := labelCell_separated hct hm hc hz hF hσ.le hgap hy' hz'
  have htri := dist_triangle y x z
  rw [dist_comm y x] at htri
  have hpos := modulusInverse_pos hct hm hc hz hσ
  linarith

private lemma modulusInverse_scale_le {ω : ℝ → ℝ} (hct : ContinuousOn ω (Ici 0))
    (hm : StrictMonoOn ω (Ici 0)) (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0)
    {t c : ℝ} (ht : 0 < t) (hc1 : 1 ≤ c) :
    modulusInverse ω (c * t) ≤ c * modulusInverse ω t := by
  have hp := modulusInverse_pos hct hm hc hz ht
  have hcp : 0 < c := zero_lt_one.trans_le hc1
  apply (modulusInverse_le hct hm hc hz (mul_pos hcp ht).le (mul_pos hcp hp).le).mpr
  have h := modulus_slope_zero hc hz hp (le_mul_of_one_le_left hp.le hc1)
  rw [(modulusInverse_spec hct hm hc hz ht.le).2] at h
  have h' := (div_le_div_iff₀ hp (mul_pos hcp hp)).mp h
  nlinarith

private lemma labelCell_expand {d : ℕ} {ω : ℝ → ℝ} (hct : ContinuousOn ω (Ici 0))
    (hm : StrictMonoOn ω (Ici 0)) (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0)
    (hanti : AntitoneOn (fun r => ω r / r ^ d) (Ioi 0))
    (F : ℝ → EuclideanSpace ℝ (Fin d)) {a b w v τ : ℝ}
    (hw : 0 < w) (hv : 0 < v) (hvw : v ≤ w) (hwidth : b - a ≤ 3 * w)
    (hτ : (8 : ℝ) ^ d * (w / modulusInverse ω w) * modulusInverse ω v ≤ τ) :
    thickening (modulusInverse ω v / 8) (labelCell ω F a b) ⊆ labelCell ω F (a - τ) (b + τ) := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp hx
  obtain ⟨t, ht, hat, htb, hyt⟩ := hy
  let u := min (t - a) (b - t)
  have hu : 0 < u := lt_min (by linarith) (by linarith)
  have hu2 : u ≤ 2 * w := by
    have h1 := min_le_left (t - a) (b - t)
    have h2 := min_le_right (t - a) (b - t)
    dsimp only [u]
    linarith
  have hρw := modulusInverse_pos hct hm hc hz hw
  have hρv := modulusInverse_pos hct hm hc hz hv
  have hρu := modulusInverse_pos hct hm hc hz hu
  have hmono := (modulusInverse_mono hct hm hc hz).monotoneOn
  have huv : modulusInverse ω u ≤ 2 * modulusInverse ω w :=
    (hmono hu.le (show 2 * w ∈ Ici 0 from mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hw.le) hu2).trans
      (modulusInverse_scale_le hct hm hc hz hw (by norm_num))
  have hvw' := hmono hv.le hw.le hvw
  have h0τ : 0 < τ := (by positivity : 0 < (8 : ℝ) ^ d * (w / modulusInverse ω w) * modulusInverse ω v).trans_le hτ
  have hval : ω (modulusInverse ω u + modulusInverse ω v) ≤ u + τ := by
    have h := modulus_increment_bound hm hc hz hanti hρu.le
      (le_add_of_nonneg_right hρv.le) (by linarith : modulusInverse ω u + modulusInverse ω v ≤ 4 * modulusInverse ω w)
      (by positivity : 0 < 4 * modulusInverse ω w)
    have hdouble := modulus_doubling hanti hρw
    have hquad := modulus_doubling hanti (mul_pos (by norm_num : (0 : ℝ) < 2) hρw)
    rw [(modulusInverse_spec hct hm hc hz hw.le).2] at hdouble
    rw [show 2 * (2 * modulusInverse ω w) = 4 * modulusInverse ω w by ring] at hquad
    have he : ω (4 * modulusInverse ω w) ≤ (4 : ℝ) ^ d * w := by
      have hh := mul_le_mul_of_nonneg_left hdouble (by positivity : 0 ≤ (2 : ℝ) ^ d)
      have hh' := hquad.trans hh
      rw [← mul_assoc, ← mul_pow] at hh'
      norm_num only [show (2 : ℝ) * 2 = 4 by norm_num] at hh'
      exact hh'
    rw [(modulusInverse_spec hct hm hc hz hu.le).2,
      add_sub_cancel_left] at h
    have hp : (2 : ℝ) ^ d * (4 : ℝ) ^ d = (8 : ℝ) ^ d := by rw [← mul_pow]; norm_num
    have hr := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he
          (by positivity : 0 ≤ 4 * modulusInverse ω w))
        (by positivity : 0 ≤ (2 : ℝ) ^ d)) hρv.le
    have heq : (2 : ℝ) ^ d * ((4 : ℝ) ^ d * w / (4 * modulusInverse ω w)) * modulusInverse ω v =
        ((8 : ℝ) ^ d * (w / modulusInverse ω w) * modulusInverse ω v) / 4 := by
      field_simp
      rw [← hp]
    rw [heq] at hr
    linarith
  have hρ : modulusInverse ω u + modulusInverse ω v ≤ modulusInverse ω (u + τ) := by
    apply (hm.le_iff_le (show modulusInverse ω u + modulusInverse ω v ∈ Ici 0
      from add_nonneg hρu.le hρv.le) (modulusInverse_spec hct hm hc hz (by positivity : 0 ≤ u + τ)).1).mp
    rwa [(modulusInverse_spec hct hm hc hz (by positivity : 0 ≤ u + τ)).2]
  have hdep : min (t - (a - τ)) (b + τ - t) = u + τ := by
    dsimp [u]
    rw [← min_add_add_right]
    congr 1 <;> ring
  refine ⟨t, ht, by linarith, by linarith, ?_⟩
  rw [hdep]
  have htri := dist_triangle x y (F t)
  change dist y (F t) < modulusInverse ω u / 8 at hyt
  linarith

private lemma modulusInverse_apply {ω : ℝ → ℝ} (hct : ContinuousOn ω (Ici 0))
    (hm : StrictMonoOn ω (Ici 0)) (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0)
    {r : ℝ} (hr : 0 ≤ r) : modulusInverse ω (ω r) = r := by
  have hw : 0 ≤ ω r := by rw [← hz]; exact hm.monotoneOn (by simp) hr hr
  have h := modulusInverse_spec hct hm hc hz hw
  exact hm.injOn h.1 hr h.2

private lemma labelCell_expand_radius {d : ℕ} {ω : ℝ → ℝ} (hct : ContinuousOn ω (Ici 0))
    (hm : StrictMonoOn ω (Ici 0)) (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0)
    (hanti : AntitoneOn (fun r => ω r / r ^ d) (Ioi 0))
    (F : ℝ → EuclideanSpace ℝ (Fin d)) {a b w h τ : ℝ}
    (hw : 0 < w) (hh : 0 < h) (hhw : h ≤ modulusInverse ω w) (hwidth : b - a ≤ 3 * w)
    (hτ : (8 : ℝ) ^ d * (w / modulusInverse ω w) * h ≤ τ) :
    thickening (h / 8) (labelCell ω F a b) ⊆ labelCell ω F (a - τ) (b + τ) := by
  have hv := modulus_pos hm hz hh
  have hvw : ω h ≤ w := by
    have hm' := hm.monotoneOn hh.le (modulusInverse_spec hct hm hc hz hw.le).1 hhw
    rwa [(modulusInverse_spec hct hm hc hz hw.le).2] at hm'
  simpa only [modulusInverse_apply hct hm hc hz hh.le] using
    labelCell_expand hct hm hc hz hanti F hw hv hvw hwidth
      (by simpa only [modulusInverse_apply hct hm hc hz hh.le] using hτ)

private noncomputable def collarRadius (d : ℕ) (ω : ℝ → ℝ) (w : ℝ) : ℝ :=
  modulusInverse ω w / (8 : ℝ) ^ (d + 2)

private lemma collarRadius_pos {d : ℕ} {ω : ℝ → ℝ} (hct : ContinuousOn ω (Ici 0))
    (hm : StrictMonoOn ω (Ici 0)) (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0)
    {w : ℝ} (hw : 0 < w) : 0 < collarRadius d ω w := by
  dsimp [collarRadius]
  exact div_pos (modulusInverse_pos hct hm hc hz hw) (by positivity)

private lemma collarRadius_le {d : ℕ} {ω : ℝ → ℝ} (hct : ContinuousOn ω (Ici 0))
    (hm : StrictMonoOn ω (Ici 0)) (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0)
    {w : ℝ} (hw : 0 < w) : collarRadius d ω w ≤ modulusInverse ω w / 8 := by
  dsimp [collarRadius]
  apply div_le_div_of_nonneg_left (modulusInverse_spec hct hm hc hz hw.le).1 (by norm_num)
  calc
    (8 : ℝ) = 8 ^ (1 : ℕ) := by simp
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

private lemma labelCell_expand_collar {d : ℕ} {ω : ℝ → ℝ} (hct : ContinuousOn ω (Ici 0))
    (hm : StrictMonoOn ω (Ici 0)) (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0)
    (hanti : AntitoneOn (fun r => ω r / r ^ d) (Ioi 0))
    (F : ℝ → EuclideanSpace ℝ (Fin d)) {a b w v τ : ℝ}
    (hw : 0 < w) (hv : 0 < v) (hvw : v ≤ w) (hwidth : b - a ≤ 3 * w)
    (hτ : w * modulusInverse ω v / modulusInverse ω w / 8 ≤ τ) :
    thickening (collarRadius d ω v) (labelCell ω F a b) ⊆ labelCell ω F (a - τ) (b + τ) := by
  have hpw := modulusInverse_pos hct hm hc hz hw
  have hpv := modulusInverse_pos hct hm hc hz hv
  have hp := (modulusInverse_mono hct hm hc hz).monotoneOn hv.le hw.le hvw
  have hpow : (1 : ℝ) ≤ 8 ^ (d + 1) := one_le_pow₀ (by norm_num)
  have heq : collarRadius d ω v = (modulusInverse ω v / (8 : ℝ) ^ (d + 1)) / 8 := by
    dsimp [collarRadius]
    rw [show d + 2 = (d + 1) + 1 by omega, pow_succ]
    ring
  rw [heq]
  apply labelCell_expand_radius hct hm hc hz hanti F hw (by positivity)
    ((div_le_self hpv.le hpow).trans hp) hwidth
  convert hτ using 1
  rw [pow_succ]
  field_simp

private lemma count_integer_window (s : Finset ℤ) {T : ℝ} (hT : 0 ≤ T)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → (j - i : ℝ) ≤ T) : (s.card : ℝ) ≤ T + 1 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp only [Finset.card_empty, Nat.cast_zero]
    linarith
  let a := s.min' hs
  have ha : a ∈ s := s.min'_mem hs
  have hsub : s ⊆ Finset.Icc a (a + ⌊T⌋) := by
    intro j hj
    have haj : a ≤ j := s.min'_le j hj
    have h := hsep a ha j hj haj
    have h' : j - a ≤ ⌊T⌋ := Int.le_floor.mpr (by exact_mod_cast h)
    exact Finset.mem_Icc.mpr ⟨haj, by omega⟩
  have hcard := Finset.card_le_card hsub
  have hfloor : 0 ≤ ⌊T⌋ := Int.floor_nonneg.mpr hT
  have hcard' : (s.card : ℤ) ≤ ⌊T⌋ + 1 := by
    have hh := Int.card_Icc a (a + ⌊T⌋)
    rw [hh] at hcard
    have he : a + ⌊T⌋ + 1 - a = ⌊T⌋ + 1 := by ring
    rw [he] at hcard
    have hh' := Int.ofNat_le.mpr hcard
    rwa [Int.toNat_of_nonneg (by omega : 0 ≤ ⌊T⌋ + 1)] at hh'
  have hreal : (s.card : ℝ) ≤ (⌊T⌋ : ℝ) + 1 := by exact_mod_cast hcard'
  exact hreal.trans (add_le_add (Int.floor_le T) le_rfl)

private lemma sum_indicator_integer_window {X : Type*} (s : Finset ℤ) (A : ℤ → Set X) (x : X)
    {T : ℝ} (hT : 0 ≤ T)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → x ∈ A i → x ∈ A j → (j - i : ℝ) ≤ T) :
    (∑ i ∈ s, (A i).indicator (fun _ => (1 : ℝ≥0∞)) x) ≤ ENNReal.ofReal (T + 1) := by
  classical
  have hcard := count_integer_window (s.filter fun i => x ∈ A i) hT
    (by
      intro i hi j hj hij
      exact hsep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij
        (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
  have heq : (∑ i ∈ s, (A i).indicator (fun _ => (1 : ℝ≥0∞)) x) =
      ((s.filter fun i => x ∈ A i).card : ℝ≥0∞) := by
    simp only [indicator_apply, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [heq]
  exact_mod_cast ENNReal.ofReal_le_ofReal hcard

private noncomputable def gridCell {d : ℕ} (ω : ℝ → ℝ) (F : ℝ → EuclideanSpace ℝ (Fin d))
    (w : ℝ) (i : ℤ) := labelCell ω F ((i : ℝ) * w) ((i + 1 : ℝ) * w)

private noncomputable def gridEnvelope {d : ℕ} (ω : ℝ → ℝ) (F : ℝ → EuclideanSpace ℝ (Fin d))
    (w v : ℝ) (i j : ℤ) := labelCell ω F ((i : ℝ) * w - j * v) ((i + 1 : ℝ) * w + j * v)

private noncomputable def gridAnnulus {d : ℕ} (ω : ℝ → ℝ) (F : ℝ → EuclideanSpace ℝ (Fin d))
    (w v : ℝ) (i j : ℤ) := thickening (collarRadius d ω v) (gridEnvelope ω F w v i j) \
      gridEnvelope ω F w v i j

private lemma gridCell_disjoint {d : ℕ} {ω : ℝ → ℝ} (hct : ContinuousOn ω (Ici 0))
    (hm : StrictMonoOn ω (Ici 0)) (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0)
    {F : ℝ → EuclideanSpace ℝ (Fin d)}
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |s - t| ≤ ω (dist (F s) (F t)))
    {w : ℝ} (hw : 0 < w) : Pairwise (fun i j => Disjoint (gridCell ω F w i) (gridCell ω F w j)) := by
  intro i j hij
  wlog h : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (le_of_not_gt h) hij.symm)).symm
  apply labelCell_disjoint hct hm hc hz hF
  apply mul_le_mul_of_nonneg_right _ hw.le
  have h' : i + 1 ≤ j := h
  exact_mod_cast h'

private lemma gridAnnulus_wide {d : ℕ} {ω : ℝ → ℝ} (hct : ContinuousOn ω (Ici 0))
    (hm : StrictMonoOn ω (Ici 0)) (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0)
    (hanti : AntitoneOn (fun r => ω r / r ^ d) (Ioi 0))
    (F : ℝ → EuclideanSpace ℝ (Fin d)) {w v : ℝ} (hw : 0 < w) (hv : 0 < v)
    (hvw : v ≤ w) {i j : ℤ} (_hj0 : 0 ≤ j) (hjw : (j : ℝ) * v ≤ w) :
    gridAnnulus ω F w v i j ⊆ labelCell ω F (((i : ℝ) - 2) * w) (((i : ℝ) + 3) * w) := by
  have hρ := (modulusInverse_mono hct hm hc hz).monotoneOn hv.le hw.le hvw
  have hpw := modulusInverse_pos hct hm hc hz hw
  have hτ : w * modulusInverse ω v / modulusInverse ω w / 8 ≤ w / 8 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply (div_le_iff₀ hpw).mpr
    exact mul_le_mul_of_nonneg_left hρ hw.le
  have hex := labelCell_expand_collar hct hm hc hz hanti F hw hv hvw
    (a := (i : ℝ) * w - j * v) (b := (i + 1 : ℝ) * w + j * v) (by nlinarith) hτ
  intro x hx
  apply labelCell_mono hct hm hc hz F _ _ (hex hx.1) <;> nlinarith

private lemma gridAnnulus_separated_steps {d : ℕ} {ω : ℝ → ℝ} (hct : ContinuousOn ω (Ici 0))
    (hm : StrictMonoOn ω (Ici 0)) (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0)
    (hanti : AntitoneOn (fun r => ω r / r ^ d) (Ioi 0))
    (F : ℝ → EuclideanSpace ℝ (Fin d)) {w v : ℝ} (hw : 0 < w) (hv : 0 < v)
    (hvw : v ≤ w) {i j l : ℤ} (_hj0 : 0 ≤ j) (hjw : (j : ℝ) * v ≤ w)
    (hjl : w * modulusInverse ω v / modulusInverse ω w / 8 ≤ (l - j : ℝ) * v) :
    Disjoint (gridAnnulus ω F w v i j) (gridAnnulus ω F w v i l) := by
  have hex := labelCell_expand_collar hct hm hc hz hanti F hw hv hvw
    (a := (i : ℝ) * w - j * v) (b := (i + 1 : ℝ) * w + j * v) (by nlinarith) hjl
  apply disjoint_left.mpr
  intro x hx hy
  have hxe := hex hx.1
  have he : labelCell ω F ((i : ℝ) * w - j * v - (l - j : ℝ) * v)
      ((i + 1 : ℝ) * w + j * v + (l - j : ℝ) * v) = gridEnvelope ω F w v i l := by
    dsimp [gridEnvelope]
    congr 1 <;> ring
  exact hy.2 (he ▸ hxe)

private lemma count_integer_strips (s : Finset ℤ) {α β v : ℝ} (hv : 0 < v) (hwidth : β - α ≤ 2 * v) :
    (∑ j ∈ s, if (j : ℝ) * v ∈ Ioo α β then (1 : ℝ≥0∞) else 0) ≤ 3 := by
  have h := sum_indicator_integer_window s (fun j => {z : Unit | (j : ℝ) * v ∈ Ioo α β}) ()
    (T := 2) (by norm_num) (by
      intro i hi j hj hij hxi hxj
      change α < (i : ℝ) * v ∧ (i : ℝ) * v < β at hxi
      change α < (j : ℝ) * v ∧ (j : ℝ) * v < β at hxj
      exact le_of_lt ((mul_lt_mul_iff_left₀ hv).mp (show ((j : ℝ) - i) * v < 2 * v by nlinarith))
      )
  norm_num [indicator_apply] at h ⊢
  exact h

private lemma gridAnnulus_obstacle_strip {d : ℕ} {ω : ℝ → ℝ} (hct : ContinuousOn ω (Ici 0))
    (hm : StrictMonoOn ω (Ici 0)) (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0)
    {F : ℝ → EuclideanSpace ℝ (Fin d)}
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |s - t| ≤ ω (dist (F s) (F t)))
    {w v : ℝ} (_hw : 0 < w) (hv : 0 < v) {i j k : ℤ} (_hj0 : 0 ≤ j) (_hjw : (j : ℝ) * v ≤ w)
    (h : (gridAnnulus ω F w v i j ∩ gridCell ω F v k).Nonempty) :
    (j : ℝ) * v ∈ Ioo ((i : ℝ) * w - (k + 2 : ℝ) * v) ((i : ℝ) * w - k * v) ∨
    (j : ℝ) * v ∈ Ioo ((k - 1 : ℝ) * v - (i + 1 : ℝ) * w)
      ((k + 1 : ℝ) * v - (i + 1 : ℝ) * w) := by
  obtain ⟨x, hx, hxk⟩ := h
  have not_far_left : (i : ℝ) * w - j * v < (k + 2 : ℝ) * v := by
    by_contra hn
    have hgap : ((k + 1 : ℝ) * v) + v ≤ (i : ℝ) * w - j * v := by linarith
    have hd := labelCell_thickening_disjoint hct hm hc hz hF hv hgap
      (a := (k : ℝ) * v) (b' := (i + 1 : ℝ) * w + j * v)
    have hxm := (thickening_mono (collarRadius_le hct hm hc hz hv) _) hx.1
    have hxk' := self_subset_thickening
      (div_pos (modulusInverse_pos hct hm hc hz hv) (by norm_num : (0 : ℝ) < 8)) _ hxk
    exact disjoint_left.mp hd hxk' hxm
  have not_far_right : (k - 1 : ℝ) * v < (i + 1 : ℝ) * w + j * v := by
    by_contra hn
    have hgap : ((i + 1 : ℝ) * w + j * v) + v ≤ (k : ℝ) * v := by linarith
    have hd := labelCell_thickening_disjoint hct hm hc hz hF hv hgap
      (a := (i : ℝ) * w - j * v) (b' := (k + 1 : ℝ) * v)
    have hxm := (thickening_mono (collarRadius_le hct hm hc hz hv) _) hx.1
    have hxk' := self_subset_thickening
      (div_pos (modulusInverse_pos hct hm hc hz hv) (by norm_num : (0 : ℝ) < 8)) _ hxk
    exact disjoint_left.mp hd hxm hxk'
  have not_inside : (k : ℝ) * v < (i : ℝ) * w - j * v ∨
      (i + 1 : ℝ) * w + j * v < (k + 1 : ℝ) * v := by
    by_contra hn
    push Not at hn
    exact hx.2 (labelCell_mono hct hm hc hz F hn.1 hn.2 hxk)
  rcases not_inside with hl | hr
  · left
    exact ⟨by linarith, by linarith⟩
  · right
    exact ⟨by linarith, by linarith⟩

open Classical in
private lemma gridAnnulus_obstacle_count_steps {d : ℕ} {ω : ℝ → ℝ} (hct : ContinuousOn ω (Ici 0))
    (hm : StrictMonoOn ω (Ici 0)) (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0)
    {F : ℝ → EuclideanSpace ℝ (Fin d)}
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |s - t| ≤ ω (dist (F s) (F t)))
    {w v : ℝ} (hw : 0 < w) (hv : 0 < v) (s : Finset ℤ) {i k : ℤ}
    (hs : ∀ j ∈ s, 0 ≤ j ∧ (j : ℝ) * v ≤ w) :
    (∑ j ∈ s, if (gridAnnulus ω F w v i j ∩ gridCell ω F v k).Nonempty
      then (1 : ℝ≥0∞) else 0) ≤ 6 := by
  have h1 := count_integer_strips s hv (α := (i : ℝ) * w - (k + 2 : ℝ) * v)
    (β := (i : ℝ) * w - k * v) (by linarith)
  have h2 := count_integer_strips s hv (α := (k - 1 : ℝ) * v - (i + 1 : ℝ) * w)
    (β := (k + 1 : ℝ) * v - (i + 1 : ℝ) * w) (by linarith)
  calc
    _ ≤ (∑ j ∈ s, if (j : ℝ) * v ∈ Ioo ((i : ℝ) * w - (k + 2 : ℝ) * v) ((i : ℝ) * w - k * v)
        then (1 : ℝ≥0∞) else 0) +
        (∑ j ∈ s, if (j : ℝ) * v ∈ Ioo ((k - 1 : ℝ) * v - (i + 1 : ℝ) * w)
          ((k + 1 : ℝ) * v - (i + 1 : ℝ) * w) then (1 : ℝ≥0∞) else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j hj
      by_cases h : (gridAnnulus ω F w v i j ∩ gridCell ω F v k).Nonempty
      · rcases gridAnnulus_obstacle_strip hct hm hc hz hF hw hv (hs j hj).1 (hs j hj).2 h with h1 | h2
        · simp [h, h1]
        · simp [h, h2]
      · simp [h]
    _ ≤ 3 + 3 := add_le_add h1 h2
    _ = 6 := by norm_num

open Classical in
private lemma gridAnnulus_obstacle_count {d : ℕ} {ω : ℝ → ℝ} (hct : ContinuousOn ω (Ici 0))
    (hm : StrictMonoOn ω (Ici 0)) (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0)
    (hanti : AntitoneOn (fun r => ω r / r ^ d) (Ioi 0))
    {F : ℝ → EuclideanSpace ℝ (Fin d)}
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |s - t| ≤ ω (dist (F s) (F t)))
    {w v : ℝ} (hw : 0 < w) (hv : 0 < v) (hvw : v ≤ w) (s t : Finset ℤ) {k : ℤ}
    (ht : ∀ j ∈ t, 0 ≤ j ∧ (j : ℝ) * v ≤ w) :
    (∑ i ∈ s, ∑ j ∈ t, if (gridAnnulus ω F w v i j ∩ gridCell ω F v k).Nonempty
      then (1 : ℝ≥0∞) else 0) ≤ 36 := by
  let U := s.filter (fun i => ∃ j ∈ t, (gridAnnulus ω F w v i j ∩ gridCell ω F v k).Nonempty)
  have hcard : (U.card : ℝ) ≤ 6 := by
    apply (count_integer_window U (T := 5) (by norm_num) _).trans (by norm_num)
    intro i hi i' hi' hii'
    obtain ⟨j, hj, x, hx, hxk⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨j', hj', y, hy, hyk⟩ := (Finset.mem_filter.mp hi').2
    have hxw := gridAnnulus_wide hct hm hc hz hanti F hw hv hvw (ht j hj).1 (ht j hj).2 hx
    have hyw := gridAnnulus_wide hct hm hc hz hanti F hw hv hvw (ht j' hj').1 (ht j' hj').2 hy
    have hleft : (k : ℝ) * v < (i + 3 : ℝ) * w := by
      by_contra hn
      exact disjoint_left.mp (labelCell_disjoint hct hm hc hz hF (le_of_not_gt hn)) hxw hxk
    have hright : (i' - 2 : ℝ) * w < (k + 1 : ℝ) * v := by
      by_contra hn
      exact disjoint_left.mp (labelCell_disjoint hct hm hc hz hF (le_of_not_gt hn)) hyk hyw
    have hdiff : (i' - i : ℝ) < 6 := by
      apply (mul_lt_mul_iff_left₀ hw).mp
      nlinarith
    have hdint : i' - i < 6 := by exact_mod_cast hdiff
    have hdint' : i' - i ≤ 5 := by omega
    exact_mod_cast hdint'
  calc
    _ = ∑ i ∈ U, ∑ j ∈ t, if (gridAnnulus ω F w v i j ∩ gridCell ω F v k).Nonempty
        then (1 : ℝ≥0∞) else 0 := by
      apply Eq.symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i hi hni
      simp only [Finset.mem_filter, hi, true_and, not_exists, not_and] at hni
      apply Finset.sum_eq_zero
      intro j hj
      simp [hni j hj]
    _ ≤ ∑ _i ∈ U, (6 : ℝ≥0∞) := Finset.sum_le_sum (fun i hi =>
      gridAnnulus_obstacle_count_steps hct hm hc hz hF hw hv t ht)
    _ ≤ 36 := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hh : (U.card : ℝ≥0∞) ≤ 6 := by exact_mod_cast hcard
      calc
        _ ≤ (6 : ℝ≥0∞) * 6 := mul_le_mul hh le_rfl (by positivity) (by positivity)
        _ = _ := by norm_num

private lemma modulusInverse_ratio {ω : ℝ → ℝ} (hct : ContinuousOn ω (Ici 0))
    (hm : StrictMonoOn ω (Ici 0)) (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0)
    {v w : ℝ} (hv : 0 < v) (hw : 0 < w) (hvw : v ≤ w) :
    modulusInverse ω w * v ≤ w * modulusInverse ω v := by
  have hpv := modulusInverse_pos hct hm hc hz hv
  have hpw := modulusInverse_pos hct hm hc hz hw
  have h := modulus_slope_zero hc hz hpv ((modulusInverse_mono hct hm hc hz).monotoneOn hv.le hw.le hvw)
  rw [(modulusInverse_spec hct hm hc hz hv.le).2, (modulusInverse_spec hct hm hc hz hw.le).2] at h
  have h' := (div_le_div_iff₀ hpv hpw).mp h
  nlinarith

private lemma gridAnnulus_overlap_steps {d : ℕ} {ω : ℝ → ℝ} (hct : ContinuousOn ω (Ici 0))
    (hm : StrictMonoOn ω (Ici 0)) (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0)
    (hanti : AntitoneOn (fun r => ω r / r ^ d) (Ioi 0))
    (F : ℝ → EuclideanSpace ℝ (Fin d)) {w v : ℝ} (hw : 0 < w) (hv : 0 < v)
    (hvw : v ≤ w) (t : Finset ℤ) (ht : ∀ j ∈ t, 0 ≤ j ∧ (j : ℝ) * v ≤ w)
    (i : ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    (∑ j ∈ t, (gridAnnulus ω F w v i j).indicator (fun _ => (1 : ℝ≥0∞)) x) ≤
      ENNReal.ofReal (2 * (w * modulusInverse ω v / (modulusInverse ω w * v))) := by
  let Q := w * modulusInverse ω v / (modulusInverse ω w * v)
  have hpw := modulusInverse_pos hct hm hc hz hw
  have hpv := modulusInverse_pos hct hm hc hz hv
  have hQ : 1 ≤ Q := by
    apply (le_div_iff₀ (mul_pos hpw hv)).mpr
    simpa only [one_mul] using modulusInverse_ratio hct hm hc hz hv hw hvw
  have hcard := sum_indicator_integer_window t (gridAnnulus ω F w v i) x
    (T := Q) (by linarith) (by
      intro j hj l hl hjl hxj hxl
      by_contra hn
      have hgt : Q < (l - j : ℝ) := lt_of_not_ge hn
      have hτ : w * modulusInverse ω v / modulusInverse ω w / 8 ≤ (l - j : ℝ) * v := by
        have heq : w * modulusInverse ω v / modulusInverse ω w = Q * v := by
          dsimp [Q]
          field_simp
        rw [heq]
        nlinarith
      exact disjoint_left.mp (gridAnnulus_separated_steps hct hm hc hz hanti F hw hv hvw
        (ht j hj).1 (ht j hj).2 hτ) hxj hxl)
  exact hcard.trans (ENNReal.ofReal_le_ofReal (by dsimp [Q] at *; linarith))

private lemma gridAnnulus_overlap {d : ℕ} {ω : ℝ → ℝ} (hct : ContinuousOn ω (Ici 0))
    (hm : StrictMonoOn ω (Ici 0)) (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0)
    (hanti : AntitoneOn (fun r => ω r / r ^ d) (Ioi 0))
    {F : ℝ → EuclideanSpace ℝ (Fin d)}
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |s - t| ≤ ω (dist (F s) (F t)))
    {w v : ℝ} (hw : 0 < w) (hv : 0 < v) (hvw : v ≤ w) (s t : Finset ℤ)
    (ht : ∀ j ∈ t, 0 ≤ j ∧ (j : ℝ) * v ≤ w) (x : EuclideanSpace ℝ (Fin d)) :
    (∑ i ∈ s, ∑ j ∈ t, (gridAnnulus ω F w v i j).indicator (fun _ => (1 : ℝ≥0∞)) x) ≤
      ENNReal.ofReal (12 * (w * modulusInverse ω v / (modulusInverse ω w * v))) := by
  classical
  let U := s.filter (fun i => ∃ j ∈ t, x ∈ gridAnnulus ω F w v i j)
  have hcard : (U.card : ℝ) ≤ 6 := by
    apply (count_integer_window U (T := 5) (by norm_num) _).trans (by norm_num)
    intro i hi l hl hil
    obtain ⟨j, hj, hxj⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨k, hk, hxk⟩ := (Finset.mem_filter.mp hl).2
    have hxi := gridAnnulus_wide hct hm hc hz hanti F hw hv hvw (ht j hj).1 (ht j hj).2 hxj
    have hxl := gridAnnulus_wide hct hm hc hz hanti F hw hv hvw (ht k hk).1 (ht k hk).2 hxk
    have hlt : (l - i : ℝ) < 5 := by
      by_contra hn
      have hg : (i + 3 : ℝ) * w ≤ (l - 2 : ℝ) * w := by nlinarith
      exact disjoint_left.mp (labelCell_disjoint hct hm hc hz hF hg) hxi hxl
    exact hlt.le
  let Q := w * modulusInverse ω v / (modulusInverse ω w * v)
  have hQ : 0 ≤ Q := by
    have h1 := modulusInverse_pos hct hm hc hz hw
    have h2 := modulusInverse_pos hct hm hc hz hv
    dsimp [Q]
    positivity
  calc
    _ = ∑ i ∈ U, ∑ j ∈ t, (gridAnnulus ω F w v i j).indicator (fun _ => (1 : ℝ≥0∞)) x := by
      apply Eq.symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i hi hni
      simp only [Finset.mem_filter, hi, true_and, not_exists, not_and] at hni
      apply Finset.sum_eq_zero
      intro j hj
      exact indicator_of_notMem (hni j hj) _
    _ ≤ ∑ i ∈ U, ENNReal.ofReal (2 * Q) := Finset.sum_le_sum (fun i hi =>
      gridAnnulus_overlap_steps hct hm hc hz hanti F hw hv hvw t ht i x)
    _ ≤ ENNReal.ofReal (12 * Q) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hcard' : (U.card : ℝ≥0∞) ≤ 6 := by exact_mod_cast hcard
      calc
        _ ≤ 6 * ENNReal.ofReal (2 * Q) := mul_le_mul hcard' le_rfl (by positivity) (by positivity)
        _ = _ := by rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6)]; congr 1; ring

private lemma grid_thickening_overlap {d : ℕ} {ω : ℝ → ℝ} (hct : ContinuousOn ω (Ici 0))
    (hm : StrictMonoOn ω (Ici 0)) (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0)
    {F : ℝ → EuclideanSpace ℝ (Fin d)}
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |s - t| ≤ ω (dist (F s) (F t)))
    {w : ℝ} (hw : 0 < w) (s : Finset ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    (∑ i ∈ s, (thickening (collarRadius d ω w) (gridCell ω F w i)).indicator
      (fun _ => (1 : ℝ≥0∞)) x) ≤ 3 := by
  have h := sum_indicator_integer_window s (fun i => thickening (collarRadius d ω w) (gridCell ω F w i)) x
    (T := 2) (by norm_num) (by
      intro i hi j hj hij hxi hxj
      by_contra hn
      have hg : ((i + 1 : ℝ) * w) + w ≤ (j : ℝ) * w := by nlinarith
      have hd := labelCell_thickening_disjoint hct hm hc hz hF hw hg
        (a := (i : ℝ) * w) (b' := (j + 1 : ℝ) * w)
      exact disjoint_left.mp hd ((thickening_mono (collarRadius_le hct hm hc hz hw) _) hxi)
        ((thickening_mono (collarRadius_le hct hm hc hz hw) _) hxj))
  norm_num at h ⊢
  exact h

private lemma grids_in_parent {d : ℕ} {ω : ℝ → ℝ} (hct : ContinuousOn ω (Ici 0))
    (hm : StrictMonoOn ω (Ici 0)) (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0)
    (F : ℝ → EuclideanSpace ℝ (Fin d)) {a b w : ℝ} (_hw : 0 < w) {i : ℤ}
    (ha : a ≤ (i : ℝ) * w) (hb : (i + 1 : ℝ) * w ≤ b) :
    gridCell ω F w i ⊆ labelCell ω F a b :=
  labelCell_mono hct hm hc hz F ha hb

private lemma annuli_in_parent {d : ℕ} {ω : ℝ → ℝ} (hct : ContinuousOn ω (Ici 0))
    (hm : StrictMonoOn ω (Ici 0)) (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0)
    (hanti : AntitoneOn (fun r => ω r / r ^ d) (Ioi 0))
    (F : ℝ → EuclideanSpace ℝ (Fin d)) {a b w v : ℝ}
    (hw : 0 < w) (hv : 0 < v) (hvw : v ≤ w) {i j : ℤ}
    (ha : a + 2 * w ≤ (i : ℝ) * w) (hb : (i + 3 : ℝ) * w ≤ b)
    (hj0 : 0 ≤ j) (hjw : (j : ℝ) * v ≤ w) :
    gridAnnulus ω F w v i j ⊆ labelCell ω F a b := by
  apply (gridAnnulus_wide hct hm hc hz hanti F hw hv hvw hj0 hjw).trans
  apply labelCell_mono hct hm hc hz F <;> linarith

private lemma annuli_interior_obstacle {d : ℕ} {ω : ℝ → ℝ} (hct : ContinuousOn ω (Ici 0))
    (hm : StrictMonoOn ω (Ici 0)) (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0)
    {F : ℝ → EuclideanSpace ℝ (Fin d)}
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |s - t| ≤ ω (dist (F s) (F t)))
    {a b w v : ℝ} (hw : 0 < w) (hv : 0 < v) (hvw : 4 * v ≤ w) {i j k : ℤ}
    (ha : a + 2 * w ≤ (i : ℝ) * w) (hb : (i + 3 : ℝ) * w ≤ b)
    (hj0 : 0 ≤ j) (hjw : (j : ℝ) * v ≤ w)
    (h : (gridAnnulus ω F w v i j ∩ gridCell ω F v k).Nonempty) :
    a + 2 * v ≤ (k : ℝ) * v ∧ (k + 3 : ℝ) * v ≤ b := by
  have hjr : (0 : ℝ) ≤ j := by exact_mod_cast hj0
  have hjv : 0 ≤ (j : ℝ) * v := mul_nonneg hjr hv.le
  rcases gridAnnulus_obstacle_strip hct hm hc hz hF hw hv hj0 hjw h with hl | hr
  · rcases hl with ⟨hl, hr⟩
    constructor <;> nlinarith
  · rcases hr with ⟨hl, hr⟩
    constructor <;> nlinarith

private noncomputable def interiorGrid (a b w : ℝ) : Finset ℤ :=
  Finset.Icc (⌈a / w⌉ + 2) (⌊b / w⌋ - 3)

private lemma interiorGrid_mem {a b w : ℝ} (hw : 0 < w) {i : ℤ} :
    i ∈ interiorGrid a b w ↔ a + 2 * w ≤ (i : ℝ) * w ∧ (i + 3 : ℝ) * w ≤ b := by
  rw [interiorGrid, Finset.mem_Icc]
  constructor
  · rintro ⟨ha, hb⟩
    have ha' : a / w ≤ (i : ℝ) - 2 := by
      have hh : ⌈a / w⌉ ≤ i - 2 := by omega
      exact_mod_cast Int.ceil_le.mp hh
    have hb' : (i : ℝ) + 3 ≤ b / w := by
      have hh : i + 3 ≤ ⌊b / w⌋ := by omega
      exact_mod_cast Int.le_floor.mp hh
    constructor
    · have h := (div_le_iff₀ hw).mp ha'
      nlinarith
    · have h := (le_div_iff₀ hw).mp hb'
      nlinarith
  · rintro ⟨ha, hb⟩
    have ha' : a / w ≤ ((i - 2 : ℤ) : ℝ) := by
      apply (div_le_iff₀ hw).mpr
      push_cast
      nlinarith
    have hb' : ((i + 3 : ℤ) : ℝ) ≤ b / w := by
      apply (le_div_iff₀ hw).mpr
      push_cast
      nlinarith
    have h1 := Int.ceil_le.mpr ha'
    have h2 := Int.le_floor.mpr hb'
    constructor <;> omega

private lemma interiorGrid_nonempty {a b w : ℝ} (hw : 0 < w) (hwidth : 8 * w ≤ b - a) :
    (interiorGrid a b w).Nonempty := by
  rw [interiorGrid, Finset.nonempty_Icc]
  have hc := Int.ceil_lt_add_one (a / w)
  have hf := Int.sub_one_lt_floor (b / w)
  have hdiff : a / w + 8 ≤ b / w := by
    apply (le_div_iff₀ hw).mpr
    rw [add_mul, div_mul_cancel₀ _ hw.ne']
    linarith
  have h : (⌈a / w⌉ : ℝ) + 2 ≤ (⌊b / w⌋ : ℝ) - 3 := by linarith
  exact_mod_cast h

private lemma grid_cell_volume_positive {d : ℕ} {ω : ℝ → ℝ} (hct : ContinuousOn ω (Ici 0))
    (hm : StrictMonoOn ω (Ici 0)) (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0)
    (F : ℝ → EuclideanSpace ℝ (Fin d)) {w : ℝ} (hw : 0 < w) {i : ℤ}
    (hi0 : 0 ≤ (i : ℝ) * w) (hi1 : (i + 1 : ℝ) * w ≤ 1) :
    0 < volume (gridCell ω F w i) := by
  have hp : 0 < modulusInverse ω (w / 2) / 8 := by
    exact div_pos (modulusInverse_pos hct hm hc hz (half_pos hw)) (by norm_num)
  have ht : (i : ℝ) * w + w / 2 ∈ Icc (0 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  have hball := labelCell_contains_ball ω F ht (a := (i : ℝ) * w) (b := (i + 1 : ℝ) * w)
    (by linarith) (by nlinarith)
  have he : min ((i : ℝ) * w + w / 2 - (i : ℝ) * w)
      ((i + 1 : ℝ) * w - ((i : ℝ) * w + w / 2)) = w / 2 := by
    ring_nf
    simp
  rw [he] at hball
  exact (measure_ball_pos volume _ hp).trans_le (measure_mono hball)

private lemma grid_child_volume {d : ℕ} {ω : ℝ → ℝ} (hct : ContinuousOn ω (Ici 0))
    (hm : StrictMonoOn ω (Ici 0)) (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0)
    {F : ℝ → EuclideanSpace ℝ (Fin d)}
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |s - t| ≤ ω (dist (F s) (F t)))
    {w v : ℝ} (hv : 0 < v) {B : ℕ} (_hB : 0 < B) (hwv : w = B * v) (i : ℤ)
    (hfin : Bornology.IsBounded (F '' Icc 0 1)) {e : ℝ}
    (he : ∀ j ∈ Finset.Ico (i * B) ((i + 1) * B), e ≤
      (volume (gridCell ω F v j)).toReal) :
    (volume (gridCell ω F w i \ ⋃ j ∈ Finset.Ico (i * B) ((i + 1) * B), gridCell ω F v j)).toReal ≤
      (volume (gridCell ω F w i)).toReal - B * e := by
  let s := Finset.Ico (i * B) ((i + 1) * B)
  let U := ⋃ j ∈ s, gridCell ω F v j
  have hsub : U ⊆ gridCell ω F w i := by
    rintro x hx
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
    have hj' := Finset.mem_Ico.mp hj
    have h1 : (i : ℝ) * B ≤ j := by exact_mod_cast hj'.1
    have h2 : (j : ℝ) + 1 ≤ (i + 1 : ℝ) * B := by
      exact_mod_cast (Int.add_one_le_iff.mpr hj'.2)
    apply grids_in_parent hct hm hc hz F hv _ _ hxj <;> rw [hwv] <;> nlinarith
  have hme : MeasurableSet U := s.measurableSet_biUnion (fun j hj => (labelCell_open ω F _ _).measurableSet)
  have hfinite : volume (gridCell ω F w i) ≠ ∞ :=
    (labelCell_bounded hct hm hc hz hfin _ _).measure_lt_top.ne
  have huf : volume U ≠ ∞ := ne_top_of_le_ne_top hfinite (measure_mono hsub)
  have hsum : volume U = ∑ j ∈ s, volume (gridCell ω F v j) := by
    apply measure_biUnion_finset
    · exact (gridCell_disjoint hct hm hc hz hF hv).set_pairwise _
    · intro j hj
      exact (labelCell_open ω F _ _).measurableSet
  have hsumr : (volume U).toReal = ∑ j ∈ s, (volume (gridCell ω F v j)).toReal := by
    rw [hsum, ENNReal.toReal_sum]
    intro j hj
    exact (labelCell_bounded hct hm hc hz hfin _ _).measure_lt_top.ne
  have hcS : s.card = B := by
    dsimp [s]
    rw [Int.card_Ico]
    have hh : (i + 1) * (B : ℤ) - i * B = B := by ring
    rw [hh, Int.toNat_natCast]
  have he' : B * e ≤ (volume U).toReal := by
    rw [hsumr]
    have h := Finset.sum_le_sum (s := s) he
    simpa only [Finset.sum_const, nsmul_eq_mul, hcS] using h
  rw [measure_sdiff hsub hme.nullMeasurableSet huf, ENNReal.toReal_sub_of_le (measure_mono hsub) hfinite]
  linarith

private noncomputable def realEnergy (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (relaxedEnergy d S).toReal

private lemma realEnergy_nonneg {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) : 0 ≤ realEnergy d S :=
  ENNReal.toReal_nonneg

private lemma realEnergy_mono {d : ℕ} {S T : Set (EuclideanSpace ℝ (Fin d))}
    (hb : Bornology.IsBounded T) (h : S ⊆ T) : realEnergy d S ≤ realEnergy d T :=
  ENNReal.toReal_mono (relaxedEnergy_finite hb).ne (relaxedEnergy_mono h)

private lemma realEnergy_excision {d : ℕ} {S T : Set (EuclideanSpace ℝ (Fin d))}
    (hS : Bornology.IsBounded S) (hT : Bornology.IsBounded T) {r : ℝ} (hr : 0 < r) :
    r * realEnergy d S ≤ (volume (thickening r S \ (S ∪ T))).toReal + r * realEnergy d T := by
  have hf : volume (thickening r S \ (S ∪ T)) ≠ ∞ :=
    (hS.thickening.subset sdiff_subset).measure_lt_top.ne
  have h := ENNReal.toReal_mono (show volume (thickening r S \ (S ∪ T)) +
      ENNReal.ofReal r * relaxedEnergy d T ≠ ∞ by
        exact ENNReal.add_ne_top.mpr ⟨hf, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (relaxedEnergy_finite hT).ne⟩)
    (relaxedEnergy_excision hS hr (T := T))
  rw [ENNReal.toReal_add hf (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (relaxedEnergy_finite hT).ne)] at h
  simpa only [realEnergy, ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.le] using h

open Classical in
private lemma averaged_excision_real {d : ℕ} {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (E : ι → Set (EuclideanSpace ℝ (Fin d))) (A : κ → Set (EuclideanSpace ℝ (Fin d)))
    (G : Set (EuclideanSpace ℝ (Fin d))) {r K C : ℝ} (hr : 0 < r) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hG : Bornology.IsBounded G) (hE : ∀ i ∈ s, Bornology.IsBounded (E i))
    (hA : ∀ j ∈ t, Bornology.IsBounded (A j))
    (hmE : ∀ i ∈ s, MeasurableSet (E i)) (hmA : ∀ j ∈ t, MeasurableSet (A j))
    (hsub : ∀ i ∈ s, thickening r (E i) \ E i ⊆ G)
    (hover : ∀ x, (∑ i ∈ s, (thickening r (E i) \ E i).indicator (fun _ => (1 : ℝ≥0∞)) x) ≤ ENNReal.ofReal K)
    (hob : ∀ j ∈ t, (∑ i ∈ s, if ((thickening r (E i) \ E i) ∩ A j).Nonempty
      then (1 : ℝ≥0∞) else 0) ≤ ENNReal.ofReal C) :
    r * (∑ i ∈ s, realEnergy d (E i)) ≤
      K * (volume (G \ ⋃ j ∈ t, A j)).toReal + C * r * ∑ j ∈ t, realEnergy d (A j) := by
  have hh := averaged_excision s t E A G hr hE hmE hmA hsub hover hob
  have hsum : (∑ j ∈ t, relaxedEnergy d (A j)) ≠ ∞ := by
    exact ENNReal.sum_ne_top.mpr (fun j hj => (relaxedEnergy_finite (hA j hj)).ne)
  have hvol : volume (G \ ⋃ j ∈ t, A j) ≠ ∞ := (hG.subset sdiff_subset).measure_lt_top.ne
  have hf1 : ENNReal.ofReal K * volume (G \ ⋃ j ∈ t, A j) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol
  have hf2 : ENNReal.ofReal C * ENNReal.ofReal r * ∑ j ∈ t, relaxedEnergy d (A j) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hsum
  have hh' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩) hh
  rw [ENNReal.toReal_add hf1 hf2] at hh'
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal hK,
    ENNReal.toReal_ofReal hC] at hh'
  rw [ENNReal.toReal_sum (fun i hi => (relaxedEnergy_finite (hE i hi)).ne),
    ENNReal.toReal_sum (fun j hj => (relaxedEnergy_finite (hA j hj)).ne)] at hh'
  exact hh'

private lemma finite_overlap_measure_real {d : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → Set (EuclideanSpace ℝ (Fin d))) (T : Set (EuclideanSpace ℝ (Fin d)))
    {M : ℝ} (hM : 0 ≤ M) (hT : Bornology.IsBounded T)
    (hm : ∀ i ∈ s, MeasurableSet (A i)) (hsub : ∀ i ∈ s, A i ⊆ T)
    (hcount : ∀ x, (∑ i ∈ s, (A i).indicator (fun _ => (1 : ℝ≥0∞)) x) ≤ ENNReal.ofReal M) :
    (∑ i ∈ s, (volume (A i)).toReal) ≤ M * (volume T).toReal := by
  have hh := finite_overlap_measure_le volume s A T (ENNReal.ofReal M) hm hsub hcount
  have hh' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT.measure_lt_top.ne) hh
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM,
    ENNReal.toReal_sum (fun i hi => (hT.subset (hsub i hi)).measure_lt_top.ne)] at hh'
  exact hh'

private lemma grid_pair_estimate {d : ℕ} {ω : ℝ → ℝ} (hct : ContinuousOn ω (Ici 0))
    (hm : StrictMonoOn ω (Ici 0)) (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0)
    (hanti : AntitoneOn (fun r => ω r / r ^ d) (Ioi 0))
    {F : ℝ → EuclideanSpace ℝ (Fin d)}
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |s - t| ≤ ω (dist (F s) (F t)))
    (hfin : Bornology.IsBounded (F '' Icc 0 1)) {a b w v : ℝ}
    (hw : 0 < w) (hv : 0 < v) (hvw : 4 * v ≤ w) {B : ℕ} (hB : 0 < B) (hwv : w = B * v)
    (t : Finset ℤ) :
    collarRadius d ω w * (∑ i ∈ interiorGrid a b w, realEnergy d (gridCell ω F w i)) ≤
      12 * (volume (labelCell ω F a b \ ⋃ j ∈ t, gridCell ω F v j)).toReal +
      36 * (v / w) * (collarRadius d ω w / collarRadius d ω v) *
        (collarRadius d ω v * ∑ j ∈ interiorGrid a b v, realEnergy d (gridCell ω F v j)) := by
  let s := interiorGrid a b w
  let J := Finset.Ico (0 : ℤ) (B : ℤ)
  have hJ : ∀ j ∈ J, 0 ≤ j ∧ (j : ℝ) * v ≤ w := by
    intro j hj
    have hj' := Finset.mem_Ico.mp hj
    refine ⟨hj'.1, ?_⟩
    rw [hwv]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj'.2.le) hv.le
  have hJcard : J.card = B := by simp [J, Int.card_Ico]
  let D := fun ij : ℤ × ℤ => gridAnnulus ω F w v ij.1 ij.2
  let E := fun ij : ℤ × ℤ => gridEnvelope ω F w v ij.1 ij.2
  let ti := t ∩ interiorGrid a b v
  let G := labelCell ω F a b
  have hvm : v ≤ w := by linarith
  have hsub : ∀ ij ∈ s ×ˢ J, D ij ⊆ G := by
    rintro ⟨i,j⟩ hij
    have hi := (interiorGrid_mem hw).mp (Finset.mem_product.mp hij).1
    have hj := hJ j (Finset.mem_product.mp hij).2
    exact annuli_in_parent hct hm hc hz hanti F hw hv hvm hi.1 hi.2 hj.1 hj.2
  have hU : G \ ⋃ j ∈ ti, gridCell ω F v j ⊇
      G \ ⋃ j ∈ t, gridCell ω F v j := by
    exact sdiff_subset_sdiff (subset_refl _)
      (iUnion₂_mono' (fun j hj => ⟨j, (Finset.mem_inter.mp hj).1, subset_refl _⟩))
  let G' := ⋃ ij ∈ s ×ˢ J, D ij
  have hgsub : G' ⊆ G := iUnion₂_subset hsub
  have hgeq : G' \ ⋃ j ∈ ti, gridCell ω F v j = G' \ ⋃ j ∈ t, gridCell ω F v j := by
    ext x
    simp only [Set.mem_sdiff, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hx, hn⟩
      refine ⟨hx, ?_⟩
      rintro ⟨k, hk, hxk⟩
      obtain ⟨⟨i,j⟩, hij, hxd⟩ := mem_iUnion₂.mp hx
      have hi := (interiorGrid_mem hw).mp (Finset.mem_product.mp hij).1
      have hj := hJ j (Finset.mem_product.mp hij).2
      have hki := annuli_interior_obstacle hct hm hc hz hF hw hv hvw hi.1 hi.2 hj.1 hj.2 ⟨x,hxd,hxk⟩
      exact hn ⟨k, Finset.mem_inter.mpr ⟨hk, (interiorGrid_mem hv).mpr hki⟩, hxk⟩
    · rintro ⟨hx, hn⟩
      refine ⟨hx, ?_⟩
      rintro ⟨k, hk, hxk⟩
      exact hn ⟨k, (Finset.mem_inter.mp hk).1, hxk⟩
  let Q := w * modulusInverse ω v / (modulusInverse ω w * v)
  have hpw := modulusInverse_pos hct hm hc hz hw
  have hpv := modulusInverse_pos hct hm hc hz hv
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hR := collarRadius_pos (d := d) hct hm hc hz hv
  have hh := averaged_excision_real (s ×ˢ J) ti E (gridCell ω F v) G' hR
    (K := 12 * Q) (C := 36) (by positivity) (by norm_num)
    ((labelCell_bounded hct hm hc hz hfin a b).subset hgsub)
    (fun ij hij => labelCell_bounded hct hm hc hz hfin _ _)
    (fun j hj => labelCell_bounded hct hm hc hz hfin _ _)
    (fun ij hij => (labelCell_open ω F _ _).measurableSet)
    (fun j hj => (labelCell_open ω F _ _).measurableSet)
    (fun ij hij x hx => mem_iUnion₂.mpr ⟨ij,hij,hx⟩)
    (by intro x; rw [Finset.sum_product]; exact gridAnnulus_overlap hct hm hc hz hanti hF hw hv hvm s J hJ x)
    (by
      intro k hk
      rw [Finset.sum_product]
      norm_num only [ENNReal.ofReal_ofNat]
      exact gridAnnulus_obstacle_count hct hm hc hz hanti hF hw hv hvm s J hJ)
  have hleft : B * ∑ i ∈ s, realEnergy d (gridCell ω F w i) ≤
      ∑ ij ∈ s ×ˢ J, realEnergy d (E ij) := by
    rw [Finset.sum_product, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have h := Finset.sum_le_sum (s := J) (f := fun _ => realEnergy d (gridCell ω F w i))
      (g := fun j => realEnergy d (E (i,j))) (by
        intro j hj
        have hjr : (0 : ℝ) ≤ j := by exact_mod_cast (hJ j hj).1
        apply realEnergy_mono (labelCell_bounded hct hm hc hz hfin _ _)
        apply labelCell_mono hct hm hc hz F
        · exact sub_le_self _ (mul_nonneg hjr hv.le)
        · exact le_add_of_nonneg_right (mul_nonneg hjr hv.le))
    simpa only [Finset.sum_const, nsmul_eq_mul, hJcard, mul_comm] using h
  have hvbound : (volume (G' \ ⋃ j ∈ ti, gridCell ω F v j)).toReal ≤
      (volume (G \ ⋃ j ∈ t, gridCell ω F v j)).toReal := by
    rw [hgeq]
    exact ENNReal.toReal_mono ((labelCell_bounded hct hm hc hz hfin a b).subset sdiff_subset).measure_lt_top.ne
      (measure_mono (sdiff_subset_sdiff_left hgsub))
  have hpbound : ∑ j ∈ ti, realEnergy d (gridCell ω F v j) ≤
      ∑ j ∈ interiorGrid a b v, realEnergy d (gridCell ω F v j) :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun j hj hnot => realEnergy_nonneg _)
  have h := (mul_le_mul_of_nonneg_left hleft hR.le).trans hh
  have h' := h.trans (add_le_add (mul_le_mul_of_nonneg_left hvbound (by positivity))
    (mul_le_mul_of_nonneg_left hpbound (by positivity)))
  have hBr : (B : ℝ) * collarRadius d ω v = Q * collarRadius d ω w := by
    dsimp [Q, collarRadius]
    rw [hwv]
    have hpw' : modulusInverse ω ((B : ℝ) * v) ≠ 0 := by simpa only [hwv] using hpw.ne'
    field_simp [hpw', hv.ne']
  have hident : 36 * (v / w) * (collarRadius d ω w / collarRadius d ω v) *
      (collarRadius d ω v * ∑ j ∈ interiorGrid a b v, realEnergy d (gridCell ω F v j)) =
      (36 * collarRadius d ω v * ∑ j ∈ interiorGrid a b v, realEnergy d (gridCell ω F v j)) / Q := by
    dsimp [Q, collarRadius]
    field_simp [hpw.ne', hpv.ne', hv.ne', hw.ne']
  rw [hident]
  apply (mul_le_mul_iff_left₀ hQ).mp
  have hd : Q ≠ 0 := hQ.ne'
  rw [add_mul, div_mul_cancel₀ _ hd]
  rw [← mul_assoc, mul_comm (collarRadius d ω v) (B : ℝ), hBr] at h'
  nlinarith

private lemma power_difference_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hyx : y ≤ x) (n : ℕ) :
    x ^ (n + 1) - y ^ (n + 1) ≤ (n + 1 : ℝ) * x ^ n * (x - y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow := pow_le_pow_left₀ hy hyx (n + 1)
    have h1 := mul_le_mul_of_nonneg_left ih hx
    have h2 := mul_le_mul_of_nonneg_right hpow (sub_nonneg.mpr hyx)
    simp only [pow_succ] at hpow h2
    push_cast
    simp only [pow_succ] at h1 ⊢
    nlinarith

private lemma multiscale_volume_summable {d : ℕ} (_hd : 2 ≤ d) {Q H E D B : ℝ}
    (hQ : 1 < Q) (hH : 0 < H) (hE : 0 < E) (hD : 0 < D)
    {R X : ℕ → ℝ} (hR : ∀ n, 0 < R n) (hX : ∀ n, 0 < X n)
    (hRa : Antitone R) (hRX : ∀ n, R n ≤ H * X n)
    {L : ℕ → ℕ → ℝ} (hLpos : ∀ n m, n < m → 0 < L n m)
    (hLhalf : ∀ n m, n < m → L n m ≤ 1 / 2)
    (hLsum : ∀ n m, ∑ k ∈ Finset.Ico (n + 1) m, L n k ≤ B)
    {T : ℕ → ℕ → ℝ} (hTb : ∀ n, BddAbove (range (T n)))
    (hTs : ∀ n, E * R (n + 1) * X (n + 1) ^ (d - 1) ≤ T n (n + 1))
    (hpair : ∀ n N M, n < N → N < M →
      T n N - 2⁻¹ * L N M * T n M * (Q ^ N * R N) / (Q ^ M * R M) ≤
        D * X n ^ (d - 1) * (X n - Q ^ M / Q ^ n * X M)) :
    Summable (fun n => Q ^ n * R n) := by
  classical
  by_contra hns
  have hQ0 := zero_lt_one.trans hQ
  have hB0 : 0 ≤ B := by simpa using hLsum 0 1
  let c := Q * (2 * Q) ^ (d - 1) / E
  have hc : 0 < c := by dsimp [c]; positivity
  let K := max (2 * Q * H) ((2 * (B + 1) + Q) * (2 * c) * D)
  have hK : 0 ≤ K := (by positivity : 0 ≤ 2 * Q * H).trans (le_max_left _ _)
  apply hns
  refine telescoping_summable (fun n => mul_nonneg (pow_nonneg hQ0.le n) (hR n).le)
    (fun n => mul_nonneg (pow_nonneg hQ0.le n) (hX n).le) hK ?_
  intro n
  by_cases hdrop : X (n + 1) < X n / (2 * Q)
  · refine ⟨n + 1, Nat.lt_succ_self n, ?_⟩
    rw [Finset.sum_Ico_succ_top (le_refl (n + 1)), Finset.Ico_self, Finset.sum_empty, zero_add]
    have h1 := hRX n
    have h2 := hRa (Nat.le_succ n)
    have h3 := (lt_div_iff₀ (mul_pos (by norm_num) hQ0)).mp hdrop
    have hdiff : 0 ≤ Q ^ n * X n - Q ^ (n + 1) * X (n + 1) := by
      rw [pow_succ]
      nlinarith [pow_pos hQ0 n, mul_pos (pow_pos hQ0 n) (hX n)]
    have hh : Q ^ (n + 1) * R (n + 1) ≤
        (2 * Q * H) * (Q ^ n * X n - Q ^ (n + 1) * X (n + 1)) := by
      have h4 := mul_le_mul_of_nonneg_left (h2.trans h1) (pow_nonneg hQ0.le (n + 1))
      rw [pow_succ] at h4 ⊢
      nlinarith [mul_nonneg (by positivity : 0 ≤ Q ^ n * Q * H)
        (sub_nonneg.mpr h3.le)]
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hdiff)
  · have hcomp : X n ≤ (2 * Q) * X (n + 1) := by
      have hh := (div_le_iff₀ (mul_pos (by norm_num) hQ0)).mp (le_of_not_gt hdrop)
      nlinarith
    let p := X n ^ (d - 1) / Q ^ n
    have hp : 0 < p := div_pos (pow_pos (hX n) _) (pow_pos hQ0 n)
    let a := fun k => p * (Q ^ k * R k)
    have ha : ∀ k, 0 < a k := fun k => mul_pos hp (mul_pos (pow_pos hQ0 k) (hR k))
    have hnsa : ¬ Summable a := by
      intro hs
      exact hns ((summable_mul_left_iff hp.ne').mp hs)
    have has : ∀ k, a (k + 1) ≤ Q * a k := by
      intro k
      have hh := mul_le_mul_of_nonneg_left (hRa (Nat.le_succ k)) (by positivity : 0 ≤ p * Q ^ (k + 1))
      dsimp [a]
      rw [pow_succ] at hh ⊢
      nlinarith
    have hstart : a (n + 1) ≤ c * T n (n + 1) := by
      have hpow := pow_le_pow_left₀ (hX n).le hcomp (d - 1)
      rw [mul_pow] at hpow
      have he := mul_le_mul_of_nonneg_left (hTs n) hc.le
      have hex : a (n + 1) = Q * R (n + 1) * X n ^ (d - 1) := by
        dsimp [a, p]
        rw [pow_succ]
        field_simp
      rw [hex]
      have hex' : c * (E * R (n + 1) * X (n + 1) ^ (d - 1)) =
          Q * R (n + 1) * ((2 * Q) ^ (d - 1) * X (n + 1) ^ (d - 1)) := by
        dsimp [c]
        field_simp
      rw [hex'] at he
      exact (mul_le_mul_of_nonneg_left hpow (mul_nonneg hQ0.le (hR (n + 1)).le)).trans he
    obtain ⟨N, M, hnN, hNM, hmineq⟩ := multiscale_first_failure ha hnsa hc has
      hLpos hLhalf hLsum (hTb n) hstart
    have hnN' : n < N := Nat.lt_of_succ_le hnN
    have hpr := hpair n N M hnN' hNM
    have hratio : a N / a M = (Q ^ N * R N) / (Q ^ M * R M) := by
      dsimp [a]
      field_simp
    have hh : ∑ k ∈ Finset.Ico (n + 1) (M + 1), a k ≤
        (2 * (B + 1) + Q) * (2 * c) *
          (D * X n ^ (d - 1) * (X n - Q ^ M / Q ^ n * X M)) := by
      have hmul := mul_le_mul_of_nonneg_left hpr
        (by positivity : 0 ≤ (2 * (B + 1) + Q) * (2 * c))
      have heq : 2⁻¹ * L N M * T n M * a N / a M =
          2⁻¹ * L N M * T n M * (Q ^ N * R N) / (Q ^ M * R M) := by
        rw [mul_div_assoc, hratio]
        ring
      rw [heq] at hmineq
      exact hmineq.trans hmul
    have hsum : ∑ k ∈ Finset.Ico (n + 1) (M + 1), a k =
        p * ∑ k ∈ Finset.Ico (n + 1) (M + 1), Q ^ k * R k := by rw [Finset.mul_sum]
    have heq : (2 * (B + 1) + Q) * (2 * c) *
        (D * X n ^ (d - 1) * (X n - Q ^ M / Q ^ n * X M)) =
        p * (((2 * (B + 1) + Q) * (2 * c) * D) * (Q ^ n * X n - Q ^ M * X M)) := by
      dsimp [p]
      field_simp
    rw [hsum, heq] at hh
    have hh' := (mul_le_mul_iff_right₀ hp).mp hh
    have hsum0 : 0 ≤ ∑ k ∈ Finset.Ico (n + 1) (M + 1), Q ^ k * R k :=
      Finset.sum_nonneg (fun k hk => mul_nonneg (pow_nonneg hQ0.le _) (hR k).le)
    have hdiff : 0 ≤ Q ^ n * X n - Q ^ M * X M := by
      have hpos : 0 < (2 * (B + 1) + Q) * (2 * c) * D := by positivity
      exact nonneg_of_mul_nonneg_right (hsum0.trans hh') hpos
    exact ⟨M, hnN'.trans hNM, hh'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hdiff)⟩

private lemma root_energy_bound {d : ℕ} (hd : 2 ≤ d) :
    ∃ E : ℝ, 0 < E ∧ ∀ (S : Set (EuclideanSpace ℝ (Fin d))) (x : ℝ),
      Bornology.IsBounded S → 0 ≤ x → x ^ d ≤ (volume S).toReal →
        E * x ^ (d - 1) ≤ realEnergy d S := by
  let p := (d : ℝ) / ((d : ℝ) - 1)
  have hd1 : (1 : ℝ) < d := by exact_mod_cast hd
  have hdm : (0 : ℝ) < d - 1 := by linarith
  have hp : Real.HolderConjugate (d : ℝ) p := by
    exact Real.HolderConjugate.conjExponent hd1
  let C : ℝ := 1 + lintegralPowLePowLIntegralFDerivConst
    (volume : Measure (EuclideanSpace ℝ (Fin d))) p
  have hC : 0 < C := by dsimp [C]; positivity
  let E := (C ^ (1 / p))⁻¹
  have hp0 : 0 < p := hp.symm.pos
  have hE : 0 < E := inv_pos.mpr (Real.rpow_pos_of_pos hC _)
  refine ⟨E, hE, ?_⟩
  intro S x hS hx hxv
  have hvol := relaxedEnergy_volume hp S
  have hCenn : (1 + lintegralPowLePowLIntegralFDerivConst
      (volume : Measure (EuclideanSpace ℝ (Fin d))) p : ℝ≥0∞) ≠ ∞ := by simp
  have hRfin := (relaxedEnergy_finite hS).ne
  have hpowfin : (relaxedEnergy d S) ^ p ≠ ∞ := by
    exact ENNReal.rpow_ne_top_of_nonneg hp0.le hRfin
  have hvolr := ENNReal.toReal_mono (ENNReal.mul_ne_top hCenn hpowfin) hvol
  simp only [ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.one_ne_top ENNReal.coe_ne_top,
    ENNReal.toReal_one, ENNReal.coe_toReal] at hvolr
  rw [← ENNReal.toReal_rpow] at hvolr
  change (volume S).toReal ≤ C * (realEnergy d S) ^ p at hvolr
  have hr : (x ^ d) ^ (1 / p) ≤ (C * (realEnergy d S) ^ p) ^ (1 / p) :=
    Real.rpow_le_rpow (pow_nonneg hx _) (hxv.trans hvolr) (one_div_nonneg.mpr hp0.le)
  have hid : (d : ℝ) * (1 / p) = ((d - 1 : ℕ) : ℝ) := by
    dsimp [p]
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    field_simp
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, hid, Real.rpow_natCast,
    Real.mul_rpow hC.le (Real.rpow_nonneg (realEnergy_nonneg S) _),
    ← Real.rpow_mul (realEnergy_nonneg S), mul_one_div_cancel hp0.ne', Real.rpow_one] at hr
  have hcr := Real.rpow_pos_of_pos hC (1 / p)
  have h := mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr hcr.le)
  change E * x ^ (d - 1) ≤ realEnergy d S
  simpa only [E, ← mul_assoc, inv_mul_cancel₀ hcr.ne', one_mul] using h

private lemma grid_root_radius_bound {d : ℕ} (hd : 2 ≤ d) {ω : ℝ → ℝ}
    (hct : ContinuousOn ω (Ici 0)) (hm : StrictMonoOn ω (Ici 0))
    (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0) :
    ∃ H : ℝ, 0 < H ∧ ∀ (F : ℝ → EuclideanSpace ℝ (Fin d)) (w x : ℝ) (i : ℤ),
      Bornology.IsBounded (F '' Icc 0 1) → 0 < w → 0 ≤ (i : ℝ) * w → (i + 1 : ℝ) * w ≤ 1 →
      0 ≤ x → (volume (gridCell ω F w i)).toReal = x ^ d → collarRadius d ω w ≤ H * x := by
  have hd0 : d ≠ 0 := by omega
  let V := (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  have hV : 0 < V := ENNReal.toReal_pos (ne_of_gt (measure_ball_pos volume _ zero_lt_one))
    (measure_ball_lt_top.ne)
  let H := 16 / V ^ ((d : ℝ)⁻¹)
  have hH : 0 < H := div_pos (by norm_num) (Real.rpow_pos_of_pos hV _)
  refine ⟨H, hH, ?_⟩
  intro F w x i hfin hw hi0 hi1 hx hvol
  let r := modulusInverse ω w
  have hr : 0 < r := modulusInverse_pos hct hm hc hz hw
  have hhalf : r / 2 ≤ modulusInverse ω (w / 2) := by
    have h := modulusInverse_scale_le hct hm hc hz (half_pos hw) (by norm_num : (1 : ℝ) ≤ 2)
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h
    linarith
  have ht : (i : ℝ) * w + w / 2 ∈ Icc (0 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  have hball := labelCell_contains_ball ω F ht (a := (i : ℝ) * w) (b := (i + 1 : ℝ) * w)
    (by linarith) (by nlinarith)
  have hdep : min ((i : ℝ) * w + w / 2 - (i : ℝ) * w)
      ((i + 1 : ℝ) * w - ((i : ℝ) * w + w / 2)) = w / 2 := by ring_nf; simp
  rw [hdep] at hball
  have hball' : ball (F ((i : ℝ) * w + w / 2)) (r / 16) ⊆ gridCell ω F w i :=
    (ball_subset_ball (by linarith)).trans hball
  have hfinvol : volume (gridCell ω F w i) ≠ ∞ :=
    (labelCell_bounded hct hm hc hz hfin ((i : ℝ) * w) ((i + 1 : ℝ) * w)).measure_lt_top.ne
  have hvol' := ENNReal.toReal_mono hfinvol
    (measure_mono hball')
  rw [hvol, Measure.addHaar_ball_of_pos volume _ (by positivity : 0 < r / 16)] at hvol'
  simp only [finrank_euclideanSpace, Fintype.card_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (r / 16) ^ d)] at hvol'
  change (r / 16) ^ d * V ≤ x ^ d at hvol'
  have hroot := Real.rpow_le_rpow (mul_nonneg (pow_nonneg (by positivity) _) hV.le)
    hvol' (by positivity : 0 ≤ (d : ℝ)⁻¹)
  rw [Real.mul_rpow (pow_nonneg (by positivity) _) hV.le,
    Real.pow_rpow_inv_natCast (by positivity) hd0, Real.pow_rpow_inv_natCast hx hd0] at hroot
  have hvr := Real.rpow_pos_of_pos hV ((d : ℝ)⁻¹)
  have hrx : r ≤ H * x := by
    dsimp [H]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hvr).mpr
    nlinarith
  exact (collarRadius_le hct hm hc hz hw).trans ((by dsimp [r] at *; linarith :
    modulusInverse ω w / 8 ≤ H * x))

private lemma grid_energy_uniform_bound {d : ℕ} {ω : ℝ → ℝ} (hct : ContinuousOn ω (Ici 0))
    (hm : StrictMonoOn ω (Ici 0)) (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0)
    {F : ℝ → EuclideanSpace ℝ (Fin d)}
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |s - t| ≤ ω (dist (F s) (F t)))
    (hfin : Bornology.IsBounded (F '' Icc 0 1)) :
    ∃ K : ℝ, ∀ w, 0 < w → w ≤ 1 → ∀ s : Finset ℤ,
      (∀ i ∈ s, 0 ≤ (i : ℝ) * w ∧ (i + 1 : ℝ) * w ≤ 1) →
      collarRadius d ω w * (∑ i ∈ s, realEnergy d (gridCell ω F w i)) ≤ K := by
  let U := thickening (modulusInverse ω 1 + 1) (labelCell ω F 0 1)
  have hU : Bornology.IsBounded U := (labelCell_bounded hct hm hc hz hfin 0 1).thickening
  refine ⟨3 * (volume U).toReal, ?_⟩
  intro w hw hw1 s hs
  have hr := collarRadius_pos (d := d) hct hm hc hz hw
  have hρ := (modulusInverse_mono hct hm hc hz).monotoneOn hw.le (by norm_num : (1 : ℝ) ∈ Ici 0) hw1
  have hρp := modulusInverse_pos hct hm hc hz zero_lt_one
  have hrc : collarRadius d ω w ≤ modulusInverse ω 1 + 1 := by
    have h := collarRadius_le (d := d) hct hm hc hz hw
    linarith
  let A := fun i => thickening (collarRadius d ω w) (gridCell ω F w i)
  have hsub : ∀ i ∈ s, A i ⊆ U := by
    intro i hi
    apply (thickening_subset_of_subset _ (grids_in_parent hct hm hc hz F hw (hs i hi).1 (hs i hi).2)).trans
    exact thickening_mono hrc _
  have hv := finite_overlap_measure_real s A U (M := 3) (by norm_num) hU
    (fun i hi => isOpen_thickening.measurableSet) hsub
    (by intro x; norm_num only [ENNReal.ofReal_ofNat]; exact grid_thickening_overlap hct hm hc hz hF hw s x)
  rw [Finset.mul_sum]
  apply le_trans _ hv
  apply Finset.sum_le_sum
  intro i hi
  have hh := realEnergy_excision (labelCell_bounded hct hm hc hz hfin _ _) Bornology.isBounded_empty hr
    (S := gridCell ω F w i) (T := ∅)
  simp only [realEnergy, relaxedEnergy_empty, ENNReal.toReal_zero, mul_zero, add_zero, union_empty] at hh
  apply hh.trans
  exact ENNReal.toReal_mono ((hU.subset (hsub i hi)).measure_lt_top.ne)
    (measure_mono sdiff_subset)

private lemma geometric_kernel (Q : ℝ) (d : ℕ) (hQ : 16 ≤ Q) (hd : 2 ≤ d) :
    ∃ B : ℝ, ∀ n m,
      ∑ k ∈ Finset.Ico (n + 1) m, (72 : ℝ) * (Q ^ (1 - (d : ℝ))) ^ (k - n) ≤ B := by
  let z := Q ^ (1 - (d : ℝ))
  have hQ0 : 0 < Q := by linarith
  have hz0 : 0 ≤ z := Real.rpow_nonneg hQ0.le _
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hz1 : z < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
  have hs := (summable_geometric_of_lt_one hz0 hz1).mul_left 72
  refine ⟨∑' k, (72 : ℝ) * z ^ k, ?_⟩
  intro n m
  have heq : (∑ k ∈ Finset.Ico (n + 1) m, (72 : ℝ) * z ^ (k - n)) =
      ∑ k ∈ (Finset.Ico (n + 1) m).image (fun k => k - n), (72 : ℝ) * z ^ k := by
    rw [Finset.sum_image]
    intro i hi j hj hij
    dsimp only at hij
    have hi' := (Finset.mem_Ico.mp hi).1
    have hj' := (Finset.mem_Ico.mp hj).1
    omega
  rw [heq]
  exact hs.sum_le_tsum _ (fun k hk => mul_nonneg (by norm_num) (pow_nonneg hz0 _))

private lemma geometric_kernel_half (Q : ℝ) (d : ℕ) (hQ : 256 ≤ Q) (hd : 2 ≤ d) :
    ∀ n m, n < m → 0 < (72 : ℝ) * (Q ^ (1 - (d : ℝ))) ^ (m - n) ∧
      (72 : ℝ) * (Q ^ (1 - (d : ℝ))) ^ (m - n) ≤ 1 / 2 := by
  have hQ0 : 0 < Q := by linarith
  let z := Q ^ (1 - (d : ℝ))
  have hz : 0 < z := Real.rpow_pos_of_pos hQ0 _
  have hzone : z ≤ Q⁻¹ := by
    rw [← Real.rpow_neg_one]
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hzsmall : z ≤ 1 / 256 := hzone.trans (by
    rw [one_div]
    exact (inv_le_inv₀ hQ0 (by norm_num)).mpr hQ)
  intro n m hnm
  constructor
  · exact mul_pos (by norm_num) (pow_pos hz _)
  · have hp : z ^ (m - n) ≤ z := by
      have hm : 1 ≤ m - n := by omega
      have hh := pow_le_pow_of_le_one hz.le (by linarith : z ≤ 1) hm
      simpa only [pow_one] using hh
    nlinarith

private lemma geometric_width_ratio {D : ℕ} (hD : 0 < D) {n m : ℕ} (hnm : n ≤ m) :
    (((D : ℝ) ^ n)⁻¹) = ((D ^ (m - n) : ℕ) : ℝ) * (((D : ℝ) ^ m)⁻¹) := by
  have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [Nat.cast_pow, ← Nat.sub_add_cancel hnm, pow_add]
  field_simp
  simp only [Nat.add_sub_cancel_right]

private lemma real_pow_pos_root {d : ℕ} (hd : 0 < d) {x : ℝ} (hx : 0 < x) :
    ∃ r : ℝ, 0 < r ∧ r ^ d = x := by
  refine ⟨x ^ ((d : ℝ)⁻¹), Real.rpow_pos_of_pos hx _, Real.rpow_inv_natCast_pow hx.le hd.ne'⟩

private lemma grid_indices_unit {D n : ℕ} (hD : 0 < D) {i : ℤ}
    (hi : i ∈ Finset.Ico (0 : ℤ) (D ^ n : ℕ)) :
    0 ≤ (i : ℝ) * ((D : ℝ) ^ n)⁻¹ ∧ (i + 1 : ℝ) * ((D : ℝ) ^ n)⁻¹ ≤ 1 := by
  have hp : 0 < (D : ℝ) ^ n := by positivity
  have hi' := Finset.mem_Ico.mp hi
  have hi0 : (0 : ℝ) ≤ i := by exact_mod_cast hi'.1
  have hi1 : (i : ℝ) + 1 ≤ (D : ℝ) ^ n := by exact_mod_cast (Int.add_one_le_iff.mpr hi'.2)
  constructor
  · positivity
  · rw [← div_eq_mul_inv]
    exact (div_le_one hp).mpr hi1

private lemma grid_index_of_unit {D n : ℕ} (hD : 0 < D) {i : ℤ}
    (hi0 : 0 ≤ (i : ℝ) * ((D : ℝ) ^ n)⁻¹)
    (hi1 : (i + 1 : ℝ) * ((D : ℝ) ^ n)⁻¹ ≤ 1) : i ∈ Finset.Ico (0 : ℤ) (D ^ n : ℕ) := by
  have hp : 0 < (D : ℝ) ^ n := by positivity
  have hi0' : (0 : ℝ) ≤ i := nonneg_of_mul_nonneg_left hi0 (inv_pos.mpr hp)
  have hi1' : (i : ℝ) + 1 ≤ (D : ℝ) ^ n := by
    rw [← div_eq_mul_inv, div_le_one hp] at hi1
    exact hi1
  have hi0'' : (0 : ℤ) ≤ i := by exact_mod_cast hi0'
  have hi1'' : i + 1 ≤ (D ^ n : ℕ) := by exact_mod_cast hi1'
  exact Finset.mem_Ico.mpr ⟨hi0'', by omega⟩

private lemma interior_indices_unit {D n : ℕ} (hD : 0 < D) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    {i : ℤ} (hi : i ∈ interiorGrid a b ((D : ℝ) ^ n)⁻¹) :
    i ∈ Finset.Ico (0 : ℤ) (D ^ n : ℕ) := by
  have hw : 0 < ((D : ℝ) ^ n)⁻¹ := by positivity
  have hi' := (interiorGrid_mem hw).mp hi
  apply grid_index_of_unit hD <;> nlinarith

private lemma descendant_indices {D n m : ℕ} (hD : 0 < D) (hnm : n ≤ m) {i j : ℤ}
    (hi : i ∈ Finset.Ico (0 : ℤ) (D ^ n : ℕ))
    (hj : j ∈ Finset.Ico (i * (D ^ (m - n) : ℕ)) ((i + 1) * (D ^ (m - n) : ℕ))) :
    j ∈ Finset.Ico (0 : ℤ) (D ^ m : ℕ) := by
  have hi' := Finset.mem_Ico.mp hi
  have hj' := Finset.mem_Ico.mp hj
  have hpow : (0 : ℤ) ≤ (D ^ (m - n) : ℕ) := by positivity
  have hm : D ^ n * D ^ (m - n) = D ^ m := by
    rw [← pow_add, Nat.add_sub_of_le hnm]
  refine Finset.mem_Ico.mpr ⟨(mul_nonneg hi'.1 hpow).trans hj'.1, ?_⟩
  have hi1 := Int.add_one_le_iff.mpr hi'.2
  have h := mul_le_mul_of_nonneg_right hi1 hpow
  have hh : (i + 1) * (D ^ (m - n) : ℕ) ≤ (D ^ m : ℕ) := by
    exact h.trans_eq (by exact_mod_cast hm)
  exact hj'.2.trans_le hh

private lemma inverse_power_scale {D n m : ℕ} (hD : 1 < D) (hnm : n < m) :
    (D : ℝ) * ((D : ℝ) ^ m)⁻¹ ≤ ((D : ℝ) ^ n)⁻¹ := by
  have hd0 : (0 : ℝ) < D := by exact_mod_cast (Nat.zero_lt_of_lt hD)
  have hpow : (D : ℝ) ^ (n + 1) ≤ (D : ℝ) ^ m :=
    pow_le_pow_right₀ (by exact_mod_cast hD.le) (Nat.succ_le_iff.mpr hnm)
  have hh := (inv_le_inv₀ (pow_pos hd0 _) (pow_pos hd0 _)).mpr hpow
  have hh' := mul_le_mul_of_nonneg_left hh hd0.le
  rw [pow_succ] at hh'
  have heq : (D : ℝ) * (((D : ℝ) ^ n * D)⁻¹) = ((D : ℝ) ^ n)⁻¹ := by field_simp
  rwa [heq] at hh'

private lemma inverse_geometric_kernel_identity {Q : ℝ} (hQ : 0 < Q) (d n m : ℕ) (hnm : n ≤ m) :
    (((Q ^ d) ^ m)⁻¹ / ((Q ^ d) ^ n)⁻¹) * (Q ^ m / Q ^ n) =
      (Q ^ (1 - (d : ℝ))) ^ (m - n) := by
  have he : Q ^ (1 - (d : ℝ)) = Q / Q ^ d := by
    rw [Real.rpow_sub hQ, Real.rpow_one, Real.rpow_natCast]
  rw [he, div_pow, ← Nat.sub_add_cancel hnm, pow_add, pow_add]
  field_simp
  simp only [Nat.add_sub_cancel_right]
  ring

private lemma minimum_grid_roots {d D : ℕ} (hd : 2 ≤ d) (hD : 1 < D) {ω : ℝ → ℝ}
    (hct : ContinuousOn ω (Ici 0)) (hm : StrictMonoOn ω (Ici 0))
    (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0)
    (F : ℝ → EuclideanSpace ℝ (Fin d)) (hfin : Bornology.IsBounded (F '' Icc 0 1)) :
    ∃ (i : ℕ → ℤ) (X : ℕ → ℝ),
      (∀ n, i n ∈ Finset.Ico (0 : ℤ) (D ^ n : ℕ)) ∧ (∀ n, 0 < X n) ∧
      (∀ n, (volume (gridCell ω F (((D : ℝ) ^ n)⁻¹) (i n))).toReal = X n ^ d) ∧
      (∀ n j, j ∈ Finset.Ico (0 : ℤ) (D ^ n : ℕ) →
        X n ^ d ≤ (volume (gridCell ω F (((D : ℝ) ^ n)⁻¹) j)).toReal) := by
  have hD0 : 0 < D := Nat.zero_lt_of_lt hD
  have hmin : ∀ n, ∃ i ∈ Finset.Ico (0 : ℤ) (D ^ n : ℕ), ∀ j ∈ Finset.Ico (0 : ℤ) (D ^ n : ℕ),
      (volume (gridCell ω F (((D : ℝ) ^ n)⁻¹) i)).toReal ≤
      (volume (gridCell ω F (((D : ℝ) ^ n)⁻¹) j)).toReal := by
    intro n
    apply Finset.exists_min_image
    exact ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, by exact_mod_cast pow_pos hD0 n⟩⟩
  choose i hi hile using hmin
  have hx : ∀ n, ∃ x, 0 < x ∧ x ^ d = (volume (gridCell ω F (((D : ℝ) ^ n)⁻¹) (i n))).toReal := by
    intro n
    have hii := grid_indices_unit hD0 (hi n)
    have hp := grid_cell_volume_positive hct hm hc hz F (by positivity) hii.1 hii.2
    have hft : volume (gridCell ω F (((D : ℝ) ^ n)⁻¹) (i n)) ≠ ∞ :=
      (labelCell_bounded hct hm hc hz hfin _ _).measure_lt_top.ne
    exact real_pow_pos_root (by omega : 0 < d) (ENNReal.toReal_pos hp.ne' hft)
  choose X hX hXe using hx
  exact ⟨i, X, hi, hX, fun n => (hXe n).symm, fun n j hj => (hXe n).trans_le (hile n j hj)⟩

private lemma interval_embedding_summable {d D : ℕ} (hd : 2 ≤ d) (hD : 1 < D)
    {Q : ℝ} (hQ : 256 ≤ Q) (hQD : Q ^ d = D)
    {ω : ℝ → ℝ} (hct : ContinuousOn ω (Ici 0)) (hm : StrictMonoOn ω (Ici 0))
    (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0)
    (hanti : AntitoneOn (fun r => ω r / r ^ d) (Ioi 0))
    {F : ℝ → EuclideanSpace ℝ (Fin d)}
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |s - t| ≤ ω (dist (F s) (F t)))
    (hfin : Bornology.IsBounded (F '' Icc 0 1)) :
    Summable (fun n => Q ^ n * collarRadius d ω (((D : ℝ) ^ n)⁻¹)) := by
  have hQ0 : 0 < Q := by linarith
  have hD0 : 0 < D := Nat.zero_lt_of_lt hD
  have hD8 : (8 : ℝ) ≤ D := by
    rw [← hQD]
    calc
      (8 : ℝ) ≤ Q := by linarith
      _ = Q ^ (1 : ℕ) := by simp
      _ ≤ Q ^ d := pow_le_pow_right₀ (by linarith) (by omega)
  let w := fun n => ((D : ℝ) ^ n)⁻¹
  let R := fun n => collarRadius d ω (w n)
  have hw : ∀ n, 0 < w n := by intro n; dsimp [w]; positivity
  have hw1 : ∀ n, w n ≤ 1 := by
    intro n
    dsimp [w]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hD.le))
  have hwm : Antitone w := by
    intro n m hnm
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (pow_le_pow_right₀ (by exact_mod_cast hD.le) hnm)
  have hws : ∀ n m, n < m → 8 * w m ≤ w n := by
    intro n m hnm
    exact (mul_le_mul_of_nonneg_right hD8 (hw m).le).trans (inverse_power_scale hD hnm)
  have hR : ∀ n, 0 < R n := fun n => collarRadius_pos hct hm hc hz (hw n)
  have hRa : Antitone R := by
    intro n m hnm
    exact div_le_div_of_nonneg_right
      ((modulusInverse_mono hct hm hc hz).monotoneOn (hw m).le (hw n).le (hwm hnm)) (by positivity)
  obtain ⟨i, X, hi, hX, hXe, hXmin⟩ := minimum_grid_roots hd hD hct hm hc hz F hfin
  obtain ⟨H, hH, hHbound⟩ := grid_root_radius_bound hd hct hm hc hz
  obtain ⟨E, hE, hEbound⟩ := root_energy_bound hd
  let a := fun n => (i n : ℝ) * w n
  let b := fun n => (i n + 1 : ℝ) * w n
  let T := fun n m => R m * ∑ j ∈ interiorGrid (a n) (b n) (w m), realEnergy d (gridCell ω F (w m) j)
  let L := fun n m => (72 : ℝ) * (Q ^ (1 - (d : ℝ))) ^ (m - n)
  obtain ⟨B, hB⟩ := geometric_kernel Q d (by linarith) hd
  have hL := geometric_kernel_half Q d hQ hd
  have hRX : ∀ n, R n ≤ H * X n := by
    intro n
    have hii := grid_indices_unit hD0 (hi n)
    exact hHbound F (w n) (X n) (i n) hfin (hw n) hii.1 hii.2 (hX n).le (hXe n)
  have hTb : ∀ n, BddAbove (range (T n)) := by
    obtain ⟨K, hK⟩ := grid_energy_uniform_bound hct hm hc hz hF hfin
    intro n
    refine ⟨K, ?_⟩
    rintro _ ⟨m, rfl⟩
    apply hK (w m) (hw m) (hw1 m)
    intro j hj
    have hii := grid_indices_unit hD0 (hi n)
    have hjj := interior_indices_unit hD0 hii.1 hii.2 hj
    exact grid_indices_unit hD0 hjj
  have hTs : ∀ n, E * R (n + 1) * X (n + 1) ^ (d - 1) ≤ T n (n + 1) := by
    intro n
    have hii := grid_indices_unit hD0 (hi n)
    have hn : (interiorGrid (a n) (b n) (w (n + 1))).Nonempty := by
      apply interiorGrid_nonempty (hw (n + 1))
      have hh := hws n (n + 1) (Nat.lt_succ_self n)
      dsimp [a,b]
      nlinarith
    obtain ⟨j,hj⟩ := hn
    have hjj := interior_indices_unit hD0 hii.1 hii.2 hj
    have he := hEbound (gridCell ω F (w (n + 1)) j) (X (n + 1))
      (labelCell_bounded hct hm hc hz hfin _ _) (hX _).le (hXmin _ j hjj)
    have hs := Finset.single_le_sum (fun j hj => realEnergy_nonneg (gridCell ω F (w (n + 1)) j)) hj
    have h := mul_le_mul_of_nonneg_left (he.trans hs) (hR (n + 1)).le
    dsimp [T]
    nlinarith
  have hpair : ∀ n N M, n < N → N < M →
      T n N - 2⁻¹ * L N M * T n M * (Q ^ N * R N) / (Q ^ M * R M) ≤
        (12 * d) * X n ^ (d - 1) * (X n - Q ^ M / Q ^ n * X M) := by
    intro n N M hnN hNM
    let K := D ^ (M - n)
    let children := Finset.Ico (i n * (K : ℕ)) ((i n + 1) * (K : ℕ))
    have hsmall := grid_pair_estimate hct hm hc hz hanti hF hfin (hw N) (hw M)
      (by have hh := hws N M hNM; linarith [hw M] : 4 * w M ≤ w N)
      (pow_pos hD0 _) (geometric_width_ratio hD0 hNM.le) children (a := a n) (b := b n)
    have hker : (w M / w N) * (Q ^ M / Q ^ N) =
        (Q ^ (1 - (d : ℝ))) ^ (M - N) := by
      dsimp [w]
      rw [← hQD]
      exact inverse_geometric_kernel_identity hQ0 d N M hNM.le
    have heq : 2⁻¹ * L N M * T n M * (Q ^ N * R N) / (Q ^ M * R M) =
        36 * (w M / w N) * (R N / R M) * T n M := by
      dsimp [L]
      rw [← hker]
      field_simp [(hR M).ne', (pow_pos hQ0 N).ne', (pow_pos hQ0 M).ne']
      ring
    rw [heq]
    have hvol := grid_child_volume hct hm hc hz hF (hw M) (pow_pos hD0 _)
      (geometric_width_ratio hD0 (hnN.trans hNM).le) (i n) hfin
      (e := X M ^ d) (by
        intro j hj
        exact hXmin M j (descendant_indices hD0 (hnN.trans hNM).le (hi n) hj))
    rw [hXe n] at hvol
    let Y := Q ^ M / Q ^ n * X M
    have hY : 0 < Y := mul_pos (div_pos (pow_pos hQ0 M) (pow_pos hQ0 n)) (hX M)
    have hYpow : Y ^ d = K * X M ^ d := by
      dsimp [Y,K]
      rw [mul_pow, div_pow, ← pow_mul, ← pow_mul, Nat.mul_comm M d,
        Nat.mul_comm n d, pow_mul, pow_mul, hQD, div_eq_mul_inv,
        ← pow_sub₀ (D : ℝ) (by positivity : (D : ℝ) ≠ 0) (hnN.trans hNM).le]
      push_cast
      rfl
    have hYX : Y ≤ X n := by
      have hh := ENNReal.toReal_nonneg (a := volume (gridCell ω F (w n) (i n) \
        ⋃ j ∈ children, gridCell ω F (w M) j))
      have hy : Y ^ d ≤ X n ^ d := by rw [hYpow]; linarith
      exact (pow_le_pow_iff_left₀ hY.le (hX n).le (by omega : d ≠ 0)).mp hy
    have hdiff := power_difference_bound (hX n).le hY.le hYX (d - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at hdiff
    have hdim : ((d - 1 : ℕ) : ℝ) + 1 = d := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      ring
    rw [hdim, hYpow] at hdiff
    have hvd := hvol.trans hdiff
    change T n N ≤ 12 * (volume (gridCell ω F (w n) (i n) \
      ⋃ j ∈ children, gridCell ω F (w M) j)).toReal +
        36 * (w M / w N) * (R N / R M) * T n M at hsmall
    have hh := mul_le_mul_of_nonneg_left hvd (by norm_num : (0 : ℝ) ≤ 12)
    dsimp [Y] at hh
    nlinarith
  exact multiscale_volume_summable hd (by linarith) hH hE (by positivity : 0 < (12 : ℝ) * d)
    hR hX hRa hRX (fun n m h => (hL n m h).1) (fun n m h => (hL n m h).2) hB hTb hTs hpair

private lemma summable_of_geometric_blocks {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    {q : ℕ} (hq : 0 < q) {C : ℝ} (hC : 0 ≤ C)
    (hblock : ∀ n k, q * n ≤ k → k < q * (n + 1) → a k ≤ C * a (q * n))
    (hs : Summable (fun n => a (q * n))) : Summable a := by
  have hsum : ∀ n, ∑ k ∈ Finset.range (q * n), a k ≤ (q : ℝ) * C * ∑ k ∈ Finset.range n, a (q * k) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← Nat.Ico_zero_eq_range (q * (n + 1)),
        sum_Ico_chain (Nat.zero_le (q * n)) (Nat.mul_le_mul_left q (Nat.le_succ n)),
        Nat.Ico_zero_eq_range, Finset.sum_range_succ, mul_add]
      apply add_le_add ih
      have h := Finset.sum_le_sum (s := Finset.Ico (q * n) (q * (n + 1)))
        (fun k hk => hblock n k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2)
      have hcard : (Finset.Ico (q * n) (q * (n + 1))).card = q := by
        rw [Nat.card_Ico]
        rw [Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel_left]
      simpa only [Finset.sum_const, nsmul_eq_mul, hcard, mul_assoc] using h
  apply summable_of_sum_range_le (c := (q : ℝ) * C * ∑' k, a (q * k)) ha
  intro m
  have hmq : m ≤ q * (m + 1) := by nlinarith
  have hh := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmq) (fun k hk hn => ha k)
  apply (hh.trans (hsum (m + 1))).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) hC)
  exact hs.sum_le_tsum _ (fun k hk => ha _)

private lemma binary_block_weight {d : ℕ} (hd : d ≠ 0) (n : ℕ) :
    (2 : ℝ) ^ ((((8 * d) * n : ℕ) : ℝ) / d) = (256 : ℝ) ^ n := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have he : ((((8 * d) * n : ℕ) : ℝ) / d) = (8 * n : ℕ) := by
    push_cast
    field_simp
  rw [he, Real.rpow_natCast, pow_mul]
  norm_num

private lemma binary_block_radius_identity {d : ℕ} (hd : d ≠ 0) (ω : ℝ → ℝ) (n : ℕ) :
    (2 : ℝ) ^ ((((8 * d) * n : ℕ) : ℝ) / d) * dyadicRadius ω ((8 * d) * n) =
      (8 : ℝ) ^ (d + 2) * ((256 : ℝ) ^ n *
        collarRadius d ω ((((2 ^ (8 * d) : ℕ) : ℝ) ^ n)⁻¹)) := by
  rw [binary_block_weight hd n]
  unfold dyadicRadius collarRadius
  rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
  field_simp

private lemma binary_block_domination {d : ℕ} (hd : 2 ≤ d) {v : ℕ → ℝ}
    (hv : ∀ n, 0 ≤ v n) (ha : Antitone v) (n k : ℕ)
    (hn : (8 * d) * n ≤ k) (hk : k < (8 * d) * (n + 1)) :
    (2 : ℝ) ^ ((k : ℝ) / d) * v k ≤
      256 * ((2 : ℝ) ^ ((((8 * d) * n : ℕ) : ℝ) / d) * v ((8 * d) * n)) := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hrad := ha hn
  have hexp : (k : ℝ) / d ≤ ((((8 * d) * n : ℕ) : ℝ) / d) + 8 := by
    have hk' : (k : ℝ) ≤ (8 * d) * (n + 1) := by exact_mod_cast hk.le
    apply (div_le_iff₀ hdpos).mpr
    rw [add_mul, div_mul_cancel₀ _ hd0]
    push_cast at hk' ⊢
    nlinarith
  have hp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hp
  norm_num at hp
  have h := mul_le_mul hp hrad (hv k) (by positivity)
  push_cast
  nlinarith

private lemma binary_block_base (d : ℕ) : (256 : ℝ) ^ d = ((2 ^ (8 * d) : ℕ) : ℝ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, pow_mul]
  congr 1
  norm_num

private lemma interval_embedding_block_summable {d : ℕ} (hd : 2 ≤ d) {ω : ℝ → ℝ}
    (hct : ContinuousOn ω (Ici 0)) (hm : StrictMonoOn ω (Ici 0))
    (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0)
    (hanti : AntitoneOn (fun r => ω r / r ^ d) (Ioi 0))
    {F : ℝ → EuclideanSpace ℝ (Fin d)}
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |s - t| ≤ ω (dist (F s) (F t)))
    (hfin : Bornology.IsBounded (F '' Icc 0 1)) :
    Summable (fun n : ℕ => (256 : ℝ) ^ n *
      collarRadius d ω ((((2 ^ (8 * d) : ℕ) : ℝ) ^ n)⁻¹)) := by
  have hD : 1 < (2 : ℕ) ^ (8 * d) := one_lt_pow₀ (by norm_num) (by omega)
  exact interval_embedding_summable (D := 2 ^ (8 * d)) (Q := 256) hd hD (by norm_num)
    (binary_block_base d) hct hm hc hz hanti hF hfin

private lemma interval_embedding_dyadic_summable {d : ℕ} (hd : 2 ≤ d) {ω : ℝ → ℝ}
    (hct : ContinuousOn ω (Ici 0)) (hm : StrictMonoOn ω (Ici 0))
    (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0)
    (hanti : AntitoneOn (fun r => ω r / r ^ d) (Ioi 0))
    {F : ℝ → EuclideanSpace ℝ (Fin d)}
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |s - t| ≤ ω (dist (F s) (F t)))
    (hfin : Bornology.IsBounded (F '' Icc 0 1)) :
    Summable (fun n : ℕ => (2 : ℝ) ^ ((n : ℝ) / d) * dyadicRadius ω n) := by
  let q := 8 * d
  have hq : 0 < q := by dsimp [q]; omega
  have hseries := interval_embedding_block_summable hd hct hm hc hz hanti hF hfin
  have hsample : Summable (fun n : ℕ => (2 : ℝ) ^ (((q * n : ℕ) : ℝ) / d) * dyadicRadius ω (q * n)) := by
    have h := hseries.mul_left ((8 : ℝ) ^ (d + 2))
    exact h.congr (fun n => (binary_block_radius_identity (by omega : d ≠ 0) ω n).symm)
  apply summable_of_geometric_blocks
    (a := fun n : ℕ => (2 : ℝ) ^ ((n : ℝ) / d) * dyadicRadius ω n) (q := q)
    (fun n => mul_nonneg (Real.rpow_nonneg (by norm_num) _) (dyadicRadius_pos hct hm hc hz n).le)
    hq (C := 256) (by norm_num) _ hsample
  intro n k hn hk
  exact binary_block_domination hd (fun n => (dyadicRadius_pos hct hm hc hz n).le)
    (dyadicRadius_antitone hct hm hc hz).antitone n k hn hk

private lemma annular_partition {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (ha : StrictAnti r)
    (ht : Tendsto r atTop (𝓝 0)) :
    (⋃ n, Ioc (r (n + 1)) (r n)) = Ioc 0 (r 0) := by
  ext x
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, hx⟩
    exact ⟨(hr (n + 1)).trans hx.1, hx.2.trans (ha.antitone (Nat.zero_le n))⟩
  · intro hx
    have hex : ∃ n, r n < x := (ht.eventually_lt_const hx.1).exists
    let m := Nat.find hex
    have hm : r m < x := Nat.find_spec hex
    have hm0 : m ≠ 0 := by intro h; rw [h] at hm; linarith [hx.2]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    apply mem_iUnion.mpr
    refine ⟨n, ?_, ?_⟩
    · simpa only [hn] using hm
    · exact le_of_not_gt (Nat.find_min hex (by omega))

private lemma annular_partition_disjoint {r : ℕ → ℝ} (ha : Antitone r) :
    Pairwise (fun n m => Disjoint (Ioc (r (n + 1)) (r n)) (Ioc (r (m + 1)) (r m))) := by
  intro n m hnm
  wlog h : n < m generalizing n m
  · exact (this hnm.symm (lt_of_le_of_ne (le_of_not_gt h) hnm.symm)).symm
  apply disjoint_left.mpr
  intro x hx hy
  have hh := ha (Nat.succ_le_iff.mpr h)
  linarith [hx.1,hy.2]

private lemma geometric_tail_from_differences {r : ℕ → ℝ} (hr : ∀ n, 0 ≤ r n) (ha : Antitone r)
    (ht : Tendsto r atTop (𝓝 0)) {q : ℝ} (hq : 1 < q)
    (hs : Summable (fun n => q ^ n * (r n - r (n + 1)))) :
    Summable (fun n => q ^ n * r n) := by
  let v := fun n => r n - r (n + 1)
  have hv : ∀ n, 0 ≤ v n := fun n => sub_nonneg.mpr (ha (Nat.le_succ n))
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hvs : HasSum v (r 0) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hv]
    have he : ∀ n, ∑ k ∈ Finset.range n, v k = r 0 - r n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; dsimp [v]; ring
    simp_rw [he]
    simpa using tendsto_const_nhds.sub ht
  have htail : ∀ n, ∑' k, v (k + n) = r n := by
    intro n
    have he : ∑ k ∈ Finset.range n, v k = r 0 - r n := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; dsimp [v]; ring
    have h := hvs.summable.sum_add_tsum_nat_add n
    rw [hvs.tsum_eq, he] at h
    linarith
  have hmul : ∀ n, Summable (fun k => q ^ n * v (k + n)) := fun n =>
    ((summable_nat_add_iff n).mpr hvs.summable).mul_left _
  have hdouble : ∀ N, ∑ n ∈ Finset.range N, q ^ n * r n ≤
      (q / (q - 1)) * ∑' k, q ^ k * v k := by
    intro N
    let f := fun n k => if n ≤ k then q ^ n * v k else 0
    have hf : ∀ n, Summable (f n) := by
      intro n
      have he : f n = (Ici n).indicator (fun k => q ^ n * v k) := by ext k; simp [f,indicator_apply]
      rw [he]
      exact hvs.summable.mul_left _ |>.indicator _
    have hft : ∀ n, ∑' k, f n k = q ^ n * r n := by
      intro n
      have h0 : ∑ k ∈ Finset.range n, f n k = 0 :=
        Finset.sum_eq_zero (fun k hk => by simp [f,not_le.mpr (Finset.mem_range.mp hk)])
      have h := (hf n).sum_add_tsum_nat_add n
      rw [h0, zero_add] at h
      rw [← h]
      simp only [f, Nat.le_add_left, ite_true]
      rw [tsum_mul_left, htail]
    rw [← Finset.sum_congr rfl (fun n hn => hft n), ← Summable.tsum_finsetSum (fun n hn => hf n)]
    rw [← hs.tsum_mul_left]
    apply Summable.tsum_le_tsum
    · intro k
      have he : ∑ n ∈ Finset.range N, f n k = (∑ n ∈ (Finset.range N).filter (fun n => n ≤ k), q ^ n) * v k := by
        rw [Finset.sum_mul, Finset.sum_filter]
      rw [he]
      have hsub : (Finset.range N).filter (fun n => n ≤ k) ⊆ Finset.range (k + 1) := by
        intro n hn
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hn).2)
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n hn hnot => (pow_pos hq0 n).le)
      have hgeom : ∑ n ∈ Finset.range (k + 1), q ^ n ≤ (q / (q - 1)) * q ^ k := by
        rw [geom_sum_eq hq.ne', pow_succ]
        apply (div_le_iff₀ (sub_pos.mpr hq)).mpr
        field_simp [sub_ne_zero.mpr hq.ne']
        nlinarith
      have h := mul_le_mul_of_nonneg_right (hsum.trans hgeom) (hv k)
      simpa only [mul_assoc] using h
    · exact summable_sum (fun n hn => hf n)
    · exact hs.mul_left _
  apply summable_of_sum_range_le (fun n => mul_nonneg (pow_nonneg hq0.le _) (hr n)) hdouble

private noncomputable def inverseRoot (d : ℕ) (ω : ℝ → ℝ) (r : ℝ) : ℝ :=
  (ω r) ^ (-(d : ℝ)⁻¹)

private lemma inverseRoot_antitone {d : ℕ} (_hd : 0 < d) {ω : ℝ → ℝ}
    (hm : StrictMonoOn ω (Ici 0)) (hz : ω 0 = 0) : AntitoneOn (inverseRoot d ω) (Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  exact Real.rpow_le_rpow_of_nonpos (modulus_pos hm hz hx)
    (hm.monotoneOn hx.le hy.le hxy) (neg_nonpos.mpr (inv_nonneg.mpr (Nat.cast_nonneg d)))

private lemma inverseRoot_dyadic {d : ℕ} {ω : ℝ → ℝ} (hct : ContinuousOn ω (Ici 0))
    (hm : StrictMonoOn ω (Ici 0)) (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0) (n : ℕ) :
    inverseRoot d ω (dyadicRadius ω n) = (2 : ℝ) ^ ((n : ℝ) / d) := by
  rw [inverseRoot, dyadicRadius_value hct hm hc hz]
  rw [← Real.rpow_neg_one, ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

private lemma dyadic_integral_bounds {d : ℕ} (hd : 0 < d) {ω : ℝ → ℝ}
    (hct : ContinuousOn ω (Ici 0)) (hm : StrictMonoOn ω (Ici 0))
    (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0) (n : ℕ) :
    ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / d) * (dyadicRadius ω n - dyadicRadius ω (n + 1))) ≤
      (∫⁻ r in Ioc (dyadicRadius ω (n + 1)) (dyadicRadius ω n), ENNReal.ofReal (inverseRoot d ω r)) ∧
    (∫⁻ r in Ioc (dyadicRadius ω (n + 1)) (dyadicRadius ω n), ENNReal.ofReal (inverseRoot d ω r)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / d) * (dyadicRadius ω n - dyadicRadius ω (n + 1))) := by
  have hρ := dyadicRadius_pos hct hm hc hz
  have hdec := dyadicRadius_antitone hct hm hc hz
  have hlen : 0 ≤ dyadicRadius ω n - dyadicRadius ω (n + 1) := sub_nonneg.mpr (hdec.antitone (Nat.le_succ n))
  have hanti := inverseRoot_antitone hd hm hz
  constructor
  · have he : ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / d) * (dyadicRadius ω n - dyadicRadius ω (n + 1))) =
      ∫⁻ r in Ioc (dyadicRadius ω (n + 1)) (dyadicRadius ω n), ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / d)) := by
        rw [setLIntegral_const, Real.volume_Ioc, ENNReal.ofReal_mul (by positivity)]
    rw [he]
    apply setLIntegral_mono' measurableSet_Ioc
    intro r hr
    apply ENNReal.ofReal_le_ofReal
    rw [← inverseRoot_dyadic hct hm hc hz n]
    exact hanti ((hρ _).trans hr.1) (hρ n) hr.2
  · have he : ENNReal.ofReal ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / d) * (dyadicRadius ω n - dyadicRadius ω (n + 1))) =
      ∫⁻ r in Ioc (dyadicRadius ω (n + 1)) (dyadicRadius ω n), ENNReal.ofReal ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / d)) := by
        rw [setLIntegral_const, Real.volume_Ioc, ENNReal.ofReal_mul (by positivity)]
    rw [he]
    apply setLIntegral_mono' measurableSet_Ioc
    intro r hr
    apply ENNReal.ofReal_le_ofReal
    rw [← inverseRoot_dyadic hct hm hc hz (n + 1)]
    exact hanti (hρ _) ((hρ _).trans hr.1) hr.1.le

private lemma dyadic_integral_series {d : ℕ} (hd : 0 < d) {ω : ℝ → ℝ}
    (hct : ContinuousOn ω (Ici 0)) (hm : StrictMonoOn ω (Ici 0))
    (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0) :
    (∫⁻ r in Ioc 0 (dyadicRadius ω 0), ENNReal.ofReal (inverseRoot d ω r)) < ∞ ↔
      Summable (fun n : ℕ => (2 : ℝ) ^ ((n : ℝ) / d) * dyadicRadius ω n) := by
  let r := dyadicRadius ω
  let q := (2 : ℝ) ^ ((d : ℝ)⁻¹)
  have hq : 1 < q := Real.one_lt_rpow (by norm_num) (by positivity)
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hr := dyadicRadius_pos hct hm hc hz
  have ha := (dyadicRadius_antitone hct hm hc hz).antitone
  have ht := dyadicRadius_tendsto hct hm hc hz
  have hpow : ∀ n : ℕ, q ^ n = (2 : ℝ) ^ ((n : ℝ) / d) := by
    intro n
    dsimp [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  have heq : (∫⁻ t in Ioc 0 (r 0), ENNReal.ofReal (inverseRoot d ω t)) =
      ∑' n, ∫⁻ t in Ioc (r (n + 1)) (r n), ENNReal.ofReal (inverseRoot d ω t) := by
    rw [← annular_partition hr (dyadicRadius_antitone hct hm hc hz) ht]
    exact lintegral_iUnion (fun _ => measurableSet_Ioc) (annular_partition_disjoint ha) _
  constructor
  · intro hfinite
    have hfin := hfinite
    change (∫⁻ t in Ioc 0 (r 0), ENNReal.ofReal (inverseRoot d ω t)) < ∞ at hfin
    rw [heq] at hfin
    have hlow : ∑' n, ENNReal.ofReal (q ^ n * (r n - r (n + 1))) < ∞ := by
      apply lt_of_le_of_lt (tsum_le_tsum _) hfin
      intro n
      simpa only [hpow] using (dyadic_integral_bounds hd hct hm hc hz n).1
    have hs := ENNReal.summable_toReal hlow.ne
    have hs' : Summable (fun n => q ^ n * (r n - r (n + 1))) := by
      convert hs using 1
      ext n
      rw [ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hq0.le _) (sub_nonneg.mpr (ha (Nat.le_succ n))))]
    have hh := geometric_tail_from_differences (fun n => (hr n).le) ha ht hq hs'
    simpa only [hpow] using hh
  · intro hs
    have hs' : Summable (fun n => q ^ n * r n) := by simpa only [hpow] using hs
    have hs'' : Summable (fun n => q ^ (n + 1) * (r n - r (n + 1))) := by
      apply Summable.of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg hq0.le _) (sub_nonneg.mpr (ha (Nat.le_succ n))))
        _ (hs'.mul_left q)
      intro n
      rw [pow_succ]
      nlinarith [mul_nonneg (by positivity : 0 ≤ q ^ n * q) (hr (n + 1)).le]
    change (∫⁻ t in Ioc 0 (r 0), ENNReal.ofReal (inverseRoot d ω t)) < ∞
    rw [heq]
    apply lt_of_le_of_lt (tsum_le_tsum _) hs''.tsum_ofReal_lt_top
    intro n
    simpa only [hpow] using (dyadic_integral_bounds hd hct hm hc hz n).2

private lemma inverseRoot_integral_cutoff {d : ℕ} (hd : 0 < d) {ω : ℝ → ℝ}
    (hm : StrictMonoOn ω (Ici 0)) (hz : ω 0 = 0) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫⁻ r in Ioc 0 a, ENNReal.ofReal (inverseRoot d ω r)) < ∞ ↔
      (∫⁻ r in Ioc 0 b, ENNReal.ofReal (inverseRoot d ω r)) < ∞ := by
  have hbound : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      (∫⁻ r in Ioc 0 a, ENNReal.ofReal (inverseRoot d ω r)) < ∞ →
      (∫⁻ r in Ioc 0 b, ENNReal.ofReal (inverseRoot d ω r)) < ∞ := by
    intro a b ha hab hi
    have htail : (∫⁻ r in Ioc a b, ENNReal.ofReal (inverseRoot d ω r)) < ∞ := by
      have hh := setLIntegral_mono' (μ := volume) (s := Ioc a b) measurableSet_Ioc
        (f := fun r => ENNReal.ofReal (inverseRoot d ω r))
        (g := fun _ => ENNReal.ofReal (inverseRoot d ω a)) (fun r hr =>
          ENNReal.ofReal_le_ofReal (inverseRoot_antitone hd hm hz ha (ha.trans hr.1) hr.1.le))
      apply hh.trans_lt
      rw [setLIntegral_const, Real.volume_Ioc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have heq : Ioc (0 : ℝ) a ∪ Ioc a b = Ioc 0 b := Ioc_union_Ioc_eq_Ioc ha.le hab
    rw [← heq]
    exact (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hi,htail⟩)
  rcases le_total a b with hab | hba
  · exact ⟨hbound ha hab, fun h => (lintegral_mono_set (Ioc_subset_Ioc_right hab)).trans_lt h⟩
  · exact ⟨fun h => (lintegral_mono_set (Ioc_subset_Ioc_right hba)).trans_lt h, hbound hb hba⟩

private lemma integral_criterion_iff_series {d : ℕ} (hd : 0 < d) {ω : ℝ → ℝ}
    (hct : ContinuousOn ω (Ici 0)) (hm : StrictMonoOn ω (Ici 0))
    (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0) :
    (∫⁻ r in Ioc (0 : ℝ) 1, ENNReal.ofReal (inverseRoot d ω r)) = ∞ ↔
      ¬ Summable (fun n : ℕ => (2 : ℝ) ^ ((n : ℝ) / d) * dyadicRadius ω n) := by
  have h := (inverseRoot_integral_cutoff hd hm hz zero_lt_one (dyadicRadius_pos hct hm hc hz 0)).trans
    (dyadic_integral_series hd hct hm hc hz)
  simpa only [not_lt_top_iff] using not_congr h

private lemma modulus_lipschitz_on_bounded {d : ℕ} {ω : ℝ → ℝ}
    (hm : StrictMonoOn ω (Ici 0)) (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : Bornology.IsBounded A)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ x ∈ A, ∀ y ∈ A, |f x - f y| ≤ ω (dist x y)) :
    ∃ C : ℝ≥0, LipschitzOnWith C f A := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff.mp hA
  let R' := max R 1
  have hRp : 0 < R' := zero_lt_one.trans_le (le_max_right _ _)
  have hwp : 0 < ω R' := modulus_pos hm hz hRp
  refine ⟨NNReal.mk (ω R' / R') (div_pos hwp hRp).le, ?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.dist_eq]
  have hdR : dist x y ≤ R' := (hR hx hy).trans (le_max_left _ _)
  by_cases hxy : x = y
  · subst y
    simp
  · have hdist : 0 < dist x y := dist_pos.mpr hxy
    have h := modulus_slope_zero hc hz hdist hdR
    exact (hf x hx y hy).trans ((div_le_iff₀ hdist).mp h)

private lemma modulus_extension_closure {d : ℕ} {ω : ℝ → ℝ} (hct : ContinuousOn ω (Ici 0))
    (hm : StrictMonoOn ω (Ici 0)) (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : Bornology.IsBounded A)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ x ∈ A, ∀ y ∈ A, |f x - f y| ≤ ω (dist x y)) :
    ∃ g : EuclideanSpace ℝ (Fin d) → ℝ, Continuous g ∧ EqOn f g A ∧
      (∀ x ∈ closure A, ∀ y ∈ closure A, |g x - g y| ≤ ω (dist x y)) := by
  obtain ⟨C, hC⟩ := modulus_lipschitz_on_bounded hm hc hz hA hf
  obtain ⟨g, hg, he⟩ := hC.extend_real
  refine ⟨g, hg.continuous, he, ?_⟩
  have hωdist : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => ω (dist p.1 p.2)) :=
    hct.comp_continuous continuous_dist (fun p => dist_nonneg)
  have hclosed : IsClosed {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      |g p.1 - g p.2| ≤ ω (dist p.1 p.2)} := isClosed_le
        ((hg.continuous.comp continuous_fst).sub (hg.continuous.comp continuous_snd)).abs hωdist
  have hs : A ×ˢ A ⊆ {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      |g p.1 - g p.2| ≤ ω (dist p.1 p.2)} := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change |g x - g y| ≤ ω (dist x y)
    change x ∈ A at hx
    change y ∈ A at hy
    rw [← he hx, ← he hy]
    exact hf x hx y hy
  intro x hx y hy
  have hcl : (x,y) ∈ closure (A ×ˢ A) := by rw [closure_prod_eq]; exact ⟨hx,hy⟩
  have h : (x, y) ∈ {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      |g p.1 - g p.2| ≤ ω (dist p.1 p.2)} := closure_minimal hs hclosed hcl
  exact h

private noncomputable def cumulativeVolume (S : Set ℝ) (x : ℝ) : ℝ :=
  (volume (S ∩ Iic x)).toReal

private lemma cumulativeVolume_increment {S : Set ℝ} (hS : Bornology.IsBounded S) {x y : ℝ} (hxy : x ≤ y) :
    cumulativeVolume S y - cumulativeVolume S x = (volume (S ∩ Ioc x y)).toReal := by
  have hfin : volume (S ∩ Iic y) ≠ ∞ := (hS.subset inter_subset_left).measure_lt_top.ne
  have h := measureReal_inter_add_sdiff (μ := volume) (s := S ∩ Iic y) (t := Iic x)
    measurableSet_Iic hfin
  have h1 : (S ∩ Iic y) ∩ Iic x = S ∩ Iic x := by
    ext t
    simp only [mem_inter_iff, mem_Iic]
    constructor
    · exact fun ⟨⟨hS,hy⟩,hx⟩ => ⟨hS,hx⟩
    · exact fun ⟨hS,hx⟩ => ⟨⟨hS,hx.trans hxy⟩,hx⟩
  have h2 : (S ∩ Iic y) \ Iic x = S ∩ Ioc x y := by
    ext t
    simp only [Set.mem_sdiff, mem_inter_iff, mem_Iic, mem_Ioc, not_le]
    aesop
  rw [h1,h2] at h
  dsimp only [cumulativeVolume]
  change (volume (S ∩ Iic x)).toReal + (volume (S ∩ Ioc x y)).toReal =
    (volume (S ∩ Iic y)).toReal at h
  linarith

private lemma cumulativeVolume_lipschitz {S : Set ℝ} (hS : Bornology.IsBounded S) :
    LipschitzWith 1 (cumulativeVolume S) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  wlog hxy : x ≤ y generalizing x y
  · simpa only [dist_comm x y, dist_comm (cumulativeVolume S x) (cumulativeVolume S y)]
      using this y x (le_of_not_ge hxy)
  have h := cumulativeVolume_increment hS hxy
  have hnon := ENNReal.toReal_nonneg (a := volume (S ∩ Ioc x y))
  have hle := measureReal_mono (μ := volume) (show S ∩ Ioc x y ⊆ Ioc x y from inter_subset_right)
    (by simp)
  change (volume (S ∩ Ioc x y)).toReal ≤ (volume (Ioc x y)).toReal at hle
  rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hxy)] at hle
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub, NNReal.coe_one, one_mul]
  rw [abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ cumulativeVolume S y - cumulativeVolume S x), h]
  exact hle

private lemma cumulativeVolume_lower {S : Set ℝ} {a : ℝ} (ha : ∀ x ∈ S, a ≤ x) : cumulativeVolume S a = 0 := by
  have hs : S ∩ Iic a ⊆ {a} := by
    intro x hx
    exact le_antisymm hx.2 (ha x hx.1)
  have h := measure_mono_null hs (measure_singleton (μ := volume) a)
  simp only [cumulativeVolume, h, ENNReal.toReal_zero]

private lemma cumulativeVolume_upper {S : Set ℝ} {b : ℝ} (hb : ∀ x ∈ S, x ≤ b) :
    cumulativeVolume S b = (volume S).toReal := by
  rw [cumulativeVolume, inter_eq_left.mpr (show S ⊆ Iic b from fun x hx => hb x hx)]

private lemma cumulativeVolume_range {S : Set ℝ} (hS : IsCompact S) (hne : S.Nonempty) :
    Icc (0 : ℝ) (volume S).toReal ⊆ cumulativeVolume S '' S := by
  let a := sInf S
  let b := sSup S
  have ha : a ∈ S := hS.sInf_mem hne
  have hb : b ∈ S := hS.sSup_mem hne
  have hal : ∀ x ∈ S, a ≤ x := fun x hx => csInf_le hS.bddBelow hx
  have hbu : ∀ x ∈ S, x ≤ b := fun x hx => le_csSup hS.bddAbove hx
  have hab : a ≤ b := hal b hb
  have hga : cumulativeVolume S a = 0 := cumulativeVolume_lower hal
  have hgb : cumulativeVolume S b = (volume S).toReal := cumulativeVolume_upper hbu
  intro z hz
  have him := intermediate_value_Icc hab (cumulativeVolume_lipschitz hS.isBounded).continuous.continuousOn
  obtain ⟨x,hx,hgx⟩ := him (by simpa only [hga,hgb] using hz)
  by_cases hxS : x ∈ S
  · exact ⟨x,hxS,hgx⟩
  · let T := S ∩ Iic x
    have hT : IsCompact T := hS.inter_right isClosed_Iic
    have hTne : T.Nonempty := ⟨a,ha,hx.1⟩
    let y := sSup T
    have hyT : y ∈ T := hT.sSup_mem hTne
    have heq : S ∩ Iic y = S ∩ Iic x := by
      apply le_antisymm
      · exact inter_subset_inter_right S (Iic_subset_Iic.mpr hyT.2)
      · intro t ht
        exact ⟨ht.1,le_csSup hT.bddAbove ht⟩
    refine ⟨y,hyT.1,?_⟩
    rw [cumulativeVolume, heq]
    exact hgx

private lemma compact_image_to_interval {d : ℕ} {ω : ℝ → ℝ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g)
    (hmod : ∀ x ∈ K, ∀ y ∈ K, |g x - g y| ≤ ω (dist x y))
    (hpos : volume (g '' K) ≠ 0) :
    ∃ (c : ℝ) (F : ℝ → EuclideanSpace ℝ (Fin d)), 0 < c ∧
      Bornology.IsBounded (F '' Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |s - t| ≤ c * ω (dist (F s) (F t))) := by
  classical
  let S := g '' K
  have hS : IsCompact S := hK.image hg
  have hSne : S.Nonempty := by
    by_contra hn
    have he := not_nonempty_iff_eq_empty.mp hn
    exact hpos (by simp only [S,he,measure_empty])
  let l := (volume S).toReal
  have hl : 0 < l := ENNReal.toReal_pos hpos hS.measure_lt_top.ne
  have hex : ∀ t ∈ Icc (0 : ℝ) 1, ∃ x ∈ K, cumulativeVolume S (g x) = l * t := by
    intro t ht
    obtain ⟨z,hz,hzv⟩ := cumulativeVolume_range hS hSne
      (show l * t ∈ Icc 0 (volume S).toReal from ⟨mul_nonneg hl.le ht.1, mul_le_of_le_one_right hl.le ht.2⟩)
    obtain ⟨x,hx,hxz⟩ := hz
    exact ⟨x,hx, by rwa [hxz]⟩
  have hKn : K.Nonempty := by obtain ⟨z,x,hx,hxz⟩ := hSne; exact ⟨x,hx⟩
  let F := fun t => if ht : t ∈ Icc (0 : ℝ) 1 then (hex t ht).choose else hKn.choose
  have hFx : ∀ t ∈ Icc (0 : ℝ) 1, F t ∈ K ∧ cumulativeVolume S (g (F t)) = l * t := by
    intro t ht
    simp only [F,dite_eq_left ht]
    exact (hex t ht).choose_spec
  refine ⟨l⁻¹,F,inv_pos.mpr hl,hK.isBounded.subset ?_,?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact (hFx t ht).1
  · intro s hs t ht
    have h := (cumulativeVolume_lipschitz hS.isBounded).dist_le_mul (g (F s)) (g (F t))
    rw [(hFx s hs).2,(hFx t ht).2,Real.dist_eq,Real.dist_eq,← mul_sub,abs_mul,abs_of_pos hl,
      NNReal.coe_one,one_mul] at h
    have hh := h.trans (hmod (F s) (hFx s hs).1 (F t) (hFx t ht).1)
    have hh' := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hl.le)
    simpa only [← mul_assoc, inv_mul_cancel₀ hl.ne', one_mul] using hh'

private lemma modulus_scale_strictMono {ω : ℝ → ℝ} (hm : StrictMonoOn ω (Ici 0)) {c : ℝ} (hc : 0 < c) :
    StrictMonoOn (fun r => c * ω r) (Ici 0) := by
  intro x hx y hy hxy
  exact mul_lt_mul_of_pos_left (hm hx hy hxy) hc

private lemma modulus_scale_convex {ω : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici 0) ω) {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ (Ici 0) (fun r => c * ω r) := by
  exact hconv.smul hc

private lemma modulus_scale_ratio {d : ℕ} {ω : ℝ → ℝ}
    (hanti : AntitoneOn (fun r => ω r / r ^ d) (Ioi 0)) {c : ℝ} (hc : 0 ≤ c) :
    AntitoneOn (fun r => (c * ω r) / r ^ d) (Ioi 0) := by
  intro x hx y hy hxy
  simp only [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hanti hx hy hxy) hc

private lemma inverseRoot_scale {d : ℕ} {ω : ℝ → ℝ} {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ ω r) :
    inverseRoot d (fun r => c * ω r) r = c ^ (-(d : ℝ)⁻¹) * inverseRoot d ω r := by
  exact Real.mul_rpow hc hr

private lemma integral_scale_top {d : ℕ} {ω : ℝ → ℝ}
    (hm : StrictMonoOn ω (Ici 0)) (hz : ω 0 = 0) {c : ℝ} (hc : 0 < c)
    (hi : (∫⁻ r in Ioc (0 : ℝ) 1, ENNReal.ofReal (inverseRoot d ω r)) = ∞) :
    (∫⁻ r in Ioc (0 : ℝ) 1, ENNReal.ofReal (inverseRoot d (fun r => c * ω r) r)) = ∞ := by
  have hp : 0 < c ^ (-(d : ℝ)⁻¹) := Real.rpow_pos_of_pos hc _
  have heq : (∫⁻ r in Ioc (0 : ℝ) 1, ENNReal.ofReal (inverseRoot d (fun r => c * ω r) r)) =
      ENNReal.ofReal (c ^ (-(d : ℝ)⁻¹)) * ∫⁻ r in Ioc (0 : ℝ) 1, ENNReal.ofReal (inverseRoot d ω r) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [inverseRoot_scale hc.le (modulus_pos hm hz hr.1).le, ENNReal.ofReal_mul hp.le]
  rw [heq,hi,ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hp)]

private lemma bounded_modulus_image_null {d : ℕ} (hd : 2 ≤ d) {ω : ℝ → ℝ}
    (hct : ContinuousOn ω (Ici 0)) (hm : StrictMonoOn ω (Ici 0))
    (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0)
    (hanti : AntitoneOn (fun r => ω r / r ^ d) (Ioi 0))
    (hi : (∫⁻ r in Ioc (0 : ℝ) 1, ENNReal.ofReal (inverseRoot d ω r)) = ∞)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : Bornology.IsBounded A)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ x ∈ A, ∀ y ∈ A, |f x - f y| ≤ ω (dist x y)) : volume (f '' A) = 0 := by
  obtain ⟨g,hg,he,hmod⟩ := modulus_extension_closure hct hm hc hz hA hf
  have hsub : f '' A ⊆ g '' closure A := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,subset_closure hx,(he hx).symm⟩
  suffices hnull : volume (g '' closure A) = 0 from measure_mono_null hsub hnull
  by_contra hpos
  obtain ⟨c,F,hcpos,hFb,hF⟩ := compact_image_to_interval hA.isCompact_closure hg hmod hpos
  have hs := interval_embedding_dyadic_summable hd (hct.const_mul c)
    (modulus_scale_strictMono hm hcpos) (modulus_scale_convex hc hcpos.le) (by simp [hz])
    (modulus_scale_ratio hanti hcpos.le) hF hFb
  have hint := integral_scale_top hm hz hcpos hi
  have hns := (integral_criterion_iff_series (by omega : 0 < d) (hct.const_mul c)
    (modulus_scale_strictMono hm hcpos) (modulus_scale_convex hc hcpos.le) (by simp [hz])).mp hint
  exact hns hs

private lemma arbitrary_modulus_image_null {d : ℕ} (hd : 2 ≤ d) {ω : ℝ → ℝ}
    (hct : ContinuousOn ω (Ici 0)) (hm : StrictMonoOn ω (Ici 0))
    (hc : ConvexOn ℝ (Ici 0) ω) (hz : ω 0 = 0)
    (hanti : AntitoneOn (fun r => ω r / r ^ d) (Ioi 0))
    (hi : (∫⁻ r in Ioc (0 : ℝ) 1, ENNReal.ofReal (inverseRoot d ω r)) = ∞)
    (A : Set (EuclideanSpace ℝ (Fin d))) (f : A → ℝ)
    (hf : ∀ x y : A, |f x - f y| ≤ ω (dist x.val y.val)) : volume (range f) = 0 := by
  classical
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x => if hx : x ∈ A then f ⟨x,hx⟩ else 0
  let B := fun n : ℕ => A ∩ ball (0 : EuclideanSpace ℝ (Fin d)) n
  have hg : ∀ (x) (hx : x ∈ A), g x = f ⟨x,hx⟩ := by intro x hx; simp [g,hx]
  have hb : ∀ n, volume (g '' B n) = 0 := by
    intro n
    apply bounded_modulus_image_null hd hct hm hc hz hanti hi
      (isBounded_ball.subset inter_subset_right)
    intro x hx y hy
    rw [hg x hx.1,hg y hy.1]
    exact hf ⟨x,hx.1⟩ ⟨y,hy.1⟩
  have hsub : range f ⊆ ⋃ n : ℕ, g '' B n := by
    rintro z ⟨x,rfl⟩
    obtain ⟨n,hn⟩ := exists_nat_gt (dist x.val (0 : EuclideanSpace ℝ (Fin d)))
    refine mem_iUnion.mpr ⟨n,x.val,⟨x.property,hn⟩,?_⟩
    exact hg x.val x.property
  exact measure_mono_null hsub (measure_iUnion_null hb)

/-- Let `d ≥ 2` and let `ω` be continuous, strictly increasing and convex on `[0, ∞)`,
with `ω 0 = 0` and `ω r / r ^ d` antitone on `(0, ∞)`. The nonnegativity hypothesis
`_hnonneg` follows from strict increase and `ω 0 = 0` and is retained for fidelity to the source.

The integral of `ω(r)^(-1/d)` over `(0, 1]` diverges if and only if every `ω`-continuous
real-valued function on every subset `A` of Euclidean `d`-space has a range of Lebesgue outer
measure zero. The equivalence concerns this universal nullity property. A particular function,
such as a constant function, can have a null image even when the integral is finite.

This is Theorem 2 of Altaf and Csörnyei (2025). -/
public theorem null_image_iff_lintegral_inverse_power_eq_top (d : ℕ) (hd : 2 ≤ d) (ω : ℝ → ℝ)
    (hcontinuous : ContinuousOn ω (Set.Ici 0))
    (_hnonneg : ∀ r, 0 ≤ r → 0 ≤ ω r)
    (hstrict : StrictMonoOn ω (Set.Ici 0))
    (hconvex : ConvexOn ℝ (Set.Ici 0) ω)
    (hzero : ω 0 = 0)
    (hratio : AntitoneOn (fun r : ℝ => ω r / r ^ d) (Set.Ioi 0)) :
    (∀ (A : Set (EuclideanSpace ℝ (Fin d))) (f : A → ℝ),
      (∀ x y : A, |f x - f y| ≤ ω (dist x.val y.val)) →
        MeasureTheory.volume (Set.range f) = 0) ↔
      (∫⁻ r in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal ((ω r) ^ (-(d : ℝ)⁻¹))) = ∞ := by
  constructor
  · intro hnull
    by_contra hi
    have hs : Summable (fun n : ℕ => (2 : ℝ) ^ ((n : ℝ) / d) * dyadicRadius ω n) := by
      by_contra hns
      exact hi ((integral_criterion_iff_series (by omega : 0 < d) hcontinuous hstrict hconvex hzero).mpr hns)
    obtain ⟨A,f,hf,hpos⟩ := exists_positive_image_of_series (by omega : 0 < d)
      hcontinuous hstrict hconvex hzero hs
    exact hpos (hnull A f hf)
  · intro hi
    exact arbitrary_modulus_image_null hd hcontinuous hstrict hconvex hzero hratio hi

end MeasureTheory
