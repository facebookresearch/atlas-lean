/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Group.Integral

/-!
# Convolution of an integrable kernel with a bounded signal

The BIBO bound is the sufficient direction of the stability criterion in Vetterli,
Kovačević and Goyal, *Foundations of Signal Processing*, §4.3, Theorem 4.8.
The almost-everywhere and Banach-space formulation, uniform continuity, and causality
are proved here for the stated hypotheses.
-/

open MeasureTheory Filter Set
open scoped ENNReal

namespace MathlibExt.Analysis.IntegrableKernelBoundedSignalConvolutionWanted

private theorem integrable_smul_reflected
    {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {h : ℝ → 𝕜} {u : ℝ → F} {K : ℝ}
    (hh : Integrable h volume) (hu : AEStronglyMeasurable u volume)
    (hK : ∀ᵐ t ∂volume, ‖u t‖ ≤ K) (t : ℝ) :
    Integrable (fun τ => h τ • u (t - τ)) volume := by
  have ht := Measure.measurePreserving_sub_left volume t
  exact hh.smul_bdd K (hu.comp_measurePreserving ht) (ht.quasiMeasurePreserving.ae hK)

private theorem norm_convolution_le
    {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
    {h : ℝ → 𝕜} {u : ℝ → F} {K : ℝ}
    (hh : Integrable h volume) (hK : ∀ᵐ t ∂volume, ‖u t‖ ≤ K) (t : ℝ) :
    ‖∫ τ, h τ • u (t - τ) ∂volume‖ ≤ (∫ τ, ‖h τ‖ ∂volume) * K := by
  have ht := Measure.measurePreserving_sub_left volume t
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le (hh.norm.mul_const K)
  filter_upwards [ht.quasiMeasurePreserving.ae hK] with τ hτ
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left hτ (norm_nonneg _)

private theorem uniformContinuous_convolution
    {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
    [CompleteSpace F] {h : ℝ → 𝕜} {u : ℝ → F} {K : ℝ}
    (hh : Integrable h volume) (hu : AEStronglyMeasurable u volume)
    (hK : ∀ᵐ t ∂volume, ‖u t‖ ≤ K) :
    UniformContinuous (fun t => ∫ τ, h τ • u (t - τ) ∂volume) := by
  let C (t : ℝ) := ∫ τ, h τ • u (t - τ) ∂volume
  let H : Lp 𝕜 1 (volume : Measure ℝ) := hh.toL1 h
  have htranslate (s : ℝ) : Integrable (fun τ => h (s + τ)) volume :=
    (measurePreserving_add_left volume s).integrable_comp_of_integrable hh
  have hdist (s : ℝ) :
      dist (DomAddAct.mk s +ᵥ H) H = ∫ τ, ‖h (s + τ) - h τ‖ ∂volume := by
    have hmem := memLp_one_iff_integrable.mpr hh
    have hmem' := memLp_one_iff_integrable.mpr (htranslate s)
    have heq : DomAddAct.mk s +ᵥ H = hmem'.toLp (fun τ => h (s + τ)) :=
      DomAddAct.mk_vadd_toLp s hmem
    rw [L1.dist_eq_integral_dist, heq]
    apply integral_congr_ae
    filter_upwards [hmem'.coeFn_toLp, hmem.coeFn_toLp] with τ hτ' hτ
    change dist (hmem'.toLp (fun a => h (s + a)) τ) (hmem.toLp h τ) = _
    rw [hτ', hτ, dist_eq_norm]
  -- Reflect the integration variable so that only the kernel changes under a time shift.
  have hreflect (t : ℝ) : C t = ∫ σ, h (t - σ) • u σ ∂volume := by
    rw [← integral_sub_left_eq_self (fun σ => h (t - σ) • u σ) volume t]
    simp [C]
  have hreflect_int (t : ℝ) : Integrable (fun σ => h (t - σ) • u σ) volume := by
    simpa only [Function.comp_def, sub_sub_cancel] using
      (Measure.measurePreserving_sub_left volume t).integrable_comp_of_integrable
        (integrable_smul_reflected hh hu hK t)
  have hdiff (x y : ℝ) :
      C x - C y = ∫ τ, (h ((x - y) + τ) - h τ) • u (y - τ) ∂volume := by
    rw [hreflect x, hreflect y, ← integral_sub (hreflect_int x) (hreflect_int y),
      ← integral_sub_left_eq_self (fun τ => (h ((x - y) + τ) - h τ) • u (y - τ)) volume y]
    apply integral_congr_ae
    exact .of_forall fun σ => by
      have harg : x - y + (y - σ) = x - σ := by
        rw [sub_eq_add_neg y σ, ← add_assoc, sub_add_cancel, sub_eq_add_neg]
      simp [harg, sub_smul]
  let B (s : ℝ) := dist (DomAddAct.mk s +ᵥ H) H * K
  have hbound (x y : ℝ) : dist (C x) (C y) ≤ B (x - y) := by
    change dist (C x) (C y) ≤ dist (DomAddAct.mk (x - y) +ᵥ H) H * K
    rw [dist_eq_norm, hdiff, hdist]
    exact norm_convolution_le ((htranslate (x - y)).sub hh) hK y
  let : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  have hmk : Continuous (fun s : ℝ => DomAddAct.mk s) := AddOpposite.continuous_op
  have hB : Continuous B := ((hmk.vadd continuous_const).dist continuous_const).mul continuous_const
  have hB0 : B 0 = 0 := by simp [B, DomAddAct.mk_zero]
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hB.continuousAt ε hε
  refine ⟨δ, hδ, fun x y hxy => (hbound x y).trans_lt ?_⟩
  have hs : dist (x - y) 0 < δ := by simpa [dist_eq_norm] using hxy
  apply (le_abs_self (B (x - y))).trans_lt
  simpa only [Real.dist_eq, hB0, sub_zero] using hclose hs

/-- **Convolution of an integrable kernel with a bounded signal** (Vetterli, Kovačević and
Goyal, *Foundations of Signal Processing*, Cambridge University Press, 2014, Section 4.3,
Theorem 4.8 on BIBO stability; `https://fourierandwavelets.org/FSP_v1.1_2014.pdf`).

Let `𝕜` be `ℝ` or `ℂ` (as `RCLike 𝕜`) and `F` a Banach space over `𝕜`. Let `h : ℝ → 𝕜`
be Lebesgue integrable and `u : ℝ → F` almost-everywhere strongly measurable with
`‖u t‖ ≤ K` for almost every `t`. Then the Bochner convolution
`(h * u) t = ∫ τ, h τ • u (t - τ)` is defined at every `t` with
`‖(h * u) t‖ ≤ (∫ τ, ‖h τ‖) * K`, so `u ↦ h * u` is bounded-input bounded-output
stable with gain at most `‖h‖₁`; it is uniformly continuous; it is unchanged when `h`
or `u` is modified on a null set; it is linear in `u` and commutes with time shifts;
and when `h` vanishes almost everywhere on `(-∞, 0)`, `(h * u) t` depends only on the
values of `u` on `(-∞, t]`.

"Strongly measurable" is stated as `AEStronglyMeasurable` (the almost-everywhere sense,
stable under almost-everywhere equality, as the independence-of-representatives clause
requires). -/
public theorem integrable_kernel_bounded_signal_convolution
    {𝕜 : Type*} [RCLike 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
    [CompleteSpace F]
    (h : ℝ → 𝕜) (u : ℝ → F) (K : ℝ)
    (hh : Integrable h volume)
    (hu : AEStronglyMeasurable u volume)
    (hK : ∀ᵐ t ∂volume, ‖u t‖ ≤ K) :
    (∀ t : ℝ, Integrable (fun τ => h τ • u (t - τ)) volume)
      ∧ (∀ t : ℝ, ‖∫ τ, h τ • u (t - τ) ∂volume‖ ≤ (∫ τ, ‖h τ‖ ∂volume) * K)
      ∧ UniformContinuous (fun t => ∫ τ, h τ • u (t - τ) ∂volume)
      ∧ (∀ (h' : ℝ → 𝕜) (u' : ℝ → F), h =ᵐ[volume] h' → u =ᵐ[volume] u' →
          ∀ t : ℝ, (∫ τ, h τ • u (t - τ) ∂volume)
            = ∫ τ, h' τ • u' (t - τ) ∂volume)
      ∧ (∀ (c : 𝕜) (u₁ u₂ : ℝ → F) (K₁ K₂ : ℝ),
          AEStronglyMeasurable u₁ volume → (∀ᵐ t ∂volume, ‖u₁ t‖ ≤ K₁) →
          AEStronglyMeasurable u₂ volume → (∀ᵐ t ∂volume, ‖u₂ t‖ ≤ K₂) →
          ∀ t : ℝ, (∫ τ, h τ • (c • u₁ + u₂) (t - τ) ∂volume)
            = c • (∫ τ, h τ • u₁ (t - τ) ∂volume)
              + ∫ τ, h τ • u₂ (t - τ) ∂volume)
      ∧ (∀ (s t : ℝ), (∫ τ, h τ • u (t - τ - s) ∂volume)
          = ∫ τ, h τ • u (t - s - τ) ∂volume)
      ∧ ((∀ᵐ τ ∂(volume.restrict (Iio (0 : ℝ))), h τ = 0) →
          ∀ (t : ℝ) (u' : ℝ → F),
            (∀ᵐ σ ∂(volume.restrict (Iic t)), u σ = u' σ) →
            (∫ τ, h τ • u (t - τ) ∂volume) = ∫ τ, h τ • u' (t - τ) ∂volume) := by
  refine ⟨integrable_smul_reflected hh hu hK, norm_convolution_le hh hK,
    uniformContinuous_convolution hh hu hK, ?_, ?_, ?_, ?_⟩
  · intro h' u' hheq hueq t
    apply integral_congr_ae
    have ht := Measure.measurePreserving_sub_left volume t
    filter_upwards [hheq, ht.quasiMeasurePreserving.ae hueq] with τ hhτ huτ
    rw [hhτ, huτ]
  · intro c u₁ u₂ K₁ K₂ hu₁ hK₁ hu₂ hK₂ t
    have h₁ : Integrable (fun τ => c • (h τ • u₁ (t - τ))) volume :=
      (integrable_smul_reflected hh hu₁ hK₁ t).smul c
    have h₂ := integrable_smul_reflected hh hu₂ hK₂ t
    calc
      _ = ∫ τ, (c • (h τ • u₁ (t - τ)) + h τ • u₂ (t - τ)) ∂volume := by
        apply integral_congr_ae
        exact .of_forall fun τ => by simp [smul_add, smul_comm (h τ) c]
      _ = _ := by rw [integral_add h₁ h₂, integral_smul]
  · intro s t
    simp only [sub_right_comm t]
  · intro hcausal t u' hpast
    have ht := Measure.measurePreserving_sub_left volume t
    have hpast' := ht.quasiMeasurePreserving.ae ((ae_restrict_iff' measurableSet_Iic).mp hpast)
    apply integral_congr_ae
    filter_upwards [(ae_restrict_iff' measurableSet_Iio).mp hcausal, hpast'] with τ hz heq
    by_cases hτ : τ < 0
    · simp [hz hτ]
    · rw [heq (sub_le_self _ (le_of_not_gt hτ))]

end MathlibExt.Analysis.IntegrableKernelBoundedSignalConvolutionWanted
