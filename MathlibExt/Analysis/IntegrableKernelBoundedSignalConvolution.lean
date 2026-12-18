/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Convolution of an integrable kernel with a bounded signal

For an integrable kernel `h : ℝ → 𝕜`, with `𝕜 = ℝ` or `ℂ`, and an almost everywhere strongly
measurable signal `u : ℝ → F` bounded by `K` almost everywhere, the convolution
`t ↦ ∫ τ, h τ • u (t - τ)` is defined at every time with norm at most `‖h‖₁ K`, is uniformly
continuous, does not depend on the representatives of `h` and `u`, is linear and time invariant in
`u`, and is causal when `h` vanishes almost everywhere on the negative half-line.

## Main results

* `integrable_kernel_bounded_signal_convolution_general`: these properties for a normed space `F`.
* `integrable_kernel_bounded_signal_convolution`: the same properties for a Banach space `F`.

## Implementation notes

After the change of variables `τ ↦ (t - s) + τ`, the distance between the values of the
convolution at `t` and `s` is at most `K` times the `L¹` distance between `h` and its translate by
`t - s`, which tends to `0` with `t - s` because translation acts continuously on `L¹`
(`Continuous.compMeasurePreservingLp`). This uniform continuity argument adapts the proof of
`uniformContinuous_convolution_integrable_bounded` in
`MathlibExt/MeasureTheory/ConvolutionIntegrableBoundedUniform.lean` to kernels with values in `𝕜`,
signals with values in `F` and an almost everywhere bound. Completeness of `F` is not used: in a
normed space that is not complete, the Bochner integral is `0`.
-/

@[expose] public section

open Filter MeasureTheory Set

namespace MathlibExt.Analysis.IntegrableKernelBoundedSignalConvolutionWanted

/-- **Convolution of an integrable kernel with a bounded signal in a normed space.** Let
$\mathbb{K}$ be $\mathbb{R}$ or $\mathbb{C}$ and let $F$ be a normed space over $\mathbb{K}$,
regarded also as a real normed space and not necessarily complete. Let
$h : \mathbb{R} \to \mathbb{K}$ be Lebesgue integrable, let $u : \mathbb{R} \to F$ be almost
everywhere strongly measurable, and let $K$ be a real number with $\|u(t)\| \le K$ for almost
every $t$. For $v : \mathbb{R} \to F$ write
$(h * v)(t) = \int_{\mathbb{R}} h(\tau)\, v(t - \tau)\, d\tau$, a Bochner integral for Lebesgue
measure, which is taken to be $0$ when $F$ is not complete. Then:

1. for every $t \in \mathbb{R}$ the function $\tau \mapsto h(\tau)\, u(t - \tau)$ is integrable,
   and $\|(h * u)(t)\| \le \|h\|_1 K$, where $\|h\|_1 = \int_{\mathbb{R}} |h(\tau)|\, d\tau$;
2. the function $h * u$ is uniformly continuous on $\mathbb{R}$;
3. if $h' : \mathbb{R} \to \mathbb{K}$ and $u' : \mathbb{R} \to F$ satisfy $h = h'$ and
   $u = u'$ almost everywhere, then $(h * u)(t) = (h' * u')(t)$ for every $t$;
4. if $c \in \mathbb{K}$ and $u_1, u_2 : \mathbb{R} \to F$ are almost everywhere strongly
   measurable, with real numbers $K_1, K_2$ such that $\|u_1(t)\| \le K_1$ and
   $\|u_2(t)\| \le K_2$ for almost every $t$, then
   $(h * (c u_1 + u_2))(t) = c\,(h * u_1)(t) + (h * u_2)(t)$ for every $t$;
5. for all $s, t \in \mathbb{R}$, the convolution of $h$ with the shifted signal
   $\sigma \mapsto u(\sigma - s)$, evaluated at $t$, equals $(h * u)(t - s)$;
6. if $h(\tau) = 0$ for almost every $\tau < 0$, then $(h * u)(t) = (h * u')(t)$ for every
   $t \in \mathbb{R}$ and every $u' : \mathbb{R} \to F$ with $u(\sigma) = u'(\sigma)$ for
   almost every $\sigma \le t$.

Source: derived here.
-/
theorem integrable_kernel_bounded_signal_convolution_general
    {𝕜 : Type*} [RCLike 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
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
  -- The reflection `τ ↦ t - τ` preserves Lebesgue measure.
  have hrefl (t : ℝ) : MeasurePreserving (fun τ : ℝ => t - τ) volume volume :=
    Measure.measurePreserving_sub_left volume t
  -- An essentially bounded signal, reflected at `t` and weighted by `h`, is integrable.
  have hint (v : ℝ → F) (C : ℝ) (hv : AEStronglyMeasurable v volume)
      (hC : ∀ᵐ t ∂volume, ‖v t‖ ≤ C) (t : ℝ) :
      Integrable (fun τ => h τ • v (t - τ)) volume :=
    hh.smul_bdd (f := fun τ => v (t - τ)) C
      (hv.comp_quasiMeasurePreserving (hrefl t).quasiMeasurePreserving)
      ((hrefl t).quasiMeasurePreserving.ae hC)
  refine ⟨hint u K hu hK, fun t => ?_, ?_, fun h' u' hh' hu' t => ?_,
    fun c u₁ u₂ K₁ K₂ hu₁ hK₁ hu₂ hK₂ t => ?_, fun s t => ?_, fun h0 t u' huu' => ?_⟩
  · -- The bound: `‖h τ • u (t - τ)‖ ≤ ‖h τ‖ * K` for almost every `τ`.
    calc ‖∫ τ, h τ • u (t - τ) ∂volume‖ ≤ ∫ τ, ‖h τ‖ * K ∂volume := by
          refine norm_integral_le_of_norm_le (hh.norm.mul_const K) ?_
          filter_upwards [(hrefl t).quasiMeasurePreserving.ae hK] with τ hτ
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left hτ (norm_nonneg _)
      _ = (∫ τ, ‖h τ‖ ∂volume) * K := integral_mul_const K _
  · -- Uniform continuity, from the continuity of translation on `L¹`.
    let L := hh.toL1 h
    let T : C(ℝ × ℝ, ℝ) := ⟨fun w => w.1 + w.2, continuous_fst.add continuous_snd⟩
    have hT (a : ℝ) : MeasurePreserving (T.curry a) volume volume :=
      measurePreserving_add_left volume a
    let S (a : ℝ) := Lp.compMeasurePreserving (T.curry a) (hT a) L
    have hS : Continuous S :=
      (continuous_const : Continuous fun _ : ℝ => L).compMeasurePreservingLp
        T.curry.continuous hT ENNReal.one_ne_top
    have hS_ae (a : ℝ) : (S a : ℝ → 𝕜) =ᵐ[volume] fun ρ => h (a + ρ) :=
      (Lp.coeFn_compMeasurePreserving L (hT a)).trans
        (hh.coeFn_toL1.comp_tendsto (hT a).quasiMeasurePreserving.tendsto_ae)
    have hnorm (a : ℝ) : ‖S a - L‖ = ∫ ρ, ‖h (a + ρ) - h ρ‖ ∂volume := by
      rw [L1.norm_eq_integral_norm]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (S a) L, hS_ae a, hh.coeFn_toL1] with ρ h₁ h₂ h₃
      change (S a - L) ρ = S a ρ - L ρ at h₁
      rw [h₁, h₂, h₃]
    -- The bound on the distance between two values depends only on their displacement.
    let D (a : ℝ) := ‖S a - L‖ * K
    have hD : Continuous D := (hS.sub continuous_const).norm.mul continuous_const
    have hD0 : D 0 = 0 := by simp [D, hnorm]
    have hdiff (x z : ℝ) :
        dist (∫ τ, h τ • u (x - τ) ∂volume) (∫ τ, h τ • u (z - τ) ∂volume) ≤ D (x - z) := by
      have hshift :
          ∫ τ, h τ • u (x - τ) ∂volume = ∫ ρ, h (x - z + ρ) • u (z - ρ) ∂volume := by
        have e := integral_add_left_eq_self (μ := volume) (fun τ => h τ • u (x - τ)) (x - z)
        simp only [show ∀ ρ : ℝ, x - (x - z + ρ) = z - ρ from fun ρ => by ring] at e
        exact e.symm
      have hint' : Integrable (fun ρ => h (x - z + ρ) • u (z - ρ)) volume :=
        (hh.comp_add_left (x - z)).smul_bdd (f := fun ρ => u (z - ρ)) K
          (hu.comp_quasiMeasurePreserving (hrefl z).quasiMeasurePreserving)
          ((hrefl z).quasiMeasurePreserving.ae hK)
      rw [dist_eq_norm, hshift, ← integral_sub hint' (hint u K hu hK z)]
      calc ‖∫ ρ, h (x - z + ρ) • u (z - ρ) - h ρ • u (z - ρ) ∂volume‖
          ≤ ∫ ρ, ‖h (x - z + ρ) - h ρ‖ * K ∂volume := by
            refine norm_integral_le_of_norm_le
              (((hh.comp_add_left (x - z)).sub hh).norm.mul_const K) ?_
            filter_upwards [(hrefl z).quasiMeasurePreserving.ae hK] with ρ hρ
            rw [← sub_smul, norm_smul]
            exact mul_le_mul_of_nonneg_left hρ (norm_nonneg _)
        _ = D (x - z) := by
            change _ = ‖S (x - z) - L‖ * K
            rw [hnorm, integral_mul_const]
    refine Metric.uniformContinuous_iff.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp
      (hD.continuousAt.eventually_lt continuousAt_const (hD0 ▸ hε))
    exact ⟨δ, hδ, fun x z hxz =>
      (hdiff x z).trans_lt (hδ' (by simpa only [dist_eq_norm, sub_zero] using hxz))⟩
  · -- Changing `h` or `u` on a null set changes the integrand on a null set.
    refine integral_congr_ae ?_
    filter_upwards [hh', (hrefl t).quasiMeasurePreserving.ae_eq_comp hu'] with τ h₁ h₂
    have h₂' : u (t - τ) = u' (t - τ) := h₂
    rw [h₁, h₂']
  · -- Linearity of the integral.
    calc ∫ τ, h τ • (c • u₁ + u₂) (t - τ) ∂volume
        = ∫ τ, (c • (h τ • u₁ (t - τ)) + h τ • u₂ (t - τ)) ∂volume := by
          refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
          simp only [Pi.add_apply, Pi.smul_apply, smul_add, smul_comm (h τ) c]
      _ = c • (∫ τ, h τ • u₁ (t - τ) ∂volume) + ∫ τ, h τ • u₂ (t - τ) ∂volume := by
          rw [integral_add ((hint u₁ K₁ hu₁ hK₁ t).fun_smul c) (hint u₂ K₂ hu₂ hK₂ t),
            integral_smul]
  · -- Time invariance: `t - τ - s = t - s - τ`.
    congr 1
    ext τ
    rw [sub_right_comm]
  · -- Causality: for `τ < 0` the kernel vanishes, and for `τ ≥ 0` the signals agree at `t - τ`.
    rw [ae_restrict_iff' measurableSet_Iio] at h0
    rw [ae_restrict_iff' measurableSet_Iic] at huu'
    refine integral_congr_ae ?_
    filter_upwards [h0, (hrefl t).quasiMeasurePreserving.ae huu'] with τ h₁ h₂
    rcases lt_or_ge τ 0 with hτ | hτ
    · rw [h₁ (mem_Iio.2 hτ), zero_smul, zero_smul]
    · rw [h₂ (mem_Iic.2 (sub_le_self t hτ))]

-- `[CompleteSpace F]` keeps the page's Banach-space hypothesis and is not used: this is
-- `integrable_kernel_bounded_signal_convolution_general` for a Banach space.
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
@[nolint unusedArguments]
theorem integrable_kernel_bounded_signal_convolution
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
            (∫ τ, h τ • u (t - τ) ∂volume) = ∫ τ, h τ • u' (t - τ) ∂volume) :=
  integrable_kernel_bounded_signal_convolution_general h u K hh hu hK

end MathlibExt.Analysis.IntegrableKernelBoundedSignalConvolutionWanted
