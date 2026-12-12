/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The betatron two-to-one condition

Let `T > 0`. The axial field is continuously differentiable on `[0, ∞) × [0, T]`,
and the azimuthal field on `(0, ∞) × [0, T]`; they satisfy Faraday's law and the
weighted axis limit. At every positive radius, the induced field is determined by the
mean-field derivative within `[0, T]`. For a positive orbit radius, nonzero charge, and
continuously differentiable momentum obeying the tangential law, the initial orbit
condition and the two-to-one field increments characterize persistence of the orbit.
The radial-force equivalence requires nonzero velocity. The proof integrates Faraday's
law at interior times, extends the derivative identity to the endpoints by continuity,
and uses conservation of the momentum–flux combination.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Section 17-3, Eqs. (17.4)–(17.12).
-/

open Set Filter Topology

namespace MathlibExt.Physics

private theorem mean_field_hasDerivAt {T : ℝ} (B E : ℝ → ℝ → ℝ)
    (hB : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => B p.1 p.2) (Ici 0 ×ˢ Icc 0 T))
    (hE : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => E p.1 p.2) (Ioi 0 ×ˢ Icc 0 T))
    (hFaraday : ∀ r : ℝ, 0 < r → ∀ t ∈ Icc 0 T,
      1 / r * deriv (fun s => s * E s t) r = -derivWithin (fun u => B r u) (Icc 0 T) t)
    (hAxis : ∀ t ∈ Icc 0 T, Tendsto (fun r => r * E r t) (𝓝[>] 0) (𝓝 0))
    {r t : ℝ} (hr : 0 < r) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun u => 2 / r ^ 2 * ∫ s in (0 : ℝ)..r, s * B s u)
      (-2 / r * E r t) t := by
  have ht' : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have hBi : ContDiffOn ℝ 1 (Function.uncurry B) (Ici 0 ×ˢ Ioo 0 T) :=
    hB.mono (prod_mono_right Ioo_subset_Icc_self)
  have hD : ContinuousOn (fun z : ℝ × ℝ => fderiv ℝ (B z.1) z.2)
      (Ici 0 ×ˢ Ioo 0 T) := (hBi.fderiv_right isOpen_Ioo (n := 0)).continuousOn
  have hDs : ContinuousOn (fun s => fderiv ℝ (B s) t) (Ici 0) :=
    hD.comp (f := fun s : ℝ => (s, t)) (by fun_prop) (fun s hs => ⟨hs, ht⟩)
  have hdi : ContinuousOn (fun s => s * deriv (B s) t) (Ici 0) :=
    continuousOn_id.mul (hDs.clm_apply continuousOn_const)
  have hEi : ContDiffOn ℝ 1 (fun s => E s t) (Ioi 0) :=
    hE.comp (f := fun s : ℝ => (s, t)) (by fun_prop) (fun s hs => ⟨hs, ht'⟩)
  have hEd : ∀ s ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (fun s => s * E s t) s := by
    intro s hs
    exact differentiableAt_id.mul ((hEi.differentiableOn_one s hs).differentiableAt
      (isOpen_Ioi.mem_nhds hs))
  have hrad : ∀ s ∈ Ioo (0 : ℝ) r,
      HasDerivAt (fun s => s * E s t) (-s * deriv (B s) t) s := by
    intro s hs
    have hf := hFaraday s hs.1 t ht'
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)] at hf
    have heq : deriv (fun s => s * E s t) s = -s * deriv (B s) t := by
      field_simp [ne_of_gt hs.1] at hf
      nlinarith [hf]
    rw [← heq]
    exact (hEd s hs.1).hasDerivAt
  have hflux := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hr hrad
    (by
      refine (hdi.mono (t := uIcc (0 : ℝ) r)
        (fun s hs => (uIcc_of_le hr.le ▸ hs).1)).intervalIntegrable.neg.congr ?_
      intro s _hs
      change -(s * deriv (B s) t) = -s * deriv (B s) t
      ring)
    (hAxis t ht')
    (((hEd r hr).continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
  have hflux' : (∫ s in (0 : ℝ)..r, s * deriv (B s) t) = -r * E r t := by
    simpa only [neg_mul, intervalIntegral.integral_neg, sub_zero, neg_neg] using
      congrArg Neg.neg hflux
  have hF : ContDiffOn ℝ 1 (fun z : ℝ × ℝ => z.2 * B z.2 z.1)
      (Ioo 0 T ×ˢ uIcc (0 : ℝ) r) := by
    refine contDiffOn_snd.mul (hB.comp (f := fun z : ℝ × ℝ => (z.2, z.1)) (by fun_prop) ?_)
    intro z hz
    exact ⟨(uIcc_of_le hr.le ▸ hz.2).1, Ioo_subset_Icc_self hz.1⟩
  have hFI := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := MeasureTheory.volume) (f := fun u s : ℝ => s * B s u) (a := 0) (b := r)
    (Ioo_mem_nhds ht.1 ht.2) hF
  have hFD : ContinuousOn (fun z : ℝ × ℝ =>
      fderiv ℝ (fun u => z.2 * B z.2 u) z.1)
      (Ioo 0 T ×ˢ uIcc (0 : ℝ) r) :=
    (hF.fderiv_left (f := fun u s : ℝ => s * B s u) isOpen_Ioo (n := 0)).continuousOn
  have hFDs : ContinuousOn (fun s => fderiv ℝ (fun u => s * B s u) t)
      (uIcc (0 : ℝ) r) := hFD.comp (f := fun s : ℝ => (t, s)) (by fun_prop) (fun s hs => ⟨ht, hs⟩)
  have hFI' : HasDerivAt (fun u => ∫ s in (0 : ℝ)..r, s * B s u)
      (∫ s in (0 : ℝ)..r, s * deriv (B s) t) t := by
    convert hFI.hasDerivAt using 1
    rw [ContinuousLinearMap.intervalIntegral_apply hFDs.intervalIntegrable]
    apply intervalIntegral.integral_congr
    intro s hs
    have hBs : DifferentiableAt ℝ (B s) t :=
      ((hBi.differentiableOn_one.comp (f := fun u : ℝ => (s, u)) (by fun_prop)
        (fun u hu => ⟨(uIcc_of_le hr.le ▸ hs).1, hu⟩)) t ht).differentiableAt
        (Ioo_mem_nhds ht.1 ht.2)
    exact (hBs.hasDerivAt.const_mul s).deriv.symm
  convert hFI'.const_mul (2 / r ^ 2) using 1
  rw [hflux']
  field_simp

private theorem mean_field_hasDerivWithinAt {T : ℝ} (hT : 0 < T) (B E : ℝ → ℝ → ℝ)
    (hB : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => B p.1 p.2) (Ici 0 ×ˢ Icc 0 T))
    (hE : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => E p.1 p.2) (Ioi 0 ×ˢ Icc 0 T))
    (hFaraday : ∀ r : ℝ, 0 < r → ∀ t ∈ Icc 0 T,
      1 / r * deriv (fun s => s * E s t) r = -derivWithin (fun u => B r u) (Icc 0 T) t)
    (hAxis : ∀ t ∈ Icc 0 T, Tendsto (fun r => r * E r t) (𝓝[>] 0) (𝓝 0))
    {r t : ℝ} (hr : 0 < r) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun u => 2 / r ^ 2 * ∫ s in (0 : ℝ)..r, s * B s u)
      (-2 / r * E r t) (Icc 0 T) t := by
  let F : ℝ → ℝ := fun u => 2 / r ^ 2 * ∫ s in (0 : ℝ)..r, s * B s u
  let D : ℝ → ℝ := fun u => -2 / r * E r u
  have hBc : Continuous (fun z : Icc (0 : ℝ) T × ℝ => z.2 * B (max z.2 0) z.1) := by
    refine continuous_snd.mul (hB.continuousOn.comp_continuous
      (f := fun z : Icc (0 : ℝ) T × ℝ => (max z.2 0, (z.1 : ℝ))) (by fun_prop) ?_)
    intro z
    exact ⟨le_max_right _ _, z.1.property⟩
  have hIc := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := MeasureTheory.volume)
    (f := fun u : Icc (0 : ℝ) T => fun s : ℝ => s * B (max s 0) u) hBc 0 r
  have hFc : ContinuousOn F (Icc 0 T) := by
    apply continuousOn_const.mul
    apply continuousOn_iff_continuous_domRestrict.mpr
    convert hIc using 1
    ext u
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp only
    rw [max_eq_left (uIcc_of_le hr.le ▸ hs).1]
  have hDc : ContinuousOn D (Icc 0 T) := continuousOn_const.mul
    (hE.continuousOn.comp (f := fun u : ℝ => (r, u)) (by fun_prop) (fun u hu => ⟨hr, hu⟩))
  have hFd : ∀ u ∈ Ioo (0 : ℝ) T, HasDerivAt F (D u) u :=
    fun u hu => mean_field_hasDerivAt B E hB hE hFaraday hAxis hr hu
  have hdiff : DifferentiableOn ℝ F (Ioo 0 T) :=
    fun u hu => (hFd u hu).differentiableAt.differentiableWithinAt
  have hder : EqOn (deriv F) D (Ioo 0 T) := fun u hu => (hFd u hu).deriv
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · subst t
    refine (hasDerivWithinAt_Ici_of_tendsto_deriv hdiff
      ((hFc 0 ⟨le_rfl, hT.le⟩).mono Ioo_subset_Icc_self) (Ioo_mem_nhdsGT hT) ?_).mono
      Icc_subset_Ici_self
    refine ((hDc 0 ⟨le_rfl, hT.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hT)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hT] with u hu using (hder hu).symm
  · rcases eq_or_lt_of_le ht.2 with h1 | h1
    · subst t
      refine (hasDerivWithinAt_Iic_of_tendsto_deriv hdiff
        ((hFc T ⟨hT.le, le_rfl⟩).mono Ioo_subset_Icc_self) (Ioo_mem_nhdsLT hT) ?_).mono
        Icc_subset_Iic_self
      refine ((hDc T ⟨hT.le, le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLT hT)).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hT] with u hu using (hder hu).symm
    · exact (hFd t ⟨h0, h1⟩).hasDerivWithinAt

/-- Let `T > 0` and let `B r t` be the axial magnetic field `B_z (r, t)` in the plane `z = 0`,
continuously differentiable on `[0, ∞) × [0, T]`, and `E r t` the azimuthal induced field
`E_φ (r, t)`, continuously differentiable on `(0, ∞) × [0, T]`. They satisfy the `z`-component of
Faraday's law `(1 / r) * ∂ᵣ (r * E r t) = -∂ₜ B r t` for `r > 0` and `t ∈ [0, T]`, and regularity at
the axis, `r * E r t → 0` as `r → 0⁺`. (Time derivatives are within `[0, T]`.) With the mean field
over the disk of radius `r`, `Bav r t = (2 / r ^ 2) * ∫ s in 0..r, s * B s t`:

1. `E r t = -(r / 2) * ∂ₜ Bav r t` for `r > 0` and `t ∈ [0, T]`;
2. fix `r₀ > 0` and a charge `q ≠ 0`, and let `p`, the azimuthal momentum of a particle on
   the circle `r = r₀`, be continuously differentiable on `[0, T]` with `p' t = q * E r₀ t` for all
   `t ∈ [0, T]`. For a nonzero azimuthal velocity `v`, the circle is an orbit of the radial
   Lorentz-force balance at time `t`, namely `-p t * v / r₀ = q * v * B r₀ t` (the momentum turns at
   the rate `-p t * v / r₀`, which the radial force `q * v * B r₀ t` supplies), exactly when
   `p t = -q * r₀ * B r₀ t`, for every `t ∈ [0, T]`; the nonzero velocity is needed, since at rest
   with `p t = 0` and `B r₀ t ≠ 0` the radial equation reads `0 = 0` but the momentum equality
   fails. This momentum equality, the orbit condition, holds for all `t ∈ [0, T]` if and only if it
   holds at `t = 0` and `B r₀ t - B r₀ 0 = (1 / 2) * (Bav r₀ t - Bav r₀ 0)` for all `t ∈ [0, T]`.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Section 17-3, Eqs. (17.4)–(17.12). -/
public theorem betatron_condition {T : ℝ} (hT : 0 < T) (B E : ℝ → ℝ → ℝ)
    (hB : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => B p.1 p.2) (Ici 0 ×ˢ Icc 0 T))
    (hE : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => E p.1 p.2) (Ioi 0 ×ˢ Icc 0 T))
    (hFaraday : ∀ r : ℝ, 0 < r → ∀ t ∈ Icc 0 T,
      1 / r * deriv (fun s => s * E s t) r = -derivWithin (fun u => B r u) (Icc 0 T) t)
    (hAxis : ∀ t ∈ Icc 0 T, Tendsto (fun r => r * E r t) (𝓝[>] 0) (𝓝 0)) :
    let Bav : ℝ → ℝ → ℝ := fun r t => 2 / r ^ 2 * ∫ s in (0 : ℝ)..r, s * B s t
    (∀ r : ℝ, 0 < r → ∀ t ∈ Icc 0 T,
      E r t = -(r / 2) * derivWithin (fun u => Bav r u) (Icc 0 T) t) ∧
    ∀ (r₀ q : ℝ) (p : ℝ → ℝ), 0 < r₀ → q ≠ 0 → ContDiffOn ℝ 1 p (Icc 0 T) →
      (∀ t ∈ Icc 0 T, derivWithin p (Icc 0 T) t = q * E r₀ t) →
      (∀ t ∈ Icc 0 T, ∀ v : ℝ, v ≠ 0 →
        (-p t * v / r₀ = q * v * B r₀ t ↔ p t = -q * r₀ * B r₀ t)) ∧
      ((∀ t ∈ Icc 0 T, p t = -q * r₀ * B r₀ t) ↔
        (p 0 = -q * r₀ * B r₀ 0 ∧
          ∀ t ∈ Icc 0 T, B r₀ t - B r₀ 0 = 1 / 2 * (Bav r₀ t - Bav r₀ 0)))
    := by
  dsimp only
  let Bav : ℝ → ℝ → ℝ := fun r t => 2 / r ^ 2 * ∫ s in (0 : ℝ)..r, s * B s t
  have hBav : ∀ r : ℝ, 0 < r → ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (Bav r) (-2 / r * E r t) (Icc 0 T) t :=
    fun r hr t ht => mean_field_hasDerivWithinAt hT B E hB hE hFaraday hAxis hr ht
  constructor
  · intro r hr t ht
    rw [(hBav r hr t ht).derivWithin (uniqueDiffOn_Icc hT t ht)]
    field_simp
  · intro r₀ q p hr hq hp hTangential
    have hrne : r₀ ≠ 0 := ne_of_gt hr
    constructor
    · intro t ht v hv
      constructor
      · intro h
        apply (mul_right_cancel₀ hv)
        apply (div_left_inj₀ hrne).mp
        field_simp at h ⊢
        nlinarith [h]
      · intro h
        rw [h]
        field_simp
    · have hcons : ∀ t ∈ Icc 0 T,
          p t + (q * r₀ / 2) * Bav r₀ t = p 0 + (q * r₀ / 2) * Bav r₀ 0 := by
        let f : ℝ → ℝ := fun t => p t + (q * r₀ / 2) * Bav r₀ t
        have hdf : ∀ t ∈ Icc 0 T, HasDerivWithinAt f 0 (Icc 0 T) t := by
          intro t ht
          have hdp := (hp.differentiableOn_one t ht).hasDerivWithinAt
          rw [hTangential t ht] at hdp
          convert hdp.add ((hBav r₀ hr t ht).const_mul (q * r₀ / 2)) using 1
          field_simp
          ring
        exact eq_of_derivWithin_eq
          (fun t ht => (hdf t ht).differentiableWithinAt) (differentiableOn_const _)
          (fun t ht => by
            have ht' := Ico_subset_Icc_self ht
            rw [(hdf t ht').derivWithin (uniqueDiffOn_Icc hT t ht')]
            exact ((hasDerivWithinAt_const t (Icc 0 T)
              (p 0 + (q * r₀ / 2) * Bav r₀ 0)).derivWithin
              (uniqueDiffOn_Icc hT t ht')).symm)
          rfl
      constructor
      · intro h
        refine ⟨h 0 ⟨le_rfl, hT.le⟩, ?_⟩
        intro t ht
        have hc := hcons t ht
        rw [h t ht, h 0 ⟨le_rfl, hT.le⟩] at hc
        have hn : q * r₀ ≠ 0 := mul_ne_zero hq hrne
        apply (mul_left_cancel₀ hn)
        nlinarith [hc]
      · rintro ⟨h0, hinc⟩ t ht
        have hc := hcons t ht
        rw [h0] at hc
        have hi : B r₀ t - B r₀ 0 = 1 / 2 * (Bav r₀ t - Bav r₀ 0) := hinc t ht
        nlinarith [congrArg (fun x : ℝ => q * r₀ * x) hi]

end MathlibExt.Physics
