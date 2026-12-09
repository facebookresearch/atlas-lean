/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring


/-!
# Lookback time and radial comoving distance

Proves the redshift integral formulas and the strict comparison of lookback time with radial
comoving distance for a positive, continuously differentiable scale factor on an open interval,
normalized at reception, with positive expansion throughout the observation segment and `H`
representing that expansion in redshift coordinates. The speed of light is positive.

Sources: D. W. Hogg, *Distance measures in cosmology*, §4, Eq. (14), and §10, Eq. (29), with
`H(u) = H₀ E(u)`; D. Tong, *Cosmology*, §1.1.2 (the FRW metric) and §1.1.3 (redshift).
https://ned.ipac.caltech.edu/level5/Hogg/Hogg4.html
https://ned.ipac.caltech.edu/level5/Hogg/Hogg10.html
https://www.damtp.cam.ac.uk/user/tong/cosmo/cosmohtml/S1.html#SS1.SSS2
https://www.damtp.cam.ac.uk/user/tong/cosmo/cosmohtml/S1.html#SS1.SSS3
-/

namespace MathlibExt.Physics

open Set

/-- **Lookback time and comoving distance as redshift integrals.** In cosmic-time coordinates
for an FLRW spacetime, let the scale factor `a` be positive and continuously differentiable on
an open interval `I`, with `a t₀ = 1`. Let `tₑ ≤ t₀` lie in `I`, and suppose the expansion rate
`deriv a t / a t` is positive on `[tₑ, t₀]`. The function `H` expresses that same rate in
redshift coordinates: `H (1 / a t - 1) = deriv a t / a t`.

Let `c > 0` be the speed of light, and define the redshift `z t = 1 / a t - 1` and the integrals
`tL u = ∫₀ᵘ dv / ((1 + v) * H v)` and `DC u = c * ∫₀ᵘ dv / H v`. Then `z t₀ = 0`, and for each
`t ∈ [tₑ, t₀]`, setting `u = z t`, one has `0 ≤ u ≤ z tₑ`, `tL u = t₀ - t` (the elapsed cosmic
time) and `DC u = c * ∫ₜᵗ₀ dτ / a τ` (the radial comoving distance). Both integrals vanish at zero
redshift, and for every `u ∈ [0, z tₑ]` with `u > 0`, one has `c * tL u < DC u`.

The open model interval supplies ordinary derivatives at the endpoints of the observation
segment without imposing higher regularity. No spatial curvature or matter-content assumption
is made. The strict inequality is derived by comparing the integrands for positive redshift.

In Hogg's model, `H(u) = H₀ E(u)` with `E(u)² = Ω_M (1 + u)³ + Ω_k (1 + u)² + Ω_Λ`
(*Distance measures in cosmology*, §4); this statement allows an arbitrary positive expansion
history instead.

Sources: D. W. Hogg, *Distance measures in cosmology*, §4, Eq. (14), and §10, Eq. (29), with
`H(u) = H₀ E(u)`; D. Tong, *Cosmology*, §1.1.2 (the FRW metric) and §1.1.3 (redshift).
https://ned.ipac.caltech.edu/level5/Hogg/Hogg4.html
https://ned.ipac.caltech.edu/level5/Hogg/Hogg10.html
https://www.damtp.cam.ac.uk/user/tong/cosmo/cosmohtml/S1.html#SS1.SSS2
https://www.damtp.cam.ac.uk/user/tong/cosmo/cosmohtml/S1.html#SS1.SSS3 -/
public theorem lookback_time_comoving_distance (a H : ℝ → ℝ) (I : Set ℝ)
    {tₑ t₀ c : ℝ} (hI : IsOpen I) (hInterval : I.OrdConnected)
    (ha : ContDiffOn ℝ 1 a I) (ha_pos : ∀ t ∈ I, 0 < a t)
    (htₑ : tₑ ∈ I) (ht₀ : t₀ ∈ I) (ht : tₑ ≤ t₀) (ha₀ : a t₀ = 1)
    (hExpansion : ∀ t ∈ Icc tₑ t₀, 0 < deriv a t / a t)
    (hH : ∀ t ∈ Icc tₑ t₀, H (1 / a t - 1) = deriv a t / a t)
    (hc : 0 < c) :
    let z : ℝ → ℝ := fun t => 1 / a t - 1
    let tL : ℝ → ℝ := fun u => ∫ v in (0 : ℝ)..u, 1 / ((1 + v) * H v)
    let DC : ℝ → ℝ := fun u => c * ∫ v in (0 : ℝ)..u, 1 / H v
    z t₀ = 0 ∧
    (∀ t ∈ Icc tₑ t₀, z t ∈ Icc 0 (z tₑ) ∧
      t₀ - t = tL (z t) ∧ (c * ∫ τ in t..t₀, 1 / a τ) = DC (z t)) ∧
    tL 0 = 0 ∧ DC 0 = 0 ∧
    ∀ u ∈ Icc 0 (z tₑ), 0 < u → c * tL u < DC u
    := by
  let z : ℝ → ℝ := fun t => 1 / a t - 1
  let tL : ℝ → ℝ := fun u => ∫ v in (0 : ℝ)..u, 1 / ((1 + v) * H v)
  let DC : ℝ → ℝ := fun u => c * ∫ v in (0 : ℝ)..u, 1 / H v
  change z t₀ = 0 ∧ (∀ t ∈ Icc tₑ t₀, z t ∈ Icc 0 (z tₑ) ∧
    t₀ - t = tL (z t) ∧ (c * ∫ τ in t..t₀, 1 / a τ) = DC (z t)) ∧
    tL 0 = 0 ∧ DC 0 = 0 ∧ ∀ u ∈ Icc 0 (z tₑ), 0 < u → c * tL u < DC u
  have hsub : Icc tₑ t₀ ⊆ I := hInterval.out htₑ ht₀
  have hpos : ∀ t ∈ Icc tₑ t₀, 0 < a t := fun t ht => ha_pos t (hsub ht)
  have hda : ∀ t ∈ Icc tₑ t₀, HasDerivAt a (deriv a t) t := by
    intro t ht
    exact ((ha.differentiableOn one_ne_zero t (hsub ht)).differentiableAt
      (hI.mem_nhds (hsub ht))).hasDerivAt
  have hdpos : ∀ t ∈ Icc tₑ t₀, 0 < deriv a t := by
    intro t ht
    exact (div_pos_iff_of_pos_right (hpos t ht)).mp (hExpansion t ht)
  have hac : ContinuousOn a (Icc tₑ t₀) := ha.continuousOn.mono hsub
  have hmono : StrictMonoOn a (Icc tₑ t₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hac
    intro t ht
    exact hdpos t (interior_subset ht)
  have hz0 : z t₀ = 0 := by simp [z, ha₀]
  have hzanti : AntitoneOn z (Icc tₑ t₀) := by
    intro x hx y hy hxy
    exact sub_le_sub_right (one_div_le_one_div_of_le (hpos x hx)
      (hmono.monotoneOn hx hy hxy)) 1
  have hzbounds : ∀ t ∈ Icc tₑ t₀, z t ∈ Icc 0 (z tₑ) := by
    intro t ht'
    constructor
    · rw [← hz0]
      exact hzanti ht' ⟨ht, le_rfl⟩ ht'.2
    · exact hzanti ⟨le_rfl, ht⟩ ht' ht'.1
  let z' : ℝ → ℝ := fun t => -(deriv a t / a t ^ 2)
  have hdz : ∀ t ∈ Icc tₑ t₀, HasDerivAt z (z' t) t := by
    intro t ht'
    simpa [z, z', one_div, neg_div] using ((hda t ht').inv (hpos t ht').ne').sub_const 1
  have hzc : ContinuousOn z (Icc tₑ t₀) := fun t ht' =>
    (hdz t ht').continuousAt.continuousWithinAt
  have hz'nonpos : ∀ t ∈ Icc tₑ t₀, z' t ≤ 0 := by
    intro t ht'
    exact neg_nonpos.mpr (div_nonneg (hdpos t ht').le (sq_nonneg _))
  have hident : ∀ t ∈ Icc tₑ t₀,
      t₀ - t = tL (z t) ∧ (c * ∫ τ in t..t₀, 1 / a τ) = DC (z t) := by
    intro t ht'
    have hseg : Icc t t₀ ⊆ Icc tₑ t₀ := Icc_subset_Icc ht'.1 le_rfl
    have hseg' : uIcc t t₀ ⊆ Icc tₑ t₀ := by
      rw [uIcc_of_le ht'.2]
      exact hseg
    have hd : ∀ x ∈ Ioo (min t t₀) (max t t₀), HasDerivAt z (z' x) x := by
      intro x hx
      exact hdz x (hseg' (Ioo_subset_Icc_self hx))
    have hn : ∀ x ∈ Ioo (min t t₀) (max t t₀), z' x ≤ 0 := by
      intro x hx
      exact hz'nonpos x (hseg' (Ioo_subset_Icc_self hx))
    have hL := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
      (g := fun v => 1 / ((1 + v) * H v)) (hzc.mono hseg') hd hn
    have hD := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
      (g := fun v => 1 / H v) (hzc.mono hseg') hd hn
    have hLc : (∫ x in t..t₀, ((fun v => 1 / ((1 + v) * H v)) ∘ z) x * z' x) =
        ∫ x in t..t₀, (-1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      have hp := (hpos x (hseg' hx)).ne'
      have hdp := (hdpos x (hseg' hx)).ne'
      dsimp [z, z']
      rw [hH x (hseg' hx)]
      field_simp
      ring
    have hDc : (∫ x in t..t₀, ((fun v => 1 / H v) ∘ z) x * z' x) =
        ∫ x in t..t₀, -(1 / a x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      have hp := (hpos x (hseg' hx)).ne'
      have hdp := (hdpos x (hseg' hx)).ne'
      dsimp [z, z']
      rw [hH x (hseg' hx)]
      field_simp
    rw [hLc, hz0, intervalIntegral.integral_symm (0 : ℝ) (z t)] at hL
    rw [hDc, hz0, intervalIntegral.integral_symm (0 : ℝ) (z t),
      intervalIntegral.integral_neg] at hD
    constructor
    · dsimp [tL]
      simpa [intervalIntegral.integral_const] using congrArg Neg.neg hL
    · dsimp [DC]
      exact congrArg (c * ·) (neg_inj.mp hD)
  refine ⟨hz0, fun t ht' => ⟨hzbounds t ht', hident t ht'⟩, ?_, ?_, ?_⟩
  · simp [tL]
  · simp [DC]
  · intro u hu hu_pos
    have hu' : u ∈ Icc (z t₀) (z tₑ) := by simpa [hz0] using hu
    obtain ⟨t, ht', hzt⟩ := hzc.surjOn_Icc ⟨ht, le_rfl⟩ ⟨le_rfl, ht⟩ hu'
    have htt : t < t₀ := by
      apply lt_of_le_of_ne ht'.2
      intro heq
      subst t
      rw [hz0] at hzt
      exact (ne_of_gt hu_pos) hzt.symm
    have hseg : Icc t t₀ ⊆ Icc tₑ t₀ := Icc_subset_Icc ht'.1 le_rfl
    have hinv : ContinuousOn (fun x => 1 / a x) (Icc t t₀) :=
      continuousOn_const.div (hac.mono hseg) (fun x hx => (hpos x (hseg hx)).ne')
    have hlt : (∫ x in t..t₀, (1 : ℝ)) < ∫ x in t..t₀, 1 / a x := by
      apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        htt continuousOn_const hinv
      · intro x hx
        have hx' : x ∈ Icc tₑ t₀ := hseg ⟨hx.1.le, hx.2⟩
        have hxle : a x ≤ 1 := by simpa [ha₀] using hmono.monotoneOn hx' ⟨ht, le_rfl⟩ hx.2
        simpa using one_div_le_one_div_of_le (hpos x hx') hxle
      · refine ⟨t, ⟨le_rfl, htt.le⟩, ?_⟩
        have htlt : a t < 1 := by simpa [ha₀] using hmono ht' ⟨ht, le_rfl⟩ htt
        simpa using one_div_lt_one_div_of_lt (hpos t ht') htlt
    rw [← hzt, ← (hident t ht').1, ← (hident t ht').2]
    apply mul_lt_mul_of_pos_left _ hc
    simpa [intervalIntegral.integral_const] using hlt

end MathlibExt.Physics
