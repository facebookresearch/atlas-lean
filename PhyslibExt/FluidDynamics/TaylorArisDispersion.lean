/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.FluidDynamics.LaminarFlowPorts
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

public section

/-!
# Taylor–Aris dispersion in a circular tube

## i. Overview

The weighted cross-sectional flux of every normalized radial corrector gives the
long-time dispersion coefficient for the existing circular-pipe Poiseuille flow.
The proof constructs a polynomial corrector and recovers every corrector up to a
constant from its differential equation, then evaluates the flux and energy integrals.

## ii. Key results

- `WantedExt.Chemistry.taylorAris_dispersion`: existence, universal gradient, flux/energy
  identity, dispersion coefficient, enhancement signs, and flow reversal.

## iii. Table of contents

- `correction` and `gradient`: the polynomial
  corrector and its gradient.
- `correction_deriv` and `gradient_deriv`:
  their derivative identities.
- `polynomial_mean`, `correction_mean`,
  `correction_flux`, and `gradient_energy`:
  the weighted polynomial integrals.
- `equal_up_to_constant`, `corrector_gradient`,
  and `corrector_constant`: recovery of every corrector on the closed interval.

## iv. References

R. Aris, *On the dispersion of a solute in a fluid flowing through a tube*,
Proceedings of the Royal Society A 235 (1956), 67–77,
https://doi.org/10.1098/rspa.1956.0065; H. S. Fogler, *Elements of Chemical Reaction
Engineering*, 5th ed., §18.4.4, Eq. (18-33).
-/

open Set

namespace PhyslibExt.Chemistry

/-- The polynomial radial corrector `WantedExt.Chemistry.correction`. -/
private noncomputable def correction (R D U r : ℝ) : ℝ :=
  U * R ^ 2 / (12 * D) - U * r ^ 2 / (4 * D) + U * r ^ 4 / (8 * D * R ^ 2)

/-- The radial derivative `WantedExt.Chemistry.gradient` of the polynomial corrector. -/
private noncomputable def gradient (R D U r : ℝ) : ℝ :=
  -(U * r) / (2 * D) * (1 - r ^ 2 / R ^ 2)

private lemma correction_deriv (R D U r : ℝ) :
    HasDerivAt (correction R D U) (gradient R D U r) r := by
  unfold correction gradient
  convert (((hasDerivAt_const r (U * R ^ 2 / (12 * D))).sub
    (((hasDerivAt_pow 2 r).const_mul U).div_const (4 * D))).add
    (((hasDerivAt_pow 4 r).const_mul U).div_const (8 * D * R ^ 2))) using 1
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private lemma gradient_deriv (R D U r : ℝ) :
    HasDerivAt (fun s => s * gradient R D U s)
      (-(U / D) * (r - 2 * r ^ 3 / R ^ 2)) r := by
  have he : (fun s => s * gradient R D U s) =
      (fun s => (-U) * s ^ 2 / (2 * D) + U * s ^ 4 / (2 * D * R ^ 2)) := by
    funext s
    unfold gradient
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he]
  exact ((((hasDerivAt_pow 2 r).const_mul (-U)).div_const (2 * D)).add
    (((hasDerivAt_pow 4 r).const_mul U).div_const (2 * D * R ^ 2))).congr_deriv (by
      push_cast
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring)

private lemma polynomial_mean (R : ℝ) (hR : 0 < R) :
    (2 / R ^ 2) * (∫ r in (0 : ℝ)..R, r * (r ^ 2 * (1 - r ^ 2 / R ^ 2) ^ 2)) =
      R ^ 2 / 12 := by
  let F : ℝ → ℝ := fun r => r ^ 4 / 4 - r ^ 6 / (3 * R ^ 2) + r ^ 8 / (8 * R ^ 4)
  have hd (r : ℝ) : HasDerivAt F (r * (r ^ 2 * (1 - r ^ 2 / R ^ 2) ^ 2)) r := by
    dsimp [F]
    convert (((hasDerivAt_pow 4 r).div_const 4).sub
      ((hasDerivAt_pow 6 r).div_const (3 * R ^ 2))).add
      ((hasDerivAt_pow 8 r).div_const (8 * R ^ 4)) using 1
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hi : IntervalIntegrable (fun r : ℝ => r * (r ^ 2 * (1 - r ^ 2 / R ^ 2) ^ 2))
      MeasureTheory.volume 0 R := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) hi]
  dsimp [F]
  field_simp
  ring

private lemma equal_up_to_constant (R : ℝ) (hR : 0 < R) (f g : ℝ → ℝ)
    (hf : ContinuousOn f (Icc 0 R)) (hg : ContinuousOn g (Icc 0 R))
    (hdf : DifferentiableOn ℝ f (Ioo 0 R)) (hdg : DifferentiableOn ℝ g (Ioo 0 R))
    (he : EqOn (deriv f) (deriv g) (Ioo 0 R)) :
    ∃ c : ℝ, ∀ r ∈ Icc 0 R, f r = g r + c := by
  obtain ⟨c, hc⟩ := isOpen_Ioo.exists_eq_add_of_deriv_eq
    (convex_Ioo (0 : ℝ) R).isPreconnected hdf hdg he
  refine ⟨c, hc.of_subset_closure hf (hg.add continuousOn_const) Ioo_subset_Icc_self ?_⟩
  rw [closure_Ioo hR.ne]

private lemma correction_mean (R D U : ℝ) (hR : 0 < R) (hD : 0 < D) :
    (2 / R ^ 2) * (∫ r in (0 : ℝ)..R, r * correction R D U r) = 0 := by
  let F : ℝ → ℝ := fun r => U * R ^ 2 * r ^ 2 / (24 * D) -
    U * r ^ 4 / (16 * D) + U * r ^ 6 / (48 * D * R ^ 2)
  have hd (r : ℝ) : HasDerivAt F (r * correction R D U r) r := by
    dsimp [F, correction]
    convert (((((hasDerivAt_pow 2 r).const_mul (U * R ^ 2)).div_const (24 * D)).sub
      (((hasDerivAt_pow 4 r).const_mul U).div_const (16 * D))).add
      (((hasDerivAt_pow 6 r).const_mul U).div_const (48 * D * R ^ 2))) using 1
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hi : IntervalIntegrable (fun r : ℝ => r * correction R D U r)
      MeasureTheory.volume 0 R :=
    (by unfold correction; fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) hi]
  dsimp [F]
  field_simp
  ring

private lemma correction_flux (R D U c : ℝ) (hR : 0 < R) (hD : 0 < D) :
    (2 / R ^ 2) * (∫ r in (0 : ℝ)..R,
      r * ((2 * U * (1 - r ^ 2 / R ^ 2) - U) * (correction R D U r + c))) =
        U ^ 2 * R ^ 2 / (48 * D) := by
  let A := U * R ^ 2 / (12 * D) + c
  let F : ℝ → ℝ := fun r => U * A * r ^ 2 / 2 -
    (U ^ 2 / (4 * D) + 2 * U * A / R ^ 2) * r ^ 4 / 4 +
    (U ^ 2 / (8 * D * R ^ 2) + U ^ 2 / (2 * D * R ^ 2)) * r ^ 6 / 6 -
    U ^ 2 * r ^ 8 / (32 * D * R ^ 4)
  have hd (r : ℝ) : HasDerivAt F
      (r * ((2 * U * (1 - r ^ 2 / R ^ 2) - U) * (correction R D U r + c))) r := by
    dsimp [F, A, correction]
    convert (((((hasDerivAt_pow 2 r).const_mul
      (U * (U * R ^ 2 / (12 * D) + c))).div_const 2).sub
      (((hasDerivAt_pow 4 r).const_mul
        (U ^ 2 / (4 * D) + 2 * U * (U * R ^ 2 / (12 * D) + c) / R ^ 2)).div_const 4)).add
      (((hasDerivAt_pow 6 r).const_mul
        (U ^ 2 / (8 * D * R ^ 2) + U ^ 2 / (2 * D * R ^ 2))).div_const 6)).sub
      (((hasDerivAt_pow 8 r).const_mul (U ^ 2)).div_const (32 * D * R ^ 4)) using 1
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hi : IntervalIntegrable (fun r : ℝ =>
      r * ((2 * U * (1 - r ^ 2 / R ^ 2) - U) * (correction R D U r + c)))
      MeasureTheory.volume 0 R :=
    (by unfold correction; fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) hi]
  dsimp [F, A]
  field_simp
  ring

private lemma corrector_gradient (R D U : ℝ) (hR : 0 < R) (hD : 0 < D)
    (v χ : ℝ → ℝ) (hv : ∀ r ∈ Icc 0 R, v r = 2 * U * (1 - r ^ 2 / R ^ 2))
    (hc : ContDiffOn ℝ 2 χ (Icc 0 R))
    (he : ∀ r ∈ Ioo 0 R,
      -D * deriv (fun s => s * derivWithin χ (Icc 0 R) s) r = r * (v r - U))
    (h0 : derivWithin χ (Icc 0 R) 0 = 0) :
    ∀ r ∈ Icc 0 R, derivWithin χ (Icc 0 R) r = gradient R D U r := by
  let F : ℝ → ℝ := fun r => r * derivWithin χ (Icc 0 R) r
  let H : ℝ → ℝ := fun r => r * gradient R D U r
  have hd : ContDiffOn ℝ 1 (derivWithin χ (Icc 0 R)) (Icc 0 R) :=
    hc.derivWithin (uniqueDiffOn_Icc hR) (by norm_num)
  have hfd : DifferentiableOn ℝ F (Icc 0 R) :=
    differentiableOn_id.mul (hd.differentiableOn (by norm_num))
  have hhc : ContinuousOn H (Icc 0 R) := by dsimp [H, gradient]; fun_prop
  have hhd : DifferentiableOn ℝ H (Ioo 0 R) :=
    fun r _ => (gradient_deriv R D U r).differentiableAt.differentiableWithinAt
  have hde : EqOn (deriv F) (deriv H) (Ioo 0 R) := by
    intro r hr
    rw [(gradient_deriv R D U r).deriv]
    apply mul_left_cancel₀ (neg_ne_zero.mpr hD.ne')
    rw [he r hr, hv r (Ioo_subset_Icc_self hr)]
    field_simp
    ring
  obtain ⟨c, hconst⟩ := equal_up_to_constant R hR F H hfd.continuousOn hhc
    (hfd.mono Ioo_subset_Icc_self) hhd hde
  have hc0 := hconst 0 (left_mem_Icc.mpr hR.le)
  have hcz : c = 0 := by simpa [F, H, gradient] using hc0.symm
  intro r hr
  by_cases hr0 : r = 0
  · subst r
    simpa [gradient] using h0
  · apply mul_left_cancel₀ hr0
    simpa [F, H, hcz] using hconst r hr

private lemma corrector_constant (R D U : ℝ) (hR : 0 < R) (χ : ℝ → ℝ)
    (hc : ContDiffOn ℝ 2 χ (Icc 0 R))
    (hg : ∀ r ∈ Icc 0 R, derivWithin χ (Icc 0 R) r = gradient R D U r) :
    ∃ c : ℝ, ∀ r ∈ Icc 0 R, χ r = correction R D U r + c := by
  have hdf : DifferentiableOn ℝ χ (Ioo 0 R) :=
    (hc.differentiableOn (by norm_num)).mono Ioo_subset_Icc_self
  refine equal_up_to_constant R hR χ (correction R D U) hc.continuousOn
    (by unfold correction; fun_prop) hdf
    (fun r _ => (correction_deriv R D U r).differentiableAt.differentiableWithinAt) ?_
  intro r hr
  rw [(correction_deriv R D U r).deriv]
  rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)]
  exact hg r (Ioo_subset_Icc_self hr)

private lemma gradient_energy (R D U : ℝ) (hR : 0 < R) (hD : 0 < D) :
    D * ((2 / R ^ 2) * (∫ r in (0 : ℝ)..R, r * gradient R D U r ^ 2)) =
      U ^ 2 * R ^ 2 / (48 * D) := by
  have he : (fun r => r * gradient R D U r ^ 2) =
      (fun r => (U ^ 2 / (4 * D ^ 2)) * (r * (r ^ 2 * (1 - r ^ 2 / R ^ 2) ^ 2))) := by
    funext r
    unfold gradient
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he, intervalIntegral.integral_const_mul]
  calc
    _ = (D * (U ^ 2 / (4 * D ^ 2))) *
        ((2 / R ^ 2) * (∫ r in (0 : ℝ)..R, r * (r ^ 2 * (1 - r ^ 2 / R ^ 2) ^ 2))) := by ring
    _ = _ := by rw [polynomial_mean R hR]; field_simp; ring


/-- In steady, fully developed Poiseuille flow through a straight circular tube of radius
`R > 0`, a passive, nonreacting solute with constant isotropic molecular diffusivity `D > 0`
and an impermeable wall has long-time effective axial diffusivity
`D + U ^ 2 * R ^ 2 / (48 * D)`, where `U` is the signed cross-sectional mean velocity.
The hypothesis `hU` identifies this mean with the existing pipe flow; it can be instantiated
using `FlowCoordinateBernoulli.pipeMeanVelocity_eq` with `U = G * R ^ 2 / (8 * μ)`.

The radial correction is twice continuously differentiable on `[0, R]`, regular at the axis,
with zero normal derivative at the wall and zero weighted mean. Derivatives at the endpoints
are taken within `[0, R]`. Its averaged flux defines the effective coefficient independently
of the claimed formula. The statement includes existence of a correction, its gradient, the
flux/energy identity and polynomial mean giving the factor `1/48`. The enhancement is
nonnegative, positive for nonzero `U`, zero at `U = 0`, and invariant under flow reversal.

This coefficient belongs to the long-time, cross-sectionally averaged Taylor–Aris model,
after transverse diffusion has sampled the section, at times long compared with `R ^ 2 / D`
and away from tube-end effects. It does not assert an exact one-dimensional concentration
profile at every time.

Sources: R. Aris, *On the dispersion of a solute in a fluid flowing through a tube*,
Proceedings of the Royal Society A 235 (1956), 67–77,
https://doi.org/10.1098/rspa.1956.0065; H. S. Fogler, *Elements of Chemical Reaction
Engineering*, 5th ed., §18.4.4, Eq. (18-33). -/
public theorem taylorAris_dispersion {μ R D : ℝ} (G U z : ℝ)
    (hμ : 0 < μ) (hR : 0 < R) (hD : 0 < D)
    (hU : FlowCoordinateBernoulli.pipeMeanVelocity G μ R z = U) :
    let mean : (ℝ → ℝ) → ℝ := fun f => (2 / R ^ 2) * ∫ r in (0 : ℝ)..R, r * f r
    let u : ℝ → ℝ := fun r => FlowCoordinateBernoulli.pipePoiseuilleVelocity G μ R
      (FlowCoordinateBernoulli.crossSectionPoint z (r, 0)) 2
    let radialDeriv : (ℝ → ℝ) → ℝ → ℝ := fun χ => derivWithin χ (Icc 0 R)
    let IsCorrector : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → Prop := fun V v χ =>
      ContDiffOn ℝ 2 χ (Icc 0 R) ∧
        (∀ r ∈ Ioo 0 R,
          -D * deriv (fun s => s * radialDeriv χ s) r = r * (v r - V)) ∧
        radialDeriv χ 0 = 0 ∧ radialDeriv χ R = 0 ∧ mean χ = 0
    let effective : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ := fun V v χ =>
      D + mean (fun r => (v r - V) * χ r)
    (∀ r ∈ Icc 0 R, u r = 2 * U * (1 - r ^ 2 / R ^ 2)) ∧
      (∃ χ, IsCorrector U u χ) ∧
      mean (fun r => r ^ 2 * (1 - r ^ 2 / R ^ 2) ^ 2) = R ^ 2 / 12 ∧
      ∀ χ, IsCorrector U u χ →
        (∀ r ∈ Icc 0 R,
          radialDeriv χ r = -(U * r) / (2 * D) * (1 - r ^ 2 / R ^ 2)) ∧
        effective U u χ - D = D * mean (fun r => radialDeriv χ r ^ 2) ∧
        effective U u χ = D + U ^ 2 * R ^ 2 / (48 * D) ∧
        D ≤ effective U u χ ∧
        (U ≠ 0 → D < effective U u χ) ∧
        (U = 0 → effective U u χ = D) ∧
        IsCorrector (-U) (fun r => -u r) (fun r => -χ r) ∧
        effective (-U) (fun r => -u r) (fun r => -χ r) = effective U u χ
    := by
  dsimp only
  let mean : (ℝ → ℝ) → ℝ := fun f => (2 / R ^ 2) * ∫ r in (0 : ℝ)..R, r * f r
  let u : ℝ → ℝ := fun r => FlowCoordinateBernoulli.pipePoiseuilleVelocity G μ R
    (FlowCoordinateBernoulli.crossSectionPoint z (r, 0)) 2
  let radialDeriv : (ℝ → ℝ) → ℝ → ℝ := fun χ => derivWithin χ (Icc 0 R)
  let IsCorrector : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → Prop := fun V v χ =>
    ContDiffOn ℝ 2 χ (Icc 0 R) ∧
      (∀ r ∈ Ioo 0 R,
        -D * deriv (fun s => s * radialDeriv χ s) r = r * (v r - V)) ∧
      radialDeriv χ 0 = 0 ∧ radialDeriv χ R = 0 ∧ mean χ = 0
  let effective : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ := fun V v χ =>
    D + mean (fun r => (v r - V) * χ r)
  change (∀ r ∈ Icc 0 R, u r = 2 * U * (1 - r ^ 2 / R ^ 2)) ∧
      (∃ χ, IsCorrector U u χ) ∧
      mean (fun r => r ^ 2 * (1 - r ^ 2 / R ^ 2) ^ 2) = R ^ 2 / 12 ∧
      ∀ χ, IsCorrector U u χ →
        (∀ r ∈ Icc 0 R,
          radialDeriv χ r = -(U * r) / (2 * D) * (1 - r ^ 2 / R ^ 2)) ∧
        effective U u χ - D = D * mean (fun r => radialDeriv χ r ^ 2) ∧
        effective U u χ = D + U ^ 2 * R ^ 2 / (48 * D) ∧
        D ≤ effective U u χ ∧
        (U ≠ 0 → D < effective U u χ) ∧
        (U = 0 → effective U u χ = D) ∧
        IsCorrector (-U) (fun r => -u r) (fun r => -χ r) ∧
        effective (-U) (fun r => -u r) (fun r => -χ r) = effective U u χ
  have hu : ∀ r ∈ Icc 0 R, u r = 2 * U * (1 - r ^ 2 / R ^ 2) := by
    intro r _
    have hmean := FlowCoordinateBernoulli.pipeMeanVelocity_eq hμ hR G z
    rw [hU] at hmean
    dsimp [u]
    simp only [FlowCoordinateBernoulli.pipePoiseuilleVelocity,
      FlowCoordinateBernoulli.crossSectionPoint]
    change G * (R ^ 2 - r ^ 2 - 0 ^ 2) / (4 * μ) = _
    rw [hmean]
    field_simp
    ring
  have hcg : ∀ r ∈ Icc 0 R, radialDeriv (correction R D U) r = gradient R D U r := by
    intro r hr
    exact (correction_deriv R D U r).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hR r hr)
  have hex : IsCorrector U u (correction R D U) := by
    refine ⟨by unfold correction; fun_prop, ?_, ?_, ?_, correction_mean R D U hR hD⟩
    · intro r hr
      have heq : (fun s => s * radialDeriv (correction R D U) s) =ᶠ[nhds r]
          (fun s => s * gradient R D U s) :=
        Filter.eventually_of_mem (Icc_mem_nhds hr.1 hr.2) (fun s hs => by dsimp only; rw [hcg s hs])
      rw [heq.deriv_eq, (gradient_deriv R D U r).deriv, hu r (Ioo_subset_Icc_self hr)]
      field_simp
      ring
    · rw [hcg 0 (left_mem_Icc.mpr hR.le)]
      simp [gradient]
    · rw [hcg R (right_mem_Icc.mpr hR.le)]
      simp [gradient, hR.ne']
  refine ⟨hu, ⟨correction R D U, hex⟩, polynomial_mean R hR, ?_⟩
  intro χ hc
  rcases hc with ⟨hsmooth, hode, haxis, hwall, hmean⟩
  have hg := corrector_gradient R D U hR hD u χ hu hsmooth hode haxis
  obtain ⟨c, hc⟩ := corrector_constant R D U hR χ hsmooth hg
  have hf : mean (fun r => (u r - U) * χ r) = U ^ 2 * R ^ 2 / (48 * D) := by
    dsimp [mean]
    calc
      _ = (2 / R ^ 2) * (∫ r in (0 : ℝ)..R,
          r * ((2 * U * (1 - r ^ 2 / R ^ 2) - U) * (correction R D U r + c))) := by
        congr 1
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le hR.le] at hr
        dsimp only
        rw [hu r hr, hc r hr]
      _ = _ := correction_flux R D U c hR hD
  have he : D * mean (fun r => radialDeriv χ r ^ 2) = U ^ 2 * R ^ 2 / (48 * D) := by
    dsimp [mean]
    calc
      _ = D * ((2 / R ^ 2) * (∫ r in (0 : ℝ)..R, r * gradient R D U r ^ 2)) := by
        congr 2
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le hR.le] at hr
        dsimp only [radialDeriv]
        rw [hg r hr]
      _ = _ := gradient_energy R D U hR hD
  have heff : effective U u χ = D + U ^ 2 * R ^ 2 / (48 * D) := by
    dsimp [effective]
    rw [hf]
  have hnonneg : 0 ≤ U ^ 2 * R ^ 2 / (48 * D) := by positivity
  have hneg : IsCorrector (-U) (fun r => -u r) (fun r => -χ r) := by
    refine ⟨hsmooth.neg, ?_, ?_, ?_, ?_⟩
    · intro r hr
      dsimp [radialDeriv]
      simp only [derivWithin.fun_neg, mul_neg, deriv.fun_neg]
      have ho := hode r hr
      dsimp [radialDeriv] at ho
      linear_combination -ho
    · simp only [radialDeriv, derivWithin.fun_neg, haxis, neg_zero]
    · simp only [radialDeriv, derivWithin.fun_neg, hwall, neg_zero]
    · dsimp [mean]
      simp_rw [mul_neg]
      rw [intervalIntegral.integral_neg, mul_neg]
      simpa only [mean, neg_zero] using congrArg Neg.neg hmean
  refine ⟨hg, ?_, heff, ?_, ?_, ?_, hneg, ?_⟩
  · dsimp [effective]
    rw [hf, he]
    ring
  · rw [heff]
    linarith
  · intro hU0
    have hp : 0 < U ^ 2 := sq_pos_of_ne_zero hU0
    have henh : 0 < U ^ 2 * R ^ 2 / (48 * D) := by positivity
    rw [heff]
    linarith
  · intro hU0
    simpa [hU0] using heff
  · dsimp [effective]
    congr 1
    congr 1
    funext r
    ring

end PhyslibExt.Chemistry
