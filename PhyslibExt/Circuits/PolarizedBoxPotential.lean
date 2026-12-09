/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Circuits.BoxTerminalFlux
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Order.Fin.Tuple

public section

/-!
# Potential of a polarized box

Exterior dipole potentials are represented by volume and surface polarization charges.

## i. Overview

`polarized_box_potential` identifies the exterior dipole potential
with the potential of volume and surface polarization charges, proves their
integrability, and proves zero total charge. It applies the box divergence theorem
to the polarization and to its reciprocal-distance weighted field.

## ii. Key results

- `polarized_box_potential`: polarization-charge potential and neutrality.

## iii. Table of contents

- A. Face geometry and the reciprocal-distance kernel
- B. Polarized-box potential

## iv. References

R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Basic Books, 2010, Section 10-3, Eqs. (10.12) and (10.16), Section 10-4,
and Section 36-1, Eqs. (36.1)–(36.2).
-/

open MeasureTheory
open PhyslibExt.Circuits.BoxTerminalFlux

namespace PhyslibExt.Physics

/-! ## A. Face geometry and the reciprocal-distance kernel -/

private lemma face_mem (a b : Fin 3 → ℝ) (hab : a ≤ b) (f : Fin 6)
    (u : Fin 2 → ℝ) (hu : u ∈ boxFaceDomain a b f) :
    boxFaceEmbed a b f u ∈ Set.Icc a b := by
  rw [boxFaceEmbed, Fin.insertNth_mem_Icc]
  refine ⟨?_, hu⟩
  unfold faceLevel
  split
  · exact ⟨hab _, le_rfl⟩
  · exact ⟨le_rfl, hab _⟩

private lemma face_continuous (a b : Fin 3 → ℝ) (f : Fin 6) :
    Continuous (boxFaceEmbed a b f) := by
  unfold boxFaceEmbed
  fun_prop

private lemma normal_continuous (a b : Fin 3 → ℝ) (hab : a ≤ b)
    (P : (Fin 3 → ℝ) → Fin 3 → ℝ) (hP : ContinuousOn P (Set.Icc a b))
    (f : Fin 6) : ContinuousOn (boxNormalDensity a b P f) (boxFaceDomain a b f) := by
  exact continuousOn_const.mul
    ((continuous_apply (faceAxis f)).continuousOn.comp
      (hP.comp (face_continuous a b f).continuousOn (face_mem a b hab f))
      (fun _ _ => Set.mem_univ _))

private lemma radius_ne (x y : Fin 3 → ℝ) (hxy : x ≠ y) :
    ‖WithLp.toLp 2 (x - y)‖ ≠ 0 := by
  intro hz
  have hz' := congrArg WithLp.ofLp (norm_eq_zero.mp hz)
  exact hxy (sub_eq_zero.mp hz')

private lemma radius_continuous (x : Fin 3 → ℝ) :
    Continuous (fun y : Fin 3 → ℝ => ‖WithLp.toLp 2 (x - y)‖) := by
  exact ((PiLp.continuous_toLp 2 _).comp (continuous_const.sub continuous_id)).norm

private lemma inverse_radius_derivative (x y : Fin 3 → ℝ) (hxy : x ≠ y) :
    DifferentiableAt ℝ (fun z => 1 / ‖WithLp.toLp 2 (x - z)‖) y ∧
    ∀ i : Fin 3,
      fderiv ℝ (fun z => 1 / ‖WithLp.toLp 2 (x - z)‖) y (Pi.single i 1) =
        (x i - y i) / ‖WithLp.toLp 2 (x - y)‖ ^ 3 := by
  have hr := radius_ne x y hxy
  have hv := (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 (x - y)).comp y
    ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
  have hn := hv.differentiableAt.norm ℝ (by
    intro hz
    have hz' := congrArg WithLp.ofLp hz
    exact hxy (sub_eq_zero.mp hz'))
  have hi := (hasFDerivAt_inv hr).comp y hn.hasFDerivAt
  constructor
  · convert hi.differentiableAt using 1
    simp only [one_div, Function.comp_def]
  · intro i
    have heq := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L (Pi.single i 1))
      (hv.norm_sq.unique (hn.hasFDerivAt.pow 2))
    simp [PiLp.inner_apply, PiLp.continuousLinearEquiv_symm_apply] at heq
    have heqi := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L (Pi.single i 1)) hi.fderiv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul] at heqi
    simp only [Function.comp_def, one_div] at heqi ⊢
    convert heqi.trans ?_ using 1
    simp only [WithLp.toLp_sub] at *
    field_simp [hr]
    nlinarith [heq]

private lemma weighted_divergence (x y : Fin 3 → ℝ) (hxy : x ≠ y)
    (P : (Fin 3 → ℝ) → Fin 3 → ℝ) (hP : DifferentiableAt ℝ P y) :
    fderivDivergence (fderiv ℝ (fun z => (1 / ‖WithLp.toLp 2 (x - z)‖) • P z)) y =
      fderivDivergence (fderiv ℝ P) y / ‖WithLp.toLp 2 (x - y)‖ +
        (∑ i : Fin 3, P y i * (x i - y i)) / ‖WithLp.toLp 2 (x - y)‖ ^ 3 := by
  obtain ⟨hd, hv⟩ := inverse_radius_derivative x y hxy
  have hq := hd.hasFDerivAt.smul hP.hasFDerivAt
  have hq' : HasFDerivAt (fun z => (1 / ‖WithLp.toLp 2 (x - z)‖) • P z)
      ((1 / ‖WithLp.toLp 2 (x - y)‖) • fderiv ℝ P y +
        (fderiv ℝ (fun z => 1 / ‖WithLp.toLp 2 (x - z)‖) y).smulRight (P y)) y := by
    convert hq using 1
  unfold fderivDivergence
  rw [hq'.fderiv]
  simp only [add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv, Finset.sum_add_distrib]
  simp only [div_eq_mul_inv, Finset.sum_mul]
  rw [← Finset.mul_sum]
  apply congrArg₂ (fun u v : ℝ => u + v)
  · simp only [one_mul]
    simpa only [Finset.sum_mul] using
      mul_comm (‖WithLp.toLp 2 (x - y)‖⁻¹ : ℝ)
        (∑ i : Fin 3, fderiv ℝ P y (Pi.single i 1) i)
  · apply Finset.sum_congr rfl
    intro i _
    ring

/-! ## B. Polarized-box potential -/

/-- Outside a closed axis-aligned box, the potential of a continuously differentiable
polarization equals the potential of its volume charge `ρpol = -div P` and surface charge
`σpol = P · n`. The total polarization charge is zero. Distance and the dot product are
Euclidean, while coordinates and Lebesgue measure use the box-flux interface. Surface integrals
sum the six oriented face integrals, with `σpol` given by `boxNormalDensity`. The assumption
`a ≤ b` includes degenerate boxes; coincident faces retain their opposite orientations.
All densities occurring in these integrals are integrable under the stated regularity.

Sources for the polarization-charge formulas and charge balance:
R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Basic Books, 2010, Section 10-3, Eqs. (10.12) and (10.16), Section 10-4,
and Section 36-1, Eqs. (36.1)–(36.2). The exterior potential identity for a box, the integrability
assertions and the treatment of coincident faces are derived here. -/
public theorem polarized_box_potential
    (a b : Fin 3 → ℝ) (hab : a ≤ b)
    (P : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (U : Set (Fin 3 → ℝ)) (hU : IsOpen U) (hVU : Set.Icc a b ⊆ U)
    (hP : ContDiffOn ℝ 1 P U) (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    let V := Set.Icc a b
    let r : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ :=
      fun x y => ‖WithLp.toLp 2 (x - y)‖
    let ρpol : (Fin 3 → ℝ) → ℝ := fun y => -fderivDivergence (fderiv ℝ P) y
    let σpol := boxNormalDensity a b P
    let dipole : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ :=
      fun x y => (∑ i : Fin 3, P y i * (x i - y i)) / r x y ^ 3
    let φ : (Fin 3 → ℝ) → ℝ := fun x =>
      (1 / (4 * Real.pi * ε₀)) * ∫ y in V, dipole x y
    IntegrableOn ρpol V ∧
    (∀ f : Fin 6, IntegrableOn (σpol f) (boxFaceDomain a b f)) ∧
    (∀ x : Fin 3 → ℝ, x ∉ V →
      IntegrableOn (dipole x) V ∧
      IntegrableOn (fun y => ρpol y / r x y) V ∧
      (∀ f : Fin 6, IntegrableOn
        (fun u => σpol f u / r x (boxFaceEmbed a b f u)) (boxFaceDomain a b f)) ∧
      φ x = (1 / (4 * Real.pi * ε₀)) *
        ((∫ y in V, ρpol y / r x y) +
          ∑ f : Fin 6, boxOutwardFlux a b (fun y => (1 / r x y) • P y) f)) ∧
    (∫ y in V, ρpol y) + (∑ f : Fin 6, boxOutwardFlux a b P f) = 0
    := by
  dsimp only
  have hc : ContinuousOn P (Set.Icc a b) := hP.continuousOn.mono hVU
  have hd : ∀ y ∈ Set.Icc a b, DifferentiableAt ℝ P y := fun y hy =>
    (hP.differentiableOn_one y (hVU hy)).differentiableAt (hU.mem_nhds (hVU hy))
  have hdc : ContinuousOn (fderiv ℝ P) (Set.Icc a b) :=
    (hP.continuousOn_fderiv_of_isOpen hU le_rfl).mono hVU
  have hdiv : ContinuousOn (fderivDivergence (fderiv ℝ P)) (Set.Icc a b) := by
    apply continuousOn_finsetSum Finset.univ
    intro i _
    exact (continuous_apply i).continuousOn.comp
      (hdc.clm_apply continuousOn_const) (fun _ _ => Set.mem_univ _)
  have hidiv := hdiv.integrableOn_Icc (μ := volume)
  have hfaces := fun f : Fin 6 => (normal_continuous a b hab P hc f).integrableOn_Icc (μ := volume)
  have hint : ∀ y ∈ Set.pi Set.univ (fun i => Set.Ioo (a i) (b i)),
      y ∈ Set.Icc a b := by
    intro y hy
    exact ⟨fun i => (hy i (Set.mem_univ i)).1.le,
      fun i => (hy i (Set.mem_univ i)).2.le⟩
  refine ⟨hidiv.neg, hfaces, ?_, ?_⟩
  · intro x hx
    have hne : ∀ y ∈ Set.Icc a b, x ≠ y := fun y hy h => hx (h ▸ hy)
    have hr := (radius_continuous x).continuousOn (s := Set.Icc a b)
    have hr0 := fun y hy => radius_ne x y (hne y hy)
    have hk : ContinuousOn (fun y => 1 / ‖WithLp.toLp 2 (x - y)‖) (Set.Icc a b) :=
      continuousOn_const.div hr hr0
    have hvol : IntegrableOn
        (fun y => fderivDivergence (fderiv ℝ P) y / ‖WithLp.toLp 2 (x - y)‖)
        (Set.Icc a b) := (hdiv.div hr hr0).integrableOn_Icc (μ := volume)
    have hdip : ContinuousOn
        (fun y => (∑ i : Fin 3, P y i * (x i - y i)) /
          ‖WithLp.toLp 2 (x - y)‖ ^ 3) (Set.Icc a b) := by
      apply ContinuousOn.div _ (hr.pow 3) (fun y hy => pow_ne_zero 3 (hr0 y hy))
      apply continuousOn_finsetSum Finset.univ
      intro i _
      exact ((continuous_apply i).continuousOn.comp hc (fun _ _ => Set.mem_univ _)).mul
        (continuousOn_const.sub (continuous_apply i).continuousOn)
    have hidip := hdip.integrableOn_Icc (μ := volume)
    refine ⟨hidip, (hdiv.neg.div hr hr0).integrableOn_Icc (μ := volume), ?_, ?_⟩
    · intro f
      exact ((normal_continuous a b hab P hc f).div
        (hr.comp (face_continuous a b f).continuousOn (face_mem a b hab f))
        (fun u hu => hr0 _ (face_mem a b hab f u hu))).integrableOn_Icc (μ := volume)
    · let Q := fun y => (1 / ‖WithLp.toLp 2 (x - y)‖) • P y
      have hQ : ContinuousOn Q (Set.Icc a b) := hk.smul hc
      have hQd : ∀ y ∈ Set.Icc a b, DifferentiableAt ℝ Q y := fun y hy =>
        (inverse_radius_derivative x y (hne y hy)).1.smul (hd y hy)
      have heq : Set.EqOn (fderivDivergence (fderiv ℝ Q))
          (fun y => fderivDivergence (fderiv ℝ P) y / ‖WithLp.toLp 2 (x - y)‖ +
            (∑ i : Fin 3, P y i * (x i - y i)) / ‖WithLp.toLp 2 (x - y)‖ ^ 3)
          (Set.Icc a b) := fun y hy => weighted_divergence x y (hne y hy) P (hd y hy)
      have hiQ : IntegrableOn (fderivDivergence (fderiv ℝ Q)) (Set.Icc a b) :=
        (hvol.add hidip).congr_fun heq.symm measurableSet_Icc
      have hflux := sum_boxOutwardFlux_eq_integral_divergence a b hab Q (fderiv ℝ Q) hQ
        (fun y hy => (hQd y (hint y hy)).hasFDerivAt) hiQ
      rw [setIntegral_congr_fun measurableSet_Icc heq, integral_add hvol hidip] at hflux
      have hneg : (∫ y in Set.Icc a b,
          -fderivDivergence (fderiv ℝ P) y / ‖WithLp.toLp 2 (x - y)‖) =
          -(∫ y in Set.Icc a b,
            fderivDivergence (fderiv ℝ P) y / ‖WithLp.toLp 2 (x - y)‖) := by
        simp only [neg_div, integral_neg]
      rw [hneg]
      apply (mul_right_inj' (one_div_ne_zero (mul_ne_zero
        (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) Real.pi_ne_zero) hε₀.ne'))).2
      dsimp only [Q] at hflux
      linarith [hflux]
  · have hflux := sum_boxOutwardFlux_eq_integral_divergence a b hab P (fderiv ℝ P) hc
      (fun y hy => (hd y (hint y hy)).hasFDerivAt) hidiv
    rw [integral_neg, hflux]
    ring

end PhyslibExt.Physics
