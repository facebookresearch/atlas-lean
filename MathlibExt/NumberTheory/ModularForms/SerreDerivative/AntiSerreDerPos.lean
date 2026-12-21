/-
Copyright (c) the Sphere-Packing-Lean contributors. The source file carries no
copyright line of its own; the project is licensed under the Apache License,
Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/
/-
Attribution and modification notice (Apache License 2.0, Section 4): this file is adapted
from
`SpherePacking/ModularForms/Derivative/AntiSerreDerPos.lean`
in thefundamentaltheor3m/Sphere-Packing-Lean
(https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean) at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef.
Changes made: ported to Lean 4.36 and Mathlib fc4f59e5; moved into the namespace
`MathlibExt.SerreDerivative`; adapted the proofs to the current Mathlib API; used Mathlib's
`Derivative.serreDerivative` and `ModularForm.normalizedDerivOfComplex_discriminant` in place of
local copies; merged the two derivative lemmas on the imaginary axis into
`hasDerivAt_re_resToImagAxis`.
-/

module

public import MathlibExt.NumberTheory.ModularForms.Quasimodular.Eisenstein
public import Mathlib.NumberTheory.ModularForms.RamanujanFormula

/-!
# Monotonicity criterion on the imaginary axis (`antiSerreDerPos`)

This file collects results about the interaction of the (Serre) derivative with restriction to
the imaginary axis: the chain rule `d/dt F(it) = -2π · (D F)(it)`, small real-part helpers, and
the main monotonicity criterion `antiSerreDerPos`: if `F : ℍ → ℂ` is holomorphic, takes real
values on the imaginary axis, the Serre derivative `∂ₖ F` is positive on that axis, and
`F(it)` is positive for large `t`, then `F(it)` is positive for all `t > 0`.

-/

namespace MathlibExt.SerreDerivative
open Derivative
open EisensteinSeries

open MathlibExt.Discriminant MathlibExt.ImaginaryAxis MathlibExt.QSeries MathlibExt.Quasimodular
  MathlibExt.SlashGenerators

open scoped ModularForm MatrixGroups Manifold Topology BigOperators

open UpperHalfPlane hiding I
open Real Complex CongruenceSubgroup SlashAction SlashInvariantForm ContinuousMap ModularForm
open ModularFormClass
open Metric Filter Function
open scoped Derivative

/-- A function strictly decreasing on `(0, ∞)` that is positive on `[t₀, ∞)` for some `t₀ > 0`
is positive on all of `(0, ∞)`. -/
lemma strictAntiOn_eventuallyPos_Ioi {g : ℝ → ℝ} (hAnti : StrictAntiOn g (Set.Ioi (0 : ℝ)))
    {t₀ : ℝ} (ht₀_pos : 0 < t₀) (hEv : ∀ t : ℝ, t₀ ≤ t → 0 < g t) :
    ∀ t : ℝ, 0 < t → 0 < g t := by
  intro t ht
  by_cases hcase : t₀ ≤ t
  · exact hEv t hcase
  · exact (hEv t₀ le_rfl).trans (hAnti ht ht₀_pos (lt_of_not_ge hcase))

/--
Chain rule on the imaginary axis: `d/dt F(it) = -2π * (D F)(it)`.
Equivalently, `deriv F.resToImagAxis t = -2π * (D F).resToImagAxis t`.
-/
public theorem deriv_resToImagAxis_eq (F : ℍ → ℂ) (hF : MDiff F) {t : ℝ} (ht : 0 < t) :
    deriv F.resToImagAxis t = -2 * π * (D F).resToImagAxis t := by
  let z : ℍ := ⟨I * t, by simp [ht]⟩
  let g : ℝ → ℂ := (I * ·)
  have h_eq : F.resToImagAxis =ᶠ[nhds t] ((F ∘ ofComplex) ∘ g) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    have him : 0 < (g s).im := by simp [g, hs]
    simp [Function.resToImagAxis, hs, Function.comp_apply, g,
      ofComplex_apply_of_im_pos him]
  have hst : IsScalarTower ℝ ℂ ℂ := ⟨fun a b c => by
    change ((a : ℂ) * b) • c = (a : ℂ) * (b • c)
    rw [smul_eq_mul, smul_eq_mul, mul_assoc]⟩
  have heq : deriv (Function.resToImagAxis F) t = deriv ((F ∘ ofComplex) ∘ g) t :=
    h_eq.deriv_eq
  rw [heq]
  have hg : HasDerivAt g I t := by simpa using ofRealCLM.hasDerivAt.const_mul I
  have hF' := (UpperHalfPlane.mdifferentiableAt_iff.mp (hF z)).hasDerivAt
  have hderiv : deriv ((F ∘ ofComplex) ∘ g) t = I • deriv (F ∘ ofComplex) z :=
    (@HasDerivAt.scomp ℝ _ ℂ _ _ t ℂ _ _ _ hst _ _ _ _ hF' hg).deriv
  rw [hderiv]
  have hD : deriv (F ∘ ofComplex) z = 2 * π * I * D F z := by
    simp only [Derivative.normalizedDerivOfComplex]; field_simp
  simp only [hD, Function.resToImagAxis, ht, ↓reduceDIte, z, smul_eq_mul]
  ring_nf
  simp only [I_sq]
  ring

/-- For holomorphic `F` and `t > 0`, `t ↦ Re F(it)` has derivative `-2π Re (D F)(it)` at `t`. -/
public theorem hasDerivAt_re_resToImagAxis (F : ℍ → ℂ) (hF : MDiff F) :
    ∀ t, 0 < t →
      HasDerivAt (fun t => (F.resToImagAxis t).re) (-2 * π * ((D F).resToImagAxis t).re) t := by
  intro t ht
  have hderivC := (differentiableAt_resToImagAxis F hF t ht).hasDerivAt.congr_deriv
    (deriv_resToImagAxis_eq F hF ht)
  simpa using (hasDerivAt_const t (Complex.reCLM : ℂ →L[ℝ] ℝ)).clm_apply hderivC

/-- The real part of a product of two real complex numbers is the product of their real parts. -/
lemma mul_re_of_im_eq_zero {x y : ℂ} (hx : x.im = 0) (hy : y.im = 0) :
    (x * y).re = x.re * y.re := by
  simp [Complex.mul_re, hx, hy]

/-- Chain-rule derivative for `t ↦ g t * (d t)^(-a)` when `d t > 0`. -/
private lemma hasDerivAt_mul_rpow_neg {g d : ℝ → ℝ} {g' d' : ℝ} {t a : ℝ}
    (hg : HasDerivAt g g' t) (hd : HasDerivAt d d' t) (hdpos : 0 < d t) :
    HasDerivAt (fun t => g t * (d t) ^ (-a))
      (g' * (d t) ^ (-a) + g t * ((-a) * (d t) ^ (-a - 1) * d')) t := by
  have hpow0 : HasDerivAt (fun x : ℝ => x ^ (-a)) ((-a) * (d t) ^ (-a - 1)) (d t) := by
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm, mul_assoc] using
      Real.hasDerivAt_rpow_const (x := d t) (p := -a) (Or.inl (ne_of_gt hdpos))
  simpa [Function.comp_def, Pi.mul_def, mul_assoc, mul_left_comm, mul_comm, add_assoc,
    add_left_comm, add_comm] using hg.mul (hpow0.comp t hd)

/-- On the imaginary axis (with `F(it), E₂(it)` real-valued), the real part of `(∂ₖ F)`
splits as `(D F)(it).re - a · E₂(it).re · F(it).re`, with `a = ((k : ℂ) * 12⁻¹).re`. -/
private lemma serre_resToImagAxis_re_eq {F : ℍ → ℂ} (k : ℤ) {t : ℝ} (ht : 0 < t)
    (hF_real : ResToImagAxis.Real F) :
    ((serreDerivative k F).resToImagAxis t).re =
      ((D F).resToImagAxis t).re -
        (((k : ℂ) * 12⁻¹) : ℂ).re * (E2.resToImagAxis t).re * (F.resToImagAxis t).re := by
  have h' := congrArg Complex.re (show (serreDerivative k F).resToImagAxis t =
      (D F).resToImagAxis t -
        (((k : ℂ) * 12⁻¹) : ℂ) * (E2.resToImagAxis t * F.resToImagAxis t) by
    simp only [serreDerivative, Function.resToImagAxis, ht, ↓reduceDIte]
    ring)
  have houter :
      (((((k : ℂ) * 12⁻¹) : ℂ) * (E2.resToImagAxis t * F.resToImagAxis t))).re =
        (((k : ℂ) * 12⁻¹) : ℂ).re * (E2.resToImagAxis t * F.resToImagAxis t).re := by
    rw [Complex.mul_re]; simp
  simpa [Complex.sub_re, houter,
    mul_re_of_im_eq_zero (x := E2.resToImagAxis t) (y := F.resToImagAxis t)
      (E₂_imag_axis_real t ht) (hF_real t ht), mul_assoc] using h'

/-- Given the chain-rule derivative `hh` of `h(t) := F(it).re · Δ(it).re^(-a)` (with
`a = ((k : ℂ) * 12⁻¹).re`), the negativity `deriv h t < 0` for `t > 0` follows from
`(∂ₖ F)(it).re > 0` and `Δ(it).re > 0`. -/
private lemma antiSerreDerPos_deriv_neg {F : ℍ → ℂ} {k : ℤ}
    (hF_real : ResToImagAxis.Real F) (hSDF : ResToImagAxis.Pos (serreDerivative k F))
    {t : ℝ} (ht : 0 < t) (hdpos : 0 < (Δ.resToImagAxis t).re)
    {a : ℝ} (ha : a = (((k : ℂ) * 12⁻¹) : ℂ).re)
    (hh : HasDerivAt (fun t => (F.resToImagAxis t).re * ((Δ.resToImagAxis t).re) ^ (-a))
          ((-2 * π * ((D F).resToImagAxis t).re) * ((Δ.resToImagAxis t).re) ^ (-a) +
            (F.resToImagAxis t).re * ((-a) *
              ((Δ.resToImagAxis t).re) ^ (-a - 1) *
              (-2 * π * ((D Δ).resToImagAxis t).re))) t) :
    deriv (fun t => (F.resToImagAxis t).re * ((Δ.resToImagAxis t).re) ^ (-a)) t < 0 := by
  set d : ℝ → ℝ := fun t => (Δ.resToImagAxis t).re
  have hderiv :
      deriv (fun t => (F.resToImagAxis t).re * (d t) ^ (-a)) t =
        (-2 * π) * (d t) ^ (-a) * ((serreDerivative k F).resToImagAxis t).re := by
    rw [hh.deriv, ha, serre_resToImagAxis_re_eq (F := F) k ht hF_real]
    have hDΔre : ((D Δ).resToImagAxis t).re = (E2.resToImagAxis t).re * d t := by
      simpa [ModularForm.normalizedDerivOfComplex_discriminant, Function.resToImagAxis, ht, d] using
        mul_re_of_im_eq_zero (E₂_imag_axis_real t ht) (Delta_imag_axis_pos.1 t ht)
    have hrpow : (d t) ^ (-a - 1) * d t = (d t) ^ (-a) := by
      simpa [add_assoc, add_left_comm, add_comm] using
        (Real.rpow_add_one (x := d t) (ne_of_gt hdpos) (-a - 1)).symm
    grind only
  rw [hderiv, mul_assoc]
  exact mul_neg_of_neg_of_pos (by nlinarith [Real.pi_pos])
    (mul_pos (Real.rpow_pos_of_pos hdpos (-a)) (hSDF.2 t ht))

/--
Let $F : \mathbb{H} \to \mathbb{C}$ be holomorphic with $F(it)$ real for all $t > 0$.
Assume $\partial_k F$ is positive on the imaginary axis and $F(it)$ is positive for large $t$.
Then $F(it)$ is positive for all $t > 0$.
-/
public theorem antiSerreDerPos {F : ℍ → ℂ} {k : ℤ} (hFderiv : MDiff F)
    (hSDF : ResToImagAxis.Pos (serreDerivative k F)) (hF : ResToImagAxis.EventuallyPos F) :
    ResToImagAxis.Pos F := by
  obtain ⟨hF_real, t₀, ht₀_pos, hF_pos⟩ := hF
  have hΔre_pos : ∀ t : ℝ, 0 < t → 0 < (Δ.resToImagAxis t).re := Delta_imag_axis_pos.2
  set a : ℝ := (((k : ℂ) * 12⁻¹) : ℂ).re with ha_def
  set h : ℝ → ℝ := fun t => (F.resToImagAxis t).re * ((Δ.resToImagAxis t).re) ^ (-a)
  have hh : ∀ t, 0 < t → HasDerivAt h _ t := fun t ht =>
    hasDerivAt_mul_rpow_neg (hasDerivAt_re_resToImagAxis F hFderiv t ht)
      (hasDerivAt_re_resToImagAxis Δ
        Δ_mdifferentiable t ht) (hΔre_pos t ht)
  have hAnti : StrictAntiOn h (Set.Ioi (0 : ℝ)) := strictAntiOn_of_deriv_neg (convex_Ioi _)
    (fun x hx => (hh x hx).continuousAt.continuousWithinAt) <| by
      rw [interior_Ioi]
      exact fun t (ht : 0 < t) =>
        antiSerreDerPos_deriv_neg hF_real hSDF ht (hΔre_pos t ht) ha_def (hh t ht)
  exact ⟨hF_real, fun t ht => pos_of_mul_pos_left
    (strictAntiOn_eventuallyPos_Ioi hAnti ht₀_pos (fun t ht => mul_pos (hF_pos t ht)
      (Real.rpow_pos_of_pos (hΔre_pos t (lt_of_lt_of_le ht₀_pos ht)) _)) t ht)
    (Real.rpow_pos_of_pos (hΔre_pos t ht) _).le⟩

end MathlibExt.SerreDerivative
