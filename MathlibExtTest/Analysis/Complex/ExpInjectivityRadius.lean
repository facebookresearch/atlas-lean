/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Complex.ExpInjectivityRadius
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Complex ExpInjectivityRadius Set Metric
open scoped Real

private noncomputable abbrev polarExp (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.exp p.1 * Real.cos p.2, Real.exp p.1 * Real.sin p.2)

private theorem coordinates (p : ℝ × ℝ) : polarExp p =
    equivRealProdCLM (exp (equivRealProdCLM.symm p)) := by
  change _ = ((exp _).re, (exp _).im)
  simp [polarExp, exp_re, exp_im, equivRealProdCLM_symm_apply]

-- Lebl II, Exercise 8.5.3(a,c): exactly the punctured plane is attained, and each fiber there
-- contains an injective integer-indexed family of actual Cartesian preimages.
example : range polarExp = {0}ᶜ ∧ ∀ w : ℝ × ℝ, w ≠ 0 → (polarExp ⁻¹' {w}).Infinite := by
  let e := equivRealProdCLM
  have lifts (w : ℝ × ℝ) (hw : w ≠ 0) : (polarExp ⁻¹' {w}).Infinite := by
    let z := e.symm w
    have hz : z ≠ 0 := by intro h; exact hw (e.symm.injective (h.trans e.symm.map_zero.symm))
    let lift (k : ℤ) := log z + k * (2 * π * I)
    have inj : Function.Injective (fun k => e (lift k)) := by
      intro j k h
      have eq := e.injective h
      change log z + (j : ℂ) * (2 * π * I) = log z + (k : ℂ) * (2 * π * I) at eq
      exact_mod_cast mul_right_cancel₀ two_pi_I_ne_zero (add_left_cancel eq)
    apply (infinite_range_of_injective inj).mono
    rintro _ ⟨k, rfl⟩
    change polarExp (e (lift k)) = w
    rw [coordinates]; change e (exp (e.symm (e (lift k)))) = w
    have hk : exp (lift k) = z := ((exp_periodic.int_mul k) _).trans (exp_log hz)
    rw [e.symm_apply_apply, hk]
    exact e.apply_symm_apply w
  refine ⟨?_, lifts⟩; ext w; constructor
  · rintro ⟨p, rfl⟩; change polarExp p ≠ 0; rw [coordinates]
    exact fun h => exp_ne_zero _ (e.injective (h.trans e.map_zero.symm))
  · intro hw; obtain ⟨p, hp⟩ := (lifts w hw).nonempty; exact ⟨p, hp⟩

-- Part (b): the actual real Fréchet derivative is an invertible real linear map at each point.
example (p : ℝ × ℝ) : ∃ D : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ,
    HasFDerivAt polarExp D.toContinuousLinearMap p := by
  let e := equivRealProdCLM
  let A := ((ContinuousLinearEquiv.unitsEquivAut ℂ) (Units.mk0 (exp (e.symm p)) (exp_ne_zero _)))
  have hA : HasFDerivAt exp (A.restrictScalars ℝ).toContinuousLinearMap (e.symm p) := by
    convert (hasDerivAt_exp (e.symm p)).hasFDerivAt.restrictScalars ℝ using 1
    ext x; rfl
  refine ⟨(e.symm.trans (A.restrictScalars ℝ)).trans e, ?_⟩
  rw [show polarExp = fun q => e (exp (e.symm q)) from funext coordinates]
  exact e.hasFDerivAt.comp p (hA.comp p e.symm.hasFDerivAt)

-- The negative real axis supplies a genuine tie: −1 belongs to the closed critical image only.
example : (-1 : ℂ) ∉ exp '' ball 0 π ∧ (-1 : ℂ) ∈ exp '' closedBall 0 π := by
  rw [(disk_images 0 π).1, (disk_images 0 π).2]; simp [log_neg_one]

-- The nearest representative depends on the center, not just the principal branch at zero.
example : IsLeast {d : ℝ | ∃ z : ℂ, exp z = 1 ∧ dist z (2 * π * I) = d} 0 := by
  simpa using (nearest_logarithm (2 * π * I) (w := 1) one_ne_zero).2

-- Radius π distinguishes the two kinds of disk at every center, not only at the origin.
example (c : ℂ) : InjOn exp (ball c π) ∧ ¬ InjOn exp (closedBall c π) := by
  rw [(injectivity_radii c π).1, (injectivity_radii c π).2]; simp
