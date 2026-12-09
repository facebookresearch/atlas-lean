/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Domains.Physics.FluidMechanics.FreeMolecularFlatPlate

/-!
# Free-molecular flat-plate coefficients in the hypersonic limit

The private lemma `signed_flux_limit` proves convergence of the Gaussian
signed normal flux by dominated convergence for nonnegative normal speed. Resolving the limiting
normal momentum gives the specular and impact drag and lift coefficients.

## Main results

* `WantedExt.Physics.free_molecular_flat_plate_hypersonic_limit` proves the coefficient limits
  for `0 ≤ α ≤ π / 2`, the cotangent ratio for positive angle,
  and the undefined ratio at zero.

Source: J. R. Stalder and V. J. Zurick, *Theoretical Aerodynamic Characteristics of Bodies in a
Free-Molecule-Flow Field*, NACA Technical Note 2423 (1951), Summary and Introduction (the
free-molecule model and the speed ratio), "Force Due to Molecular Reflection Analogous to
Hypersonic Flow" (half the specular coefficients), "Discussion and Results: Flat Plate" (the
limits as the speed ratio tends to infinity, and the lift-drag ratio `cot α`), and the Appendix,
flat-plate equations (A1)–(A4).
-/

public section

namespace Domains.Physics

open Filter MeasureTheory ProbabilityTheory Real Topology
open Domains.Physics.FluidMechanics.FreeMolecularFlatPlate

private theorem signed_flux_limit (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun s : ℝ => ∫ t : ℝ, (a + t / s) * |a + t / s|
      ∂gaussianReal 0 (1 / 2)) atTop (𝓝 (a ^ 2)) := by
  have hsq : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 (1 / 2)) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1 / 2) 2).integrable_sq
  have hbound : Integrable (fun t : ℝ => 2 * a ^ 2 + 2 * t ^ 2)
      (gaussianReal 0 (1 / 2)) := (integrable_const _).add (hsq.const_mul 2)
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := gaussianReal 0 (1 / 2)) (l := atTop)
    (F := fun (s t : ℝ) => (a + t / s) * |a + t / s|)
    (f := fun _ => a * |a|) (fun t => 2 * a ^ 2 + 2 * t ^ 2)
    (.of_forall fun s => by fun_prop) ?_ hbound ?_
  · simpa [abs_of_nonneg ha, pow_two] using h
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    exact .of_forall fun t => by
      have hs0 : 0 < s := by linarith
      have ht : |t / s| ≤ |t| := by
        rw [abs_div, abs_of_pos hs0]
        exact div_le_self (abs_nonneg t) hs
      have hx : |a + t / s| ≤ |a| + |t| := (abs_add_le _ _).trans (by linarith)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
      nlinarith [sq_nonneg (|a| - |t|), sq_abs a, sq_abs t,
        abs_nonneg (a + t / s), abs_nonneg a, abs_nonneg t]
  · exact .of_forall fun t => by
      have ht : Tendsto (fun s : ℝ => a + t / s) atTop (𝓝 a) := by
        simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => a) atTop (𝓝 a)).add
          ((tendsto_const_nhds : Tendsto (fun _ : ℝ => t) atTop (𝓝 t)).div_atTop tendsto_id)
      exact ht.mul ht.abs

/-- For `0 ≤ α ≤ π / 2`, the specular free-molecular flat-plate drag and lift coefficients tend
as the speed ratio tends to infinity to `4 * sin α ^ 3` and `4 * sin α ^ 2 * cos α`.
The limiting lift-to-drag ratio is `cot α` for positive angle, including `π / 2`; at zero angle
both limiting coefficients vanish and the ratio is undefined, represented by `none`.
Destroying normal momentum while retaining tangential velocity gives half the specular limits,
as in Newtonian impact theory.

The finite-speed model uses a Maxwellian thermal velocity superimposed on the stream velocity,
with the most probable thermal speed as velocity unit and both plate faces exposed to the same
stream. The pair's components are drag and lift, respectively.

Source: J. R. Stalder and V. J. Zurick, *Theoretical Aerodynamic Characteristics of Bodies in a
Free-Molecule-Flow Field*, NACA Technical Note 2423 (1951), Summary and Introduction (the
free-molecule model and the speed ratio), "Force Due to Molecular Reflection Analogous to
Hypersonic Flow" (half the specular coefficients), "Discussion and Results: Flat Plate" (the
limits as the speed ratio tends to infinity, and the lift-drag ratio `cot α`), and the Appendix,
flat-plate equations (A1)–(A4). -/
public theorem free_molecular_flat_plate_hypersonic_limit (α : ℝ)
    (hα0 : 0 ≤ α) (hαπ : α ≤ π / 2) :
    let specular := freeMolecularFlatPlateCoefficients 2 α
    let impact := freeMolecularFlatPlateCoefficients 1 α
    let dragLimit := 4 * sin α ^ 3
    let liftLimit := 4 * sin α ^ 2 * cos α
    let ratio : Option ℝ := if dragLimit = 0 then none else some (liftLimit / dragLimit)
    Tendsto (fun s => (specular s).1) atTop (𝓝 dragLimit) ∧
    Tendsto (fun s => (specular s).2) atTop (𝓝 liftLimit) ∧
    (0 < α → ratio = some (cot α)) ∧
    (α = 0 → dragLimit = 0 ∧ liftLimit = 0 ∧ ratio = none) ∧
    Tendsto (fun s => (impact s).1) atTop (𝓝 (dragLimit / 2)) ∧
    Tendsto (fun s => (impact s).2) atTop (𝓝 (liftLimit / 2))
    := by
  have hsin : 0 ≤ sin α := sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith [pi_pos])
  have hlim := signed_flux_limit (sin α) hsin
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [freeMolecularFlatPlateCoefficients, show (2 : ℝ) * 2 = 4 by norm_num,
      pow_succ, mul_assoc] using
      (hlim.const_mul 4).mul_const (sin α)
  · simpa [freeMolecularFlatPlateCoefficients, show (2 : ℝ) * 2 = 4 by norm_num] using
      (hlim.const_mul 4).mul_const (cos α)
  · intro hpos
    have hs : sin α ≠ 0 := (sin_pos_of_pos_of_lt_pi hpos (by linarith [pi_pos])).ne'
    have hd : 4 * sin α ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hs)
    simp only [hd, ↓reduceIte, Option.some.injEq, cot_eq_cos_div_sin]
    field_simp
  · rintro rfl
    simp
  · convert (hlim.const_mul 2).mul_const (sin α) using 1
    · simp [freeMolecularFlatPlateCoefficients]
    · congr 1
      ring
  · convert (hlim.const_mul 2).mul_const (cos α) using 1
    · simp [freeMolecularFlatPlateCoefficients]
    · congr 1
      ring

end Domains.Physics
