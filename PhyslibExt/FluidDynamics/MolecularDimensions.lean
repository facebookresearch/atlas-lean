/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Inferring molecular dimensions from viscosity and diffusion

Positive molecular-size inference in Einstein's stipulated dilute-sphere model.

## i. Overview

Einstein's molecular-size inference is an inverse problem for two stipulated dilute-sphere
model equations. The viscosity increment determines `N * a^3`, and diffusion determines
`N * a`, where `a` is the molecular hydrodynamic radius and `N` is Avogadro's number.
The functions `inferredRadius` and `inferredAvogadro` give the unique positive solution.
This file does not derive either model law from fluid mechanics.

The coefficient is a positive parameter: the original dissertation used `1`, while the
1911 correction gives `5/2`. Comparisons keep the measurements fixed and do not reconstruct
Einstein's numerical estimates.

## ii. Key results

- `inferred_fits`: the inferred pair satisfies both original model equations.
- `existsUnique_fit`: those equations have exactly one positive pair of solutions.
- `correctedAvogadro`: the fixed-data change from coefficient `1` to `5/2`.

## iii. Table of contents

- A. Positive measurements and inference formulas
- B. Equivalence of the model equations and the unique positive solution
- C. Dependence on the viscosity coefficient

## iv. References

- A. Einstein, *Eine neue Bestimmung der Moleküldimensionen*, Annalen der Physik 324
  (1906), 289–306, DOI: 10.1002/andp.19063240204 (the dissertation submitted in 1905).
- A. Einstein, *Berichtigung zu meiner Arbeit: Eine neue Bestimmung der
  Moleküldimensionen*, Annalen der Physik 339 (1911), 591–592,
  DOI: 10.1002/andp.19113390313.
- M. Duerinckx and A. Gloria, *On Einstein's Effective Viscosity Formula*, EMS Press
  (2023), §1.1, DOI: 10.4171/MEMS/7.
-/

@[expose] public section

namespace MolecularDimensions

/-! ## A. Positive measurements and inference formulas -/

/-- Positive data for the dilute-sphere inverse problem. The concentration is mass of solute
per unit solution volume; the increment is the relative increase of viscosity. -/
structure Measurements where
  /-- Molar gas constant. -/
  gasConstant : ℝ
  /-- Absolute temperature. -/
  temperature : ℝ
  /-- Solvent viscosity. -/
  viscosity : ℝ
  /-- Measured translational diffusion coefficient. -/
  diffusivity : ℝ
  /-- Solute molar mass. -/
  molarMass : ℝ
  /-- Solute mass concentration. -/
  concentration : ℝ
  /-- Relative viscosity increment. -/
  increment : ℝ
  gasConstant_pos : 0 < gasConstant
  temperature_pos : 0 < temperature
  viscosity_pos : 0 < viscosity
  diffusivity_pos : 0 < diffusivity
  molarMass_pos : 0 < molarMass
  concentration_pos : 0 < concentration
  increment_pos : 0 < increment

/-- A positive radius `a` and count per mole `N` fit both the viscosity and diffusion
measurements at viscosity coefficient `β`. These are model hypotheses, not a Stokes-flow proof. -/
def Fits (p : Measurements) (β a N : ℝ) : Prop :=
  0 < a ∧ 0 < N ∧
    p.increment = β * (4 * Real.pi / 3) * (p.concentration / p.molarMass) * N * a ^ 3 ∧
    p.diffusivity = p.gasConstant * p.temperature / (6 * Real.pi * p.viscosity * a * N)

/-- The product `N * a` prescribed by the diffusion measurement. -/
noncomputable def diffusionProduct (p : Measurements) : ℝ :=
  p.gasConstant * p.temperature / (6 * Real.pi * p.viscosity * p.diffusivity)

/-- The product `N * a^3` prescribed by the viscosity measurement when `β > 0`.
Outside that domain this is only a totalized real expression. -/
noncomputable def viscosityProduct (p : Measurements) (β : ℝ) : ℝ :=
  3 * p.molarMass * p.increment / (4 * Real.pi * β * p.concentration)

/-- The diffusion measurement prescribes a strictly positive product. -/
lemma diffusionProduct_pos (p : Measurements) : 0 < diffusionProduct p := by
  exact div_pos (mul_pos p.gasConstant_pos p.temperature_pos)
    (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) p.viscosity_pos) p.diffusivity_pos)

/-- A positive viscosity coefficient prescribes a strictly positive cubic product. -/
lemma viscosityProduct_pos (p : Measurements) {β : ℝ} (hβ : 0 < β) :
    0 < viscosityProduct p β := by
  exact div_pos (mul_pos (mul_pos (by norm_num) p.molarMass_pos) p.increment_pos)
    (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hβ) p.concentration_pos)

/-- Radius obtained by dividing the prescribed cubic product by the linear one.
It describes a molecular radius only for `β > 0`. -/
noncomputable def inferredRadius (p : Measurements) (β : ℝ) : ℝ :=
  Real.sqrt (viscosityProduct p β / diffusionProduct p)

/-- Count per mole inferred from the radius and diffusion measurement, for `β > 0`. -/
noncomputable def inferredAvogadro (p : Measurements) (β : ℝ) : ℝ :=
  diffusionProduct p / inferredRadius p β

/-- The inferred radius is positive on the physical coefficient domain. -/
lemma inferredRadius_pos (p : Measurements) {β : ℝ} (hβ : 0 < β) :
    0 < inferredRadius p β := by
  exact Real.sqrt_pos.mpr (div_pos (viscosityProduct_pos p hβ) (diffusionProduct_pos p))

/-- The inferred molecular count per mole is positive. -/
lemma inferredAvogadro_pos (p : Measurements) {β : ℝ} (hβ : 0 < β) :
    0 < inferredAvogadro p β := by
  exact div_pos (diffusionProduct_pos p) (inferredRadius_pos p hβ)

/-! ## B. Equivalence of the model equations and the unique positive solution -/

private lemma product_solution {q r a N : ℝ} (hq : 0 < q) (hr : 0 < r)
    (ha : 0 < a) (hlinear : N * a = q) (hcubic : N * a ^ 3 = r) :
    a = Real.sqrt (r / q) ∧ N = q / Real.sqrt (r / q) := by
  have ha2 : a ^ 2 = r / q := by
    apply (eq_div_iff (ne_of_gt hq)).mpr
    calc
      a ^ 2 * q = N * a ^ 3 := by rw [← hlinear]; ring
      _ = r := hcubic
  have heq : Real.sqrt (r / q) = a :=
    (Real.sqrt_eq_iff_eq_sq (le_of_lt (div_pos hr hq)) (le_of_lt ha)).mpr ha2.symm
  refine ⟨heq.symm, ?_⟩
  rw [heq]
  exact (eq_div_iff (ne_of_gt ha)).mpr hlinear

private lemma diffusion_iff (p : Measurements) {a N : ℝ} (ha : 0 < a) (hN : 0 < N) :
    p.diffusivity = p.gasConstant * p.temperature / (6 * Real.pi * p.viscosity * a * N) ↔
      N * a = diffusionProduct p := by
  have hd : 6 * Real.pi * p.viscosity * a * N ≠ 0 :=
    ne_of_gt (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos)
      p.viscosity_pos) ha) hN)
  have hq : 6 * Real.pi * p.viscosity * p.diffusivity ≠ 0 :=
    ne_of_gt (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos)
      p.viscosity_pos) p.diffusivity_pos)
  unfold diffusionProduct
  rw [eq_div_iff hd, eq_div_iff hq]
  constructor <;> intro h <;> linear_combination h

private lemma viscosity_iff (p : Measurements) {β a N : ℝ} (hβ : 0 < β) :
    p.increment = β * (4 * Real.pi / 3) * (p.concentration / p.molarMass) * N * a ^ 3 ↔
      N * a ^ 3 = viscosityProduct p β := by
  have hm : p.molarMass ≠ 0 := ne_of_gt p.molarMass_pos
  have hd : 4 * Real.pi * β * p.concentration ≠ 0 :=
    ne_of_gt (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hβ) p.concentration_pos)
  unfold viscosityProduct
  rw [eq_div_iff hd]
  constructor
  · intro h
    field_simp [hm] at h
    linear_combination -h
  · intro h
    field_simp [hm]
    linear_combination -h

/-- The two physical model equations prescribe the linear and cubic radius products. -/
lemma fits_iff_products (p : Measurements) {β a N : ℝ} (hβ : 0 < β) :
    Fits p β a N ↔ 0 < a ∧ 0 < N ∧ N * a = diffusionProduct p ∧
      N * a ^ 3 = viscosityProduct p β := by
  constructor
  · rintro ⟨ha, hN, hv, hd⟩
    exact ⟨ha, hN, (diffusion_iff p ha hN).mp hd, (viscosity_iff p hβ).mp hv⟩
  · rintro ⟨ha, hN, hd, hv⟩
    exact ⟨ha, hN, (viscosity_iff p hβ).mpr hv, (diffusion_iff p ha hN).mpr hd⟩

/-- The inferred values satisfy both original model equations, not just their quotient. -/
lemma inferred_fits (p : Measurements) {β : ℝ} (hβ : 0 < β) :
    Fits p β (inferredRadius p β) (inferredAvogadro p β) := by
  apply (fits_iff_products p hβ).mpr
  refine ⟨inferredRadius_pos p hβ, inferredAvogadro_pos p hβ, ?_, ?_⟩
  · unfold inferredAvogadro
    field_simp [ne_of_gt (inferredRadius_pos p hβ)]
  · have hs : inferredRadius p β ^ 2 = viscosityProduct p β / diffusionProduct p :=
      Real.sq_sqrt (le_of_lt (div_pos (viscosityProduct_pos p hβ) (diffusionProduct_pos p)))
    calc
      inferredAvogadro p β * inferredRadius p β ^ 3 =
          diffusionProduct p * inferredRadius p β ^ 2 := by
        unfold inferredAvogadro
        field_simp [ne_of_gt (inferredRadius_pos p hβ)]
      _ = viscosityProduct p β := by
        rw [hs]
        field_simp [ne_of_gt (diffusionProduct_pos p)]

/-- The full positive solution set consists of exactly the inferred radius and molecular count. -/
theorem fits_iff_inferred (p : Measurements) {β a N : ℝ} (hβ : 0 < β) :
    Fits p β a N ↔ a = inferredRadius p β ∧ N = inferredAvogadro p β := by
  constructor
  · intro h
    obtain ⟨ha, _, hq, hr⟩ := (fits_iff_products p hβ).mp h
    exact product_solution (diffusionProduct_pos p) (viscosityProduct_pos p hβ) ha hq hr
  · rintro ⟨rfl, rfl⟩
    exact inferred_fits p hβ

/-- The viscosity and diffusion measurements determine exactly one positive pair of
molecular radius and Avogadro's number within the stipulated dilute-sphere model. -/
theorem existsUnique_fit (p : Measurements) {β : ℝ} (hβ : 0 < β) :
    ∃! pair : ℝ × ℝ, Fits p β pair.1 pair.2 := by
  refine ⟨(inferredRadius p β, inferredAvogadro p β), inferred_fits p hβ, ?_⟩
  intro pair h
  obtain ⟨ha, hN⟩ := (fits_iff_inferred p hβ).mp h
  exact Prod.ext ha hN

/-- The inferred radius in the explicit measurement form, with the prescribed diffusion
product `q = R*T/(6*π*η*D)`. The physical domain is `β > 0`. -/
lemma inferredRadius_eq (p : Measurements) (β : ℝ) :
    inferredRadius p β = Real.sqrt (3 * p.molarMass * p.increment /
      (4 * Real.pi * β * p.concentration * diffusionProduct p)) := by
  rw [inferredRadius, viscosityProduct, div_div]

/-! ## C. Dependence on the viscosity coefficient -/

/-- On fixed measurements, multiplying the viscosity coefficient by `k > 0` divides the
inferred radius by `sqrt k`. -/
lemma inferredRadius_mul (p : Measurements) {β k : ℝ} (hβ : 0 < β) (hk : 0 < k) :
    inferredRadius p (k * β) = inferredRadius p β / Real.sqrt k := by
  have hq := ne_of_gt (diffusionProduct_pos p)
  have hc := ne_of_gt p.concentration_pos
  have hpi := ne_of_gt Real.pi_pos
  have heq : viscosityProduct p (k * β) / diffusionProduct p =
      (viscosityProduct p β / diffusionProduct p) / k := by
    unfold viscosityProduct
    field_simp [hq, hc, hpi, ne_of_gt hβ, ne_of_gt hk]
  unfold inferredRadius
  rw [heq, Real.sqrt_div (le_of_lt (div_pos (viscosityProduct_pos p hβ) (diffusionProduct_pos p)))]

/-- On fixed data, the inferred count per mole scales with the square root of the
coefficient in the viscosity law. -/
lemma inferredAvogadro_mul (p : Measurements) {β k : ℝ} (hβ : 0 < β) (hk : 0 < k) :
    inferredAvogadro p (k * β) = Real.sqrt k * inferredAvogadro p β := by
  unfold inferredAvogadro
  rw [inferredRadius_mul p hβ hk]
  field_simp [ne_of_gt (inferredRadius_pos p hβ), ne_of_gt (Real.sqrt_pos.mpr hk)]

/-- Replacing the original viscosity coefficient `1` by the corrected `5/2` multiplies
Avogadro's number inferred from the same measurements by `sqrt (5/2)`. -/
theorem correctedAvogadro (p : Measurements) :
    inferredAvogadro p (5 / 2) = Real.sqrt (5 / 2) * inferredAvogadro p 1 := by
  simpa using inferredAvogadro_mul p (β := 1) (k := 5 / 2) (by norm_num) (by norm_num)

/-- A zero viscosity coefficient cannot fit a strictly positive viscosity increment. -/
lemma not_fits_zero_coefficient (p : Measurements) (a N : ℝ) : ¬ Fits p 0 a N := by
  rintro ⟨_, _, hv, _⟩
  simp only [zero_mul] at hv
  exact (ne_of_gt p.increment_pos) hv

end MolecularDimensions
