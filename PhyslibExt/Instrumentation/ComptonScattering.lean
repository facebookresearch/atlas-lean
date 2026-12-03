/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# The Compton scattering energy relation

## i. Overview

Energy and momentum conservation for a photon and a free electron initially at rest give the
energy and wavelength of the scattered photon and the electron's recoil energy.

## ii. Key result

- `WantedExt.Physics.compton_scattering_energy`: the scattering formulas and the strict increase
  of recoil energy with angle on `[0, π]`.
-/

open Set

namespace WantedExt.Physics

open Real InnerProductGeometry
open scoped RealInnerProductSpace

-- Keep the two inherited hypotheses and their names for callers of the original statement.
set_option linter.unusedVariables false in
/-- Let `m > 0` be the electron mass, `c > 0` the speed of light and `h > 0` Planck's constant. A
photon with energy `E > 0` and momentum `(E / c) • e`, for a unit vector `e` of `ℝ³`, collides
elastically with a free electron at rest. After the collision the photon has energy `E' > 0` and
momentum `(E' / c) • e'`, for a unit vector `e'` whose angle to `e` is `θ ∈ [0, π]`, and the
electron has momentum `pₑ` and energy `Eₑ = √((m c²)² + c² ‖pₑ‖²)`. Total energy
`E + m c² = E' + Eₑ` and total momentum `(E / c) • e = (E' / c) • e' + pₑ` are conserved. Then

* `E' = E / (1 + (E / (m c²)) (1 - cos θ))` and `1 / E' - 1 / E = (1 - cos θ) / (m c²)`;
* with `λ = h c / E` and `λ' = h c / E'`, the Compton shift is `λ' - λ = (h / (m c)) (1 - cos θ)`;
* the electron's kinetic energy is `Eₑ - m c² = E - E'`, and, as a function of the scattering angle
  by the first item, `θ ↦ E - E / (1 + (E / (m c²)) (1 - cos θ))` is `0` at `θ = 0` and strictly
  increasing on `[0, π]`.

The electron's binding energy is neglected: the target is free and at rest.

Source: MIT Department of Physics, *Compton Scattering* (Junior Lab guide, 8.13–8.14), Eq. (1) and
Eq. (C4); A. H. Compton, *A quantum theory of the scattering of X-rays by light elements*,
Physical Review 21 (1923), 483–502. -/
public theorem compton_scattering_energy {m c h E E' θ : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hh : 0 < h) (hE : 0 < E) (hE' : 0 < E') (e e' pₑ : EuclideanSpace ℝ (Fin 3))
    (he : ‖e‖ = 1) (he' : ‖e'‖ = 1) (hθ : θ ∈ Icc 0 π) (hangle : angle e e' = θ)
    (hEnergy : E + m * c ^ 2 = E' + √((m * c ^ 2) ^ 2 + c ^ 2 * ‖pₑ‖ ^ 2))
    (hMomentum : (E / c) • e = (E' / c) • e' + pₑ) :
    (E' = E / (1 + (E / (m * c ^ 2)) * (1 - cos θ)) ∧
      1 / E' - 1 / E = (1 - cos θ) / (m * c ^ 2)) ∧
    (h * c / E' - h * c / E = h / (m * c) * (1 - cos θ)) ∧
    (√((m * c ^ 2) ^ 2 + c ^ 2 * ‖pₑ‖ ^ 2) - m * c ^ 2 = E - E' ∧
      E - E / (1 + (E / (m * c ^ 2)) * (1 - cos 0)) = 0 ∧
      StrictMonoOn (fun φ : ℝ => E - E / (1 + (E / (m * c ^ 2)) * (1 - cos φ))) (Icc 0 π)) := by
  clear hh hθ
  have hmc : 0 < m * c ^ 2 := by positivity
  have hratio : 0 < E / (m * c ^ 2) := div_pos hE hmc
  have hden (φ : ℝ) : 0 < 1 + (E / (m * c ^ 2)) * (1 - cos φ) :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg hratio.le (sub_nonneg.mpr (cos_le_one φ)))
  -- Momentum conservation and the two unit directions determine the squared recoil momentum.
  have hp : pₑ = (E / c) • e - (E' / c) • e' := eq_sub_of_add_eq' hMomentum.symm
  have hi : ⟪e, e'⟫ = cos θ := by
    rw [inner_eq_cos_angle_of_norm_eq_one he he', hangle]
  have hnorm : c ^ 2 * ‖pₑ‖ ^ 2 = E ^ 2 + E' ^ 2 - 2 * E * E' * cos θ := by
    rw [hp, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, hi]
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hE hc),
      abs_of_pos (div_pos hE' hc), he, he', mul_one]
    field_simp [hc.ne']
    ring
  -- Squaring the relativistic electron energy cancels the common terms.
  have hroot : √((m * c ^ 2) ^ 2 + c ^ 2 * ‖pₑ‖ ^ 2) = E - E' + m * c ^ 2 := by
    linarith only [hEnergy]
  have hsq := Real.sq_sqrt (show 0 ≤ (m * c ^ 2) ^ 2 + c ^ 2 * ‖pₑ‖ ^ 2 by positivity)
  rw [hroot, hnorm] at hsq
  have hkin : m * c ^ 2 * (E - E') = E * E' * (1 - cos θ) := by
    ring_nf at hsq ⊢
    linarith only [hsq]
  have hout : E' = E / (1 + (E / (m * c ^ 2)) * (1 - cos θ)) := by
    apply (eq_div_iff (hden θ).ne').2
    calc
      _ = E' + (E * E' * (1 - cos θ)) / (m * c ^ 2) := by ring
      _ = E := by rw [← hkin, mul_div_cancel_left₀ _ hmc.ne']; ring
  have hrecip : 1 / E' - 1 / E = (1 - cos θ) / (m * c ^ 2) := by
    apply (eq_div_iff hmc.ne').2
    calc
      _ = (m * c ^ 2 * (E - E')) / (E * E') := by
        field_simp [hE.ne', hE'.ne']
      _ = 1 - cos θ := by rw [hkin, mul_div_cancel_left₀ _ (mul_ne_zero hE.ne' hE'.ne')]
  refine ⟨⟨hout, hrecip⟩, ?_, ?_, ?_, ?_⟩
  · calc
      h * c / E' - h * c / E = h * c * (1 / E' - 1 / E) := by ring
      _ = h / (m * c) * (1 - cos θ) := by
        rw [hrecip]
        field_simp [hm.ne', hc.ne']
  · rw [hroot]
    ring
  · simp
  · intro a ha b hb hab
    have hlt : 1 + (E / (m * c ^ 2)) * (1 - cos a) <
        1 + (E / (m * c ^ 2)) * (1 - cos b) := by
      exact add_lt_add_of_le_of_lt le_rfl
        (mul_lt_mul_of_pos_left (sub_lt_sub_left (strictAntiOn_cos ha hb hab) 1) hratio)
    exact sub_lt_sub_left (div_lt_div_of_pos_left hE (hden a) hlt) E

end WantedExt.Physics
