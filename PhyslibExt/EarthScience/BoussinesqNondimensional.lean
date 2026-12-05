/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.CompMul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Diffusive scaling of a Boussinesq layer

## i. Coordinates and equations

Coordinate zero is time and the next three are Cartesian spatial coordinates, with the last
one pointing upwards. The momentum equation includes pressure, viscosity and thermal buoyancy.
The model also imposes incompressibility and heat advection–diffusion.

## ii. Scaling

For layer depth `H` the diffusion time is `H²/κ`. The velocity scale is `κ/H`, the pressure
scale is `ρ₀κν/H²`, and a temperature is `T₀ + ΔT θ`. We compare the two differential equations
at corresponding points. Mathlib takes derivatives to be zero where undefined; for classical
fields the operators here are ordinary partial derivatives. This is a change of variables,
not an existence or stability theorem. No critical Rayleigh number is asserted.

## iii. Reference

* D. Slinn, *Hydrodynamic Stability*, Lecture 11, “Rayleigh–Bénard solution continued”,
  University of Florida (thermal diffusion scales and the Prandtl and Rayleigh numbers).
-/

@[expose] public section

namespace EarthScience.Boussinesq

/-- One scalar field on time and three spatial coordinates. -/
abbrev ScalarField := (Fin 4 → ℝ) → ℝ

/-- The partial derivative with respect to a single physical or scaled coordinate. -/
noncomputable def partialAt (i : Fin 4) (f : ScalarField) (z : Fin 4 → ℝ) : ℝ :=
  deriv (fun a ↦ f (Function.update z i a)) (z i)

/-- Coordinates measured in diffusion times and layer depths. -/
noncomputable def scaledPoint (H κ : ℝ) (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i ↦ Fin.cases (κ / H ^ 2) (fun _ ↦ 1 / H) i * z i

/-- Restore a dimensional field from its offset, amplitude and nondimensional values. -/
noncomputable def restore (H κ offset amplitude : ℝ) (f : ScalarField) : ScalarField :=
  fun z ↦ offset + amplitude * f (scaledPoint H κ z)

/-- The spatial Laplacian, omitting the time coordinate. -/
noncomputable def laplacian (f : ScalarField) (z : Fin 4 → ℝ) : ℝ :=
  ∑ j : Fin 3, partialAt j.succ (partialAt j.succ f) z

/-- The material derivative in the velocity field `u`. -/
noncomputable def material (u : Fin 3 → ScalarField) (f : ScalarField) (z : Fin 4 → ℝ) : ℝ :=
  partialAt 0 f z + ∑ j : Fin 3, u j z * partialAt j.succ f z

/-- Incompressibility, the three momentum balances and the heat equation at a point. The
coefficients are inertia, pressure-gradient multiplier, viscosity, buoyancy and thermal
diffusivity; `reference` is the temperature of zero buoyancy. -/
def EquationsAt (inertia pressure viscosity buoyancy diffusivity reference : ℝ)
    (u : Fin 3 → ScalarField) (p T : ScalarField) (z : Fin 4 → ℝ) : Prop :=
  (∑ j : Fin 3, partialAt j.succ (u j) z) = 0 ∧
  (∀ j : Fin 3, inertia * material u (u j) z = -pressure * partialAt j.succ p z +
      viscosity * laplacian (u j) z + buoyancy * (T z - reference) * (if j = 2 then 1 else 0)) ∧
  material u T z = diffusivity * laplacian T z

private theorem partial_restore (i : Fin 4) (H κ offset amplitude : ℝ) (f : ScalarField)
    (z : Fin 4 → ℝ) : partialAt i (restore H κ offset amplitude f) z =
    amplitude * (Fin.cases (κ / H ^ 2) (fun _ ↦ 1 / H) i) * partialAt i f (scaledPoint H κ z) := by
  let s : Fin 4 → ℝ := Fin.cases (κ / H ^ 2) (fun _ ↦ 1 / H)
  have upd (a : ℝ) : scaledPoint H κ (Function.update z i a) =
      Function.update (scaledPoint H κ z) i (s i * a) := by
    funext j
    by_cases h : j = i
    · subst j; simp [scaledPoint, s]
    · simp [scaledPoint, Function.update_of_ne h]
  unfold partialAt restore
  simp_rw [upd]
  rw [deriv_const_add, deriv_const_mul_field]
  have hd := deriv_comp_mul_left (s i) (fun a ↦ f (Function.update (scaledPoint H κ z) i a)) (z i)
  change deriv (fun a ↦ f (Function.update (scaledPoint H κ z) i (s i * a))) (z i) = _ at hd
  rw [hd]
  exact (mul_assoc _ _ _).symm

private theorem laplacian_restore (H κ offset A : ℝ) (f : ScalarField) (z : Fin 4 → ℝ) :
    laplacian (restore H κ offset A f) z = (A * (1 / H) * (1 / H)) *
      laplacian f (scaledPoint H κ z) := by
  unfold laplacian
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hf : partialAt j.succ (restore H κ offset A f) =
      restore H κ 0 (A * (1 / H)) (partialAt j.succ f) := by
    funext z; simp [partial_restore, restore]
  rw [hf, partial_restore]; simp

private theorem material_restore (H κ offset A : ℝ) (u : Fin 3 → ScalarField) (f : ScalarField)
    (z : Fin 4 → ℝ) : material (fun j ↦ restore H κ 0 (κ / H) (u j)) (restore H κ offset A f) z =
      (A * (κ / H ^ 2)) * material u f (scaledPoint H κ z) := by
  simp only [material, partial_restore, Fin.cases_zero, Fin.cases_succ, restore, zero_add,
    mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- **Boussinesq nondimensionalization.** At a physical point `z`, the dimensional Boussinesq
balances hold exactly when the dimensionless fields satisfy the normalized balances at its
scaled coordinates. The inertial multiplier is `1/Pr` with `Pr = ν/κ` and the buoyancy
multiplier is `Ra = g α ΔT H³/(νκ)`. The pressure and temperature offset have not been dropped
from the dimensional equations. -/
theorem diffusiveScaling {H κ ν ρ₀ ΔT g α : ℝ} (hH : 0 < H) (hκ : 0 < κ)
    (hν : 0 < ν) (hρ : 0 < ρ₀) (hT : 0 < ΔT) (T₀ : ℝ)
    (u : Fin 3 → ScalarField) (p θ : ScalarField) (z : Fin 4 → ℝ) :
    EquationsAt 1 (1 / ρ₀) ν (g * α) κ T₀ (fun j ↦ restore H κ 0 (κ / H) (u j))
        (restore H κ 0 (ρ₀ * κ * ν / H ^ 2) p) (restore H κ T₀ ΔT θ) z ↔
    EquationsAt (1 / (ν / κ)) 1 1 (g * α * ΔT * H ^ 3 / (ν * κ)) 1 0
        u p θ (scaledPoint H κ z) := by
  unfold EquationsAt
  simp only [partial_restore, Fin.cases_succ, laplacian_restore, material_restore, one_mul,
    restore, add_sub_cancel_left, sub_zero, neg_one_mul]
  have hd (s : Fin 3 → ℝ) : (∑ i, κ / H * (1 / H) * s i) = κ / H * (1 / H) * ∑ i, s i := by
    rw [Finset.mul_sum]
  rw [hd]
  refine and_congr ?_ (and_congr (forall_congr' fun j ↦ ?_) ?_)
  · simp [hκ.ne', hH.ne']
  · field_simp [hκ.ne', hH.ne', hν.ne', hρ.ne']
  · field_simp [hκ.ne', hH.ne', hT.ne']

end EarthScience.Boussinesq
