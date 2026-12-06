/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SyntheticDifferentialGeometry.Cahiers.CartesianFamilySubstitution

/-!
# Coefficient change for Cartesian Taylor-family substitution

For finite-basis augmented commutative real algebras with nilpotent augmentation ideals,
changing coefficients commutes with the extended formal-family maps and with substitution
of their coordinate tuples. Each coefficient algebra uses its own basis and valid bound.
-/

public section

noncomputable section

open scoped TensorProduct
open ContDiffTaylor

namespace SyntheticDifferentialGeometry.Cahiers

local notation "S(" n ")" => smoothFunctions (EuclideanSpace ℝ (Fin n))
local notation "F(" n ", " W ")" => S(n) ⊗[ℝ] W

variable {b m n : ℕ} {W V ι κ : Type*} [CommRing W] [Algebra ℝ W]
  [CommRing V] [Algebra ℝ V] [Finite ι] [Finite κ]
variable (basis : Module.Basis ι ℝ W) (α : W →ₐ[ℝ] ℝ) (k : ℕ)
  (hk : RingHom.ker α.toRingHom ^ (k + 1) = ⊥)
variable (basis' : Module.Basis κ ℝ V) (β : V →ₐ[ℝ] ℝ) (l : ℕ)
  (hl : RingHom.ker β.toRingHom ^ (l + 1) = ⊥)
variable (η : W →ₐ[ℝ] V) (coords : Fin m → F(b, W))

local notation "M(" d ")" => Algebra.TensorProduct.map (AlgHom.id ℝ S(d)) η
local notation "T" => evaluateFamilyTensor basis α k hk
local notation "T'" => evaluateFamilyTensor basis' β l hl

/-- Applying a coefficient algebra homomorphism after extended Taylor evaluation is the same
as first changing the coefficients and then evaluating on the coefficientwise image of the
coordinate tuple. The square holds even without an augmentation-preservation hypothesis. -/
theorem map_comp_evaluateFamilyTensor :
    (M(b)).comp (T coords) = (T' (fun i ↦ M(b) (coords i))).comp M(m) := by
  have hs : (M(b)).comp (evaluateFamily basis α k hk coords) =
      evaluateFamily basis' β l hl (fun i ↦ M(b) (coords i)) := by
    apply evaluateFamily_unique
    intro i
    simp only [AlgHom.comp_apply, evaluateFamily_coordinate]
  apply Algebra.TensorProduct.ext'
  intro f w
  have hf := AlgHom.congr_fun hs f
  simp only [AlgHom.comp_apply, evaluateFamilyTensor_tmul, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, map_mul, map_one] at hf ⊢
  rw [hf]

/-- The image of the substituted coordinate tuple is the tuple obtained by substituting
the coefficientwise images of the two original tuples. -/
theorem map_substitutedFamilyTuple (next : Fin n → F(m, W)) :
    (fun i ↦ M(b) (T coords (next i))) =
      fun i ↦ T' (fun j ↦ M(b) (coords j)) (M(m) (next i)) := by
  funext i
  exact AlgHom.congr_fun (map_comp_evaluateFamilyTensor basis α k hk basis' β l hl η coords)
    (next i)

/-- The coefficient-change square for the composite of two extended formal families. On the
changed side the evaluator takes the literal tuple obtained by substituting the two mapped
families, as in `evaluateFamilyTensor_comp`. -/
theorem map_comp_evaluateFamilyTensor_comp (next : Fin n → F(m, W)) :
    (M(b)).comp ((T coords).comp (T next)) =
      (T' (fun i ↦ T' (fun j ↦ M(b) (coords j)) (M(m) (next i)))).comp M(n) := by
  rw [evaluateFamilyTensor_comp basis α k hk coords basis k hk next,
    map_comp_evaluateFamilyTensor basis α k hk basis' β l hl η,
    map_substitutedFamilyTuple basis α k hk basis' β l hl η coords next]

end SyntheticDifferentialGeometry.Cahiers
