/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.Geometry.SyntheticDifferentialGeometry.Cahiers.CartesianVectorFieldCoefficientMap

/-!
# Coefficient homomorphisms of Cartesian identity-body automorphism groups

For square-zero augmentations, the native Cartesian offset equivalences transport the linear
map of the augmentation-ideal offsets to a homomorphism of the identity-body subgroups.
Its identity and composition laws come from the native tensor maps, and its kernel consists
of automorphisms whose offsets are killed by the coefficient map.
-/

public section

noncomputable section

open scoped TensorProduct
open ContDiffTaylor

namespace SyntheticDifferentialGeometry.Cahiers

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "S(" d ")" => smoothFunctions E(d)

variable {W V ι κ : Type*} [CommRing W] [Algebra ℝ W] [CommRing V] [Algebra ℝ V]
  [Finite ι] [Finite κ] {d : ℕ}
variable (α : W →ₐ[ℝ] ℝ) (β : V →ₐ[ℝ] ℝ) (η : W →ₐ[ℝ] V) (hη : β.comp η = α)
variable (basis : Module.Basis ι ℝ (RingHom.ker α.toRingHom))
variable (basis' : Module.Basis κ ℝ (RingHom.ker β.toRingHom))
variable (hα : RingHom.ker α.toRingHom ^ (1 + 1) = ⊥)
variable (hβ : RingHom.ker β.toRingHom ^ (1 + 1) = ⊥)

local notation "O" => identityBodyAutOffsetEquiv (d := d) α (augmentationUnitBasis α basis) hα
local notation "P" => identityBodyAutOffsetEquiv (d := d) β (augmentationUnitBasis β basis') hβ
local notation "L" => tensorAugmentationIdealCoefficientMap (d := d) α β η hη
local notation "M" => Algebra.TensorProduct.map (AlgHom.id ℝ S(d)) η

/-- The homomorphism on the actual identity-body subgroups: map each native offset by the
coefficient map and reconstruct the target automorphism by its native offset equivalence. -/
@[expose]
def identityBodyCoefficientHom : identityBodyAut α d →* identityBodyAut β d where
  toFun u := (P).symm (Multiplicative.ofAdd fun i ↦ L ((O u).toAdd i))
  map_one' := by
    apply (P).injective
    rw [MulEquiv.apply_symm_apply, (O).map_one, (P).map_one]
    apply Multiplicative.toAdd.injective
    funext i
    exact map_zero L
  map_mul' u v := by
    apply (P).injective
    rw [(P).map_mul, (O).map_mul]
    simp only [MulEquiv.apply_symm_apply]
    apply Multiplicative.toAdd.injective
    funext i
    exact map_add L ((O u).toAdd i) ((O v).toAdd i)

/-- The underlying target offset is the actual tensor coefficient map on the source offset. -/
theorem identityBodyCoefficientHom_offset_val (u : identityBodyAut α d) (i : Fin d) :
    ((P (identityBodyCoefficientHom α β η hη basis basis' hα hβ u)).toAdd i).val =
      M ((O u).toAdd i).val := by
  change ((P ((P).symm (Multiplicative.ofAdd fun j ↦ L ((O u).toAdd j)))).toAdd i).val = _
  rw [MulEquiv.apply_symm_apply]
  exact tensorAugmentationIdealCoefficientMap_val α β η hη _

/-- The identity coefficient map induces the identity homomorphism of the native subgroup. -/
theorem identityBodyCoefficientHom_id :
    identityBodyCoefficientHom (d := d) α α (AlgHom.id ℝ W) (AlgHom.comp_id α)
      basis basis hα hα = MonoidHom.id (identityBodyAut α d) := by
  apply MonoidHom.ext
  intro u
  apply (O).injective
  apply Multiplicative.toAdd.injective
  funext i
  apply Subtype.ext
  change ((O (identityBodyCoefficientHom α α (AlgHom.id ℝ W) (AlgHom.comp_id α)
    basis basis hα hα u)).toAdd i).val = ((O u).toAdd i).val
  rw [identityBodyCoefficientHom_offset_val, Algebra.TensorProduct.map_id, AlgHom.id_apply]

/-- The kernel consists of the native identity-body automorphisms for which the tensor map
kills every actual coordinate offset. -/
theorem identityBodyCoefficientHom_eq_one_iff (u : identityBodyAut α d) :
    identityBodyCoefficientHom α β η hη basis basis' hα hβ u = 1 ↔
      ∀ i : Fin d, M ((O u).toAdd i).val = 0 := by
  constructor
  · intro h i
    rw [← identityBodyCoefficientHom_offset_val α β η hη basis basis' hα hβ, h, map_one]
    rfl
  · intro h
    apply (P).injective
    apply Multiplicative.toAdd.injective
    funext i
    apply Subtype.ext
    rw [identityBodyCoefficientHom_offset_val, map_one]
    exact h i

variable {Z σ : Type*} [CommRing Z] [Algebra ℝ Z] [Finite σ]
variable (γ : Z →ₐ[ℝ] ℝ) (θ : V →ₐ[ℝ] Z) (hθ : γ.comp θ = β)
variable (basis'' : Module.Basis σ ℝ (RingHom.ker γ.toRingHom))
variable (hγ : RingHom.ker γ.toRingHom ^ (1 + 1) = ⊥)

local notation "R" => identityBodyAutOffsetEquiv (d := d) γ (augmentationUnitBasis γ basis'') hγ

/-- Composition of coefficient homomorphisms is composition of the induced homomorphisms
on the native identity-body subgroups. -/
theorem identityBodyCoefficientHom_comp :
    (identityBodyCoefficientHom (d := d) β γ θ hθ basis' basis'' hβ hγ).comp
        (identityBodyCoefficientHom α β η hη basis basis' hα hβ) =
      identityBodyCoefficientHom α γ (θ.comp η) (by rw [← AlgHom.comp_assoc, hθ, hη])
        basis basis'' hα hγ := by
  apply MonoidHom.ext
  intro u
  apply (R).injective
  apply Multiplicative.toAdd.injective
  funext i
  apply Subtype.ext
  simp only [MonoidHom.comp_apply, identityBodyCoefficientHom_offset_val,
    Algebra.TensorProduct.map_id_comp, AlgHom.comp_apply]

end SyntheticDifferentialGeometry.Cahiers
