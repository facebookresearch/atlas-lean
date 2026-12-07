/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.Geometry.SyntheticDifferentialGeometry.Cahiers.CartesianIdentityBodyCoefficientHom
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic

/-!
# Injectivity and surjectivity of Cartesian identity-body coefficient transport

For square-zero augmentations, injectivity and surjectivity on the actual augmentation ideals
imply the corresponding properties on the Cartesian identity-body groups. Tensoring over the
real field preserves an injection and a surjection. In positive Cartesian dimension, constant
native offsets and point evaluation detect both converse implications.
-/

public section

noncomputable section

open scoped TensorProduct
open ContDiffTaylor

namespace SyntheticDifferentialGeometry.Cahiers

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "S(" d ")" => smoothFunctions E(d)
local notation "F(" d ", " W ")" => S(d) ⊗[ℝ] W

variable {W V ι κ : Type*} [CommRing W] [Algebra ℝ W] [CommRing V] [Algebra ℝ V]
  [Finite ι] [Finite κ] {d : ℕ}
variable (α : W →ₐ[ℝ] ℝ) (β : V →ₐ[ℝ] ℝ) (η : W →ₐ[ℝ] V) (hη : β.comp η = α)
variable (basis : Module.Basis ι ℝ (RingHom.ker α.toRingHom))
variable (basis' : Module.Basis κ ℝ (RingHom.ker β.toRingHom))
variable (hα : RingHom.ker α.toRingHom ^ (1 + 1) = ⊥)
variable (hβ : RingHom.ker β.toRingHom ^ (1 + 1) = ⊥)

local notation "I" => RingHom.ker (AlgHom.toRingHom α)
local notation "J" => RingHom.ker (AlgHom.toRingHom β)
local notation "K" => RingHom.ker (AlgHom.toRingHom (familyAugmentation α d))
local notation "O" => identityBodyAutOffsetEquiv (d := d) α (augmentationUnitBasis α basis) hα
local notation "P" => identityBodyAutOffsetEquiv (d := d) β (augmentationUnitBasis β basis') hβ
local notation "L" => augmentationIdealCoefficientMap α β η hη
local notation "M" => Algebra.TensorProduct.map (AlgHom.id ℝ S(d)) η
local notation "H" => identityBodyCoefficientHom (d := d) α β η hη basis basis' hα hβ

private local instance (A : Type*) [CommRing A] [Algebra ℝ A] (n : ℕ) :
    CommRing F(n, A) := Algebra.TensorProduct.instCommRing (R := ℝ) (A := ↥S(n)) (B := A)

private theorem coefficient_injective (h : Function.Injective L) : Function.Injective η := by
  intro a b hab
  have hbody : α a = α b := by
    rw [← AlgHom.congr_fun hη a, ← AlgHom.congr_fun hη b]
    exact congrArg β hab
  let t : I := ⟨a - b, by
    change α (a - b) = 0
    rw [map_sub, hbody, sub_self]⟩
  have ht : L t = L 0 := by
    apply Subtype.ext
    rw [augmentationIdealCoefficientMap_val, map_zero]
    change η (a - b) = 0
    rw [map_sub, hab, sub_self]
  exact sub_eq_zero.mp (congrArg Subtype.val (h ht))

private theorem coefficient_surjective (h : Function.Surjective L) : Function.Surjective η := by
  intro y
  let z : J := ⟨y - algebraMap ℝ V (β y), by
    change β (y - algebraMap ℝ V (β y)) = 0
    rw [map_sub, β.commutes, Algebra.algebraMap_self_apply, sub_self]⟩
  obtain ⟨x, hx⟩ := h z
  have hx' : η x.val = y - algebraMap ℝ V (β y) := congrArg Subtype.val hx
  refine ⟨x.val + algebraMap ℝ W (β y), ?_⟩
  rw [map_add, hx', η.commutes, sub_add_cancel]

private theorem aut_ext_offsets {u v : identityBodyAut α d}
    (h : ∀ i : Fin d, ((O u).toAdd i).val = ((O v).toAdd i).val) : u = v := by
  apply (O).injective
  apply Multiplicative.toAdd.injective
  funext i
  exact Subtype.ext (h i)

private theorem eval_coefficient (z : F(d, W)) (x : E(d)) :
    S(d).tensorEval V x (M z) = η (S(d).tensorEval W x z) :=
  AlgHom.congr_fun (S(d).tensorEval_comp_map_coeff η x) z

/-- Injectivity on the augmentation ideal implies injectivity of the native identity-body
coefficient homomorphism in every Cartesian dimension. -/
theorem identityBodyCoefficientHom_injective (h : Function.Injective L) : Function.Injective H := by
  have hη' := coefficient_injective α β η hη h
  let _ : Module.Free ℝ S(d) := Module.Free.of_divisionRing ℝ S(d)
  have hM : Function.Injective M :=
    Module.Flat.lTensor_preserves_injective_linearMap η.toLinearMap hη'
  intro u v e
  apply aut_ext_offsets α basis hα
  intro i
  apply hM
  rw [← identityBodyCoefficientHom_offset_val α β η hη basis basis' hα hβ,
    ← identityBodyCoefficientHom_offset_val α β η hη basis basis' hα hβ, e]

/-- Surjectivity on the augmentation ideal implies surjectivity of the native identity-body
coefficient homomorphism in every Cartesian dimension. -/
theorem identityBodyCoefficientHom_surjective (h : Function.Surjective L) :
    Function.Surjective H := by
  classical
  have hη' := coefficient_surjective α β η hη h
  have hM : Function.Surjective M :=
    LinearMap.lTensor_surjective S(d) (g := η.toLinearMap) hη'
  intro v
  let t' := (P v).toAdd
  choose t ht using fun i : Fin d ↦ hM (t' i).val
  let s : Fin d → K := fun i ↦ ⟨t i, by
    change familyAugmentation α d (t i) = 0
    apply Subtype.ext
    funext x
    rw [familyAugmentation_apply]
    have hh : β (η (S(d).tensorEval W x (t i))) = α (S(d).tensorEval W x (t i)) :=
      AlgHom.congr_fun hη _
    rw [← hh, ← eval_coefficient η, ht]
    exact tensorAugmentationIdeal_eval_mem β (t' i) x⟩
  let u := (O).symm (Multiplicative.ofAdd s)
  refine ⟨u, aut_ext_offsets β basis' hβ fun i ↦ ?_⟩
  rw [identityBodyCoefficientHom_offset_val, show O u = Multiplicative.ofAdd s from
    (O).apply_symm_apply _]
  exact ht i

private def constantOffset (w : I) : K := ⟨(1 : S(d)) ⊗ₜ[ℝ] w.val, by
  change familyAugmentation α d _ = 0
  apply Subtype.ext
  funext x
  rw [familyAugmentation_apply, Subalgebra.tensorEval_tmul]
  change α ((1 : ℝ) • w.val) = 0
  rw [one_smul]
  exact w.property⟩

private def constantShift (w : I) : identityBodyAut α d :=
  (O).symm (Multiplicative.ofAdd fun _ ↦ constantOffset α w)

private theorem constantShift_offset (w : I) (i : Fin d) :
    ((O (constantShift α basis hα w)).toAdd i).val = (1 : S(d)) ⊗ₜ[ℝ] w.val := by
  rw [constantShift, MulEquiv.apply_symm_apply]
  rfl

/-- In positive Cartesian dimension, injectivity of the native identity-body coefficient
homomorphism is equivalent to injectivity on the actual augmentation ideal. -/
theorem identityBodyCoefficientHom_injective_iff (i : Fin d) :
    Function.Injective H ↔ Function.Injective L := by
  refine ⟨?_, identityBodyCoefficientHom_injective α β η hη basis basis' hα hβ⟩
  intro h a b hab
  let u := constantShift (d := d) α basis hα a
  let v := constantShift (d := d) α basis hα b
  have he : H u = H v := by
    apply aut_ext_offsets β basis' hβ
    intro j
    rw [identityBodyCoefficientHom_offset_val, identityBodyCoefficientHom_offset_val]
    change M ((O (constantShift α basis hα a)).toAdd j).val =
      M ((O (constantShift α basis hα b)).toAdd j).val
    rw [constantShift_offset, constantShift_offset, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul]
    have hval : η a.val = η b.val := congrArg Subtype.val hab
    rw [hval]
  have hs := congrArg (fun z : identityBodyAut α d ↦ ((O z).toAdd i).val) (h he)
  change ((O (constantShift α basis hα a)).toAdd i).val =
    ((O (constantShift α basis hα b)).toAdd i).val at hs
  rw [constantShift_offset, constantShift_offset] at hs
  apply Subtype.ext
  simpa only [Subalgebra.tensorEval_tmul, Subalgebra.coe_one, Pi.one_apply, one_smul] using
    congrArg (S(d).tensorEval W (0 : E(d))) hs

/-- In positive Cartesian dimension, surjectivity of the native identity-body coefficient
homomorphism is equivalent to surjectivity on the actual augmentation ideal. -/
theorem identityBodyCoefficientHom_surjective_iff (i : Fin d) :
    Function.Surjective H ↔ Function.Surjective L := by
  refine ⟨?_, identityBodyCoefficientHom_surjective α β η hη basis basis' hα hβ⟩
  intro h w
  obtain ⟨u, hu⟩ := h (constantShift β basis' hβ w)
  let t := (O u).toAdd i
  let z : I := ⟨S(d).tensorEval W (0 : E(d)) t.val, tensorAugmentationIdeal_eval_mem α t 0⟩
  refine ⟨z, Subtype.ext ?_⟩
  have he := identityBodyCoefficientHom_offset_val α β η hη basis basis' hα hβ u i
  rw [hu, constantShift_offset] at he
  change η z.val = w.val
  have hv := congrArg (S(d).tensorEval V (0 : E(d))) he.symm
  simpa only [eval_coefficient η, Subalgebra.tensorEval_tmul, Subalgebra.coe_one,
    Pi.one_apply, one_smul] using hv

end SyntheticDifferentialGeometry.Cahiers
