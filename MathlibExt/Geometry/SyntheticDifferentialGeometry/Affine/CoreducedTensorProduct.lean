/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.CommAlgCat.Monoidal
public import MathlibExt.Geometry.SyntheticDifferentialGeometry.Affine.ReductionPresheaf

import Mathlib.CategoryTheory.Limits.Yoneda
import Mathlib.CategoryTheory.MorphismProperty.Retract

/-!
# Tensor products of coreduced affine representables

The affine locus of the tensor product is the product of the affine loci. Since Yoneda and
infinitesimal shape preserve products, invertibility of the two shape units gives invertibility
for the tensor product representable. An augmentation of either algebra splits the inclusion
of the other algebra into the tensor product, giving a converse for that factor.
-/

noncomputable section

open CategoryTheory Limits Opposite CommAlgCat
open scoped TensorProduct

namespace SyntheticDifferentialGeometry.Affine

universe w

private abbrev Y (A : CommAlgCat.{0} ℝ) : Presheaf.{w} := uliftYoneda.{w}.obj (op A)
private abbrev tensor (A B : CommAlgCat.{0} ℝ) := CommAlgCat.of ℝ (A ⊗[ℝ] B)
private abbrev first (A B : CommAlgCat.{0} ℝ) : Y.{w} (tensor A B) ⟶ Y.{w} A :=
  uliftYoneda.{w}.map (binaryCofan A B).inl.op
private abbrev second (A B : CommAlgCat.{0} ℝ) : Y.{w} (tensor A B) ⟶ Y.{w} B :=
  uliftYoneda.{w}.map (binaryCofan A B).inr.op

public section

/-- The native Yoneda maps of the two opposite tensor inclusions exhibit the tensor
representable as a product of the two factor representables. -/
def tensorYonedaIsLimit (A B : CommAlgCat.{0} ℝ) :
    IsLimit (BinaryFan.mk (uliftYoneda.{w}.map (binaryCofan A B).inl.op)
      (uliftYoneda.{w}.map (binaryCofan A B).inr.op)) :=
  mapIsLimitOfPreservesOfIsLimit uliftYoneda.{w} _ _
    (BinaryCofan.IsColimit.op (binaryCofanIsColimit A B))

/-- The actual shape unit of the tensor product representable is invertible when those of
its two factor representables are invertible. -/
theorem isIso_shapeUnit_yoneda_tensor (A B : CommAlgCat.{0} ℝ)
    (hA : IsIso (shapeUnit.app (uliftYoneda.{w}.obj (op A))))
    (hB : IsIso (shapeUnit.app (uliftYoneda.{w}.obj (op B)))) :
    IsIso (shapeUnit.app (uliftYoneda.{w}.obj (op (CommAlgCat.of ℝ (A ⊗[ℝ] B))))) := by
  let S := infinitesimalShape.{w}
  let p := first.{w} A B
  let q := second.{w} A B
  let η := shapeUnit.app (Y.{w} (tensor A B))
  let ηA := shapeUnit.app (Y.{w} A)
  let ηB := shapeUnit.app (Y.{w} B)
  let P := tensorYonedaIsLimit.{w} A B
  let Q := mapIsLimitOfPreservesOfIsLimit S p q P
  let back : S.obj (Y.{w} (tensor A B)) ⟶ Y.{w} (tensor A B) :=
    BinaryFan.IsLimit.lift P (S.map p ≫ inv ηA) (S.map q ≫ inv ηB)
  have hp : back ≫ p = S.map p ≫ inv ηA := BinaryFan.IsLimit.lift_fst P _ _
  have hq : back ≫ q = S.map q ≫ inv ηB := BinaryFan.IsLimit.lift_snd P _ _
  have ep : p ≫ ηA = η ≫ S.map p := shapeUnit.naturality p
  have eq : q ≫ ηB = η ≫ S.map q := shapeUnit.naturality q
  refine ⟨⟨back, ?_, ?_⟩⟩
  · apply BinaryFan.IsLimit.hom_ext P
    · change (η ≫ back) ≫ p = 𝟙 _ ≫ p
      rw [Category.assoc, hp, ← Category.assoc, ← ep, Category.assoc, IsIso.hom_inv_id,
        Category.comp_id, Category.id_comp]
    · change (η ≫ back) ≫ q = 𝟙 _ ≫ q
      rw [Category.assoc, hq, ← Category.assoc, ← eq, Category.assoc, IsIso.hom_inv_id,
        Category.comp_id, Category.id_comp]
  · apply BinaryFan.IsLimit.hom_ext Q
    · change (back ≫ η) ≫ S.map p = 𝟙 _ ≫ S.map p
      rw [Category.assoc, ← ep, ← Category.assoc, hp, Category.assoc, IsIso.inv_hom_id,
        Category.comp_id, Category.id_comp]
    · change (back ≫ η) ≫ S.map q = 𝟙 _ ≫ S.map q
      rw [Category.assoc, ← eq, ← Category.assoc, hq, Category.assoc, IsIso.inv_hom_id,
        Category.comp_id, Category.id_comp]

/-- At an actual affine test stage, the shape unit on a tensor point built from two algebra
maps sends a pure tensor to the product of the two reduced coefficient images. -/
theorem shapeUnit_yoneda_tensor_lift_tmul (A B T : CommAlgCat.{0} ℝ)
    (f : A ⟶ T) (g : B ⟶ T) (a : A) (b : B) :
    ((shapeUnit.app (uliftYoneda.{w}.obj (op (CommAlgCat.of ℝ (A ⊗[ℝ] B))))).app
      (op (op T)) (ULift.up (ofHom (Algebra.TensorProduct.lift f.hom g.hom
        (fun _ _ ↦ Commute.all _ _))).op)).down.unop (a ⊗ₜ[ℝ] b) =
      (reductionUnit ℝ).app T (f a) * (reductionUnit ℝ).app T (g b) := by
  change (reductionUnit ℝ).app T
    (Algebra.TensorProduct.lift f.hom g.hom (fun _ _ ↦ Commute.all _ _) (a ⊗ₜ[ℝ] b)) = _
  rw [Algebra.TensorProduct.lift_tmul]
  exact map_mul ((reductionUnit ℝ).app T).hom _ _

end

private def leftRetract (A B : CommAlgCat.{0} ℝ) (ε : B ⟶ CommAlgCat.of ℝ ℝ) :
    Retract A (tensor A B) where
  i := (binaryCofan A B).inl
  r := BinaryCofan.IsColimit.desc (binaryCofanIsColimit A B) (𝟙 A)
    (ε ≫ ofHom (Algebra.ofId ℝ A))
  retract := BinaryCofan.IsColimit.inl_desc (binaryCofanIsColimit A B) _ _

private def rightRetract (A B : CommAlgCat.{0} ℝ) (ε : A ⟶ CommAlgCat.of ℝ ℝ) :
    Retract B (tensor A B) where
  i := (binaryCofan A B).inr
  r := BinaryCofan.IsColimit.desc (binaryCofanIsColimit A B)
    (ε ≫ ofHom (Algebra.ofId ℝ B)) (𝟙 B)
  retract := BinaryCofan.IsColimit.inr_desc (binaryCofanIsColimit A B) _ _

private theorem isIso_shapeUnit_of_retract {P Q : Presheaf.{w}} (s : Retract P Q)
    (h : IsIso (shapeUnit.app Q)) : IsIso (shapeUnit.app P) :=
  MorphismProperty.of_retract (P := MorphismProperty.isomorphisms _)
    (shapeUnit.retractArrowApp s) h

public section

/-- For two augmented real algebras, the tensor product representable is coreduced exactly
when both factor representables are coreduced. An augmentation of one factor is used only
to retract onto the other factor. -/
theorem isIso_shapeUnit_yoneda_tensor_iff (A B : CommAlgCat.{0} ℝ)
    (εA : A ⟶ CommAlgCat.of ℝ ℝ) (εB : B ⟶ CommAlgCat.of ℝ ℝ) :
    IsIso (shapeUnit.app (uliftYoneda.{w}.obj (op (CommAlgCat.of ℝ (A ⊗[ℝ] B))))) ↔
      IsIso (shapeUnit.app (uliftYoneda.{w}.obj (op A))) ∧
        IsIso (shapeUnit.app (uliftYoneda.{w}.obj (op B))) :=
  ⟨fun h ↦ ⟨isIso_shapeUnit_of_retract ((leftRetract A B εB).op.map uliftYoneda.{w}) h,
    isIso_shapeUnit_of_retract ((rightRetract A B εA).op.map uliftYoneda.{w}) h⟩,
    fun h ↦ isIso_shapeUnit_yoneda_tensor A B h.1 h.2⟩

end

end SyntheticDifferentialGeometry.Affine
