/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.ComonObjKunneth
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Functoriality of coalgebras received by Künneth comparisons

The image counit and coproduct constructed from the local comparisons
are natural under source comonoid morphisms. The source comonoids for
which the square and triple comparisons are invertible form a full
subcategory. Their images give a functor into the native category of
comonoids. A monoidal natural comparison respects these constructed
structures; the output structures are never supplied as hypotheses.
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal

universe uC vC uD vD

namespace CategoryTheory.ComonObj.LaxImage

variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C]
  {D : Type uD} [Category.{vD} D] [MonoidalCategory D]
  (F : C ⥤ D) [F.LaxMonoidal] [IsIso (ε F)]

/-- A comonoid morphism preserves the constructed image counits. -/
theorem map_counit {X Y : C} [ComonObj X] [ComonObj Y]
    (f : X ⟶ Y) [IsComonHom f] : F.map f ≫ counit F Y = counit F X := by
  simp only [counit, ← F.map_comp_assoc, IsComonHom.hom_counit]

/-- Tensor naturality identifies the inverse tensor comparison on an actual source map. -/
theorem inverse_tensor_natural {X Y : C} [IsIso (μ F X X)] [IsIso (μ F Y Y)]
    (f : X ⟶ Y) :
    F.map (f ⊗ₘ f) ≫ inv (μ F Y Y) =
      inv (μ F X X) ≫ (F.map f ⊗ₘ F.map f) := by
  apply (cancel_epi (μ F X X)).mp
  simp only [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
  rw [← μ_natural]
  simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- A source comonoid morphism preserves the constructed image coproducts. -/
theorem map_comul {X Y : C} [ComonObj X] [ComonObj Y]
    [IsIso (μ F X X)] [IsIso (μ F Y Y)] (f : X ⟶ Y) [IsComonHom f] :
    F.map f ≫ comul F Y = comul F X ≫ (F.map f ⊗ₘ F.map f) := by
  rw [comul, ← F.map_comp_assoc, IsComonHom.hom_comul, F.map_comp]
  rw [Category.assoc, inverse_tensor_natural]
  simp only [comul, Category.assoc]

/-- The exact square and triple comparison hypotheses needed for an image comonoid. -/
def Supports (X : Comon C) : Prop :=
  IsIso (μ F X.X X.X) ∧ IsIso (μ F X.X (X.X ⊗ X.X))

/-- The native full subcategory of comonoids with invertible local Künneth comparisons. -/
abbrev Supported := ObjectProperty.FullSubcategory (Supports F)

instance square_isIso (X : Supported F) : IsIso (μ F X.obj.X X.obj.X) := X.property.1
instance triple_isIso (X : Supported F) : IsIso (μ F X.obj.X (X.obj.X ⊗ X.obj.X)) := X.property.2

/-- The actual image comonoid morphism induced by a supported source comonoid map. -/
def coalgebraMap {X Y : Supported F} (f : X ⟶ Y) :
    coalgebra F X.obj.X ⟶ coalgebra F Y.obj.X :=
  Comon.Hom.mk' (F.map f.hom.hom) (map_counit F f.hom.hom) (map_comul F f.hom.hom)

/-- The image comonoid map retains the actual functor image of the source map. -/
@[simp] theorem coalgebraMap_hom {X Y : Supported F} (f : X ⟶ Y) :
    (coalgebraMap F f).hom = F.map f.hom.hom := rfl

/-- The local image-coalgebra construction is functorial on supported source coalgebras. -/
def coalgebraFunctor : Supported F ⥤ Comon D where
  obj X := coalgebra F X.obj.X
  map f := coalgebraMap F f
  map_id X := by
    apply Comon.ext
    exact F.map_id X.obj.X
  map_comp f g := by
    apply Comon.ext
    exact F.map_comp f.hom.hom g.hom.hom

/-- Forgetting the constructed image coalgebra recovers the original functor object. -/
@[simp] theorem coalgebraFunctor_obj_X (X : Supported F) :
    ((coalgebraFunctor F).obj X).X = F.obj X.obj.X := rfl

/-- Forgetting the image map recovers the original functor morphism. -/
@[simp] theorem coalgebraFunctor_map_hom {X Y : Supported F} (f : X ⟶ Y) :
    ((coalgebraFunctor F).map f).hom = F.map f.hom.hom := rfl

section NaturalComparison

variable {F G : C ⥤ D} [F.LaxMonoidal] [G.LaxMonoidal]
  [IsIso (ε F)] [IsIso (ε G)] (e : F ≅ G) [NatTrans.IsMonoidal e.hom]

/-- A monoidal natural comparison respects the inverses of the unit comparisons. -/
theorem comparison_inverse_unit :
    e.hom.app (𝟙_ C) ≫ inv (ε G) = inv (ε F) := by
  apply (cancel_epi (ε F)).mp
  rw [← Category.assoc, NatTrans.IsMonoidal.unit]
  simp only [IsIso.hom_inv_id]

/-- A monoidal natural comparison respects the inverse tensor comparisons. -/
theorem comparison_inverse_tensor (X : C) [IsIso (μ F X X)] [IsIso (μ G X X)] :
    e.hom.app (X ⊗ X) ≫ inv (μ G X X) =
      inv (μ F X X) ≫ (e.hom.app X ⊗ₘ e.hom.app X) := by
  apply (cancel_epi (μ F X X)).mp
  rw [← Category.assoc, NatTrans.IsMonoidal.tensor]
  simp only [Category.assoc, IsIso.hom_inv_id, IsIso.hom_inv_id_assoc,
    Category.comp_id, Category.id_comp]

/-- The actual image counits commute with the natural comparison component. -/
theorem comparison_counit (X : C) [ComonObj X] :
    e.hom.app X ≫ counit G X = counit F X := by
  rw [counit, ← Category.assoc, ← e.hom.naturality,
    Category.assoc, comparison_inverse_unit]
  rfl

/-- The actual constructed image coproducts commute with the natural component comparison. -/
theorem comparison_comul (X : C) [ComonObj X]
    [IsIso (μ F X X)] [IsIso (μ G X X)] :
    e.hom.app X ≫ comul G X =
      comul F X ≫ (e.hom.app X ⊗ₘ e.hom.app X) := by
  rw [comul, ← Category.assoc, ← e.hom.naturality,
    Category.assoc, comparison_inverse_tensor]
  simp only [comul, Category.assoc]

/-- The natural component iso gives an iso of the locally constructed image coalgebras. -/
def coalgebraComparison (X : C) [ComonObj X]
    [IsIso (μ F X X)] [IsIso (μ F X (X ⊗ X))]
    [IsIso (μ G X X)] [IsIso (μ G X (X ⊗ X))] :
    coalgebra F X ≅ coalgebra G X :=
  Comon.mkIso (e.app X) (comparison_counit e X) (comparison_comul e X)

/-- The coalgebra comparison retains the original natural component map. -/
@[simp] theorem coalgebraComparison_hom (X : C) [ComonObj X]
    [IsIso (μ F X X)] [IsIso (μ F X (X ⊗ X))]
    [IsIso (μ G X X)] [IsIso (μ G X (X ⊗ X))] :
    (coalgebraComparison e X).hom.hom = e.hom.app X := rfl

end NaturalComparison

end CategoryTheory.ComonObj.LaxImage
