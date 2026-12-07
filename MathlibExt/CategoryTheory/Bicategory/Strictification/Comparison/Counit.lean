/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Bicategory.Strictification.Comparison.Basic

import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The counit adjoint equivalence for bicategory strictification

Singleton followed by evaluation is adjoint equivalent to the identity on
the original bicategory. The forward and reverse strong transformations use
the original hom-category counit and its inverse, framed by actual unitors.
The modification isomorphisms retain the original right unitor and its
inverse, and both internal triangles hold for these chosen values.

This is the counit-side comparison data used in Gurski, Proposition 6.1.7.
The full biadjoint biequivalence and its global triangle modifications are
separate constructions.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.StrictificationHom

open Quiver Pseudofunctor

universe w v u

variable {B : Type u} [instB : Bicategory.{w, v} B]

/-- The complete identity cap of singleton followed by evaluation is the
original left unitor at the identity. -/
theorem singletonEvaluation_mapId (a : B) :
    @Pseudofunctor.mapId B instB B instB
        (@Pseudofunctor.comp B instB (Paths B)
          (@stringBicategory B instB) B instB
          (@singletonPseudofunctor B instB)
          (@evaluationPseudofunctor B instB)) a =
      λ_ (𝟙 a) := by
  apply Iso.ext
  change
    (@evaluationFunctor B instB a a).map
          (@emptyIdentityIso B instB a).inv ≫
        (@structuralPathMapId B instB a).hom =
      (λ_ (𝟙 a)).hom
  exact (@comparison_counit_identity B instB a).symm

/-- The complete compositor of singleton followed by evaluation is the
inverse associator followed by the inverse left unitor in the second factor. -/
theorem singletonEvaluation_mapComp {a b c : B}
    (f : a ⟶ b) (g : b ⟶ c) :
    @Pseudofunctor.mapComp B instB B instB
        (@Pseudofunctor.comp B instB (Paths B)
          (@stringBicategory B instB) B instB
          (@singletonPseudofunctor B instB)
          (@evaluationPseudofunctor B instB)) a b c f g =
      (α_ (𝟙 a) f g).symm ≪≫
        Bicategory.whiskerLeftIso (𝟙 a ≫ f) (λ_ g).symm := by
  apply Iso.ext
  have hCap := congrArg Iso.hom
    (@pathEvalConcatIso_singleton B instB a b c f.toPath g)
  change
    (@pathEvalConcatIso B instB a b c f.toPath g.toPath).hom =
      (𝟙 a ≫ f) ◁ (λ_ g).inv at hCap
  change
    (α_ (𝟙 a) f g).inv ≫
        (@pathEvalConcatIso B instB a b c f.toPath g.toPath).hom =
      (α_ (𝟙 a) f g).inv ≫ (𝟙 a ≫ f) ◁ (λ_ g).inv
  exact congrArg
    (fun z : (𝟙 a ≫ f) ≫ g ⟶ (𝟙 a ≫ f) ≫ (𝟙 b ≫ g) =>
      (α_ (𝟙 a) f g).inv ≫ z) hCap

/-- The literal one-cell action of singleton followed by evaluation retains
the initial identity. -/
@[simp]
theorem singletonEvaluation_map {a b : B} (f : a ⟶ b) :
    (@Pseudofunctor.comp B instB (Paths B)
      (@stringBicategory B instB) B instB
      (@singletonPseudofunctor B instB)
      (@evaluationPseudofunctor B instB)).map f = 𝟙 a ≫ f :=
  rfl

/-- The literal two-cell action is left whiskering by the initial identity. -/
theorem singletonEvaluation_map₂ {a b : B}
    {f g : a ⟶ b} (η : f ⟶ g) :
    (@Pseudofunctor.comp B instB (Paths B)
      (@stringBicategory B instB) B instB
      (@singletonPseudofunctor B instB)
      (@evaluationPseudofunctor B instB)).map₂ η = 𝟙 a ◁ η :=
  rfl

/-- The actual counit naturality isomorphism. Its middle factor is the chosen
hom-category counit; the last factor returns to the initial-identity
presentation used by the identity pseudofunctor component. -/
def counitNaturality {a b : B} (f : a ⟶ b) :
    (𝟙 a ≫ f) ≫ 𝟙 b ≅ 𝟙 a ≫ f :=
  ρ_ (𝟙 a ≫ f) ≪≫ (@counitIso B instB a b).app f ≪≫ (λ_ f).symm

/-- The three-factor counit naturality hom reduces to the genuine right
unitor only after cancelling the actual chosen hom counit against the final
inverse left unitor. -/
private theorem counitNaturality_hom_eq_rightUnitor {a b : B} (f : a ⟶ b) :
    (@counitNaturality B instB a b f).hom =
      (ρ_ (𝟙 a ≫ f)).hom := by
  let H : Category.{w} (@Quiver.Hom B instB.toCategoryStruct.toQuiver a b) :=
    instB.homCategory a b
  let r : ((𝟙 a ≫ f) ≫ 𝟙 b) ⟶ (𝟙 a ≫ f) :=
    (ρ_ (𝟙 a ≫ f)).hom
  let l : (𝟙 a ≫ f) ⟶ f := (λ_ f).hom
  let li : f ⟶ (𝟙 a ≫ f) := (λ_ f).inv
  change r ≫ l ≫ li = r
  exact (congrArg (fun z : (𝟙 a ≫ f) ⟶ (𝟙 a ≫ f) => r ≫ z)
    (λ_ f).hom_inv_id).trans (H.comp_id r)

/-- Two-cell naturality of the actual framed counit. -/
private theorem counitNaturality_naturality {a b : B}
    {f g : a ⟶ b} (η : f ⟶ g) :
    (𝟙 a ◁ η) ▷ 𝟙 b ≫ (@counitNaturality B instB a b g).hom =
      (@counitNaturality B instB a b f).hom ≫ 𝟙 a ◁ η := by
  rw [counitNaturality_hom_eq_rightUnitor,
    counitNaturality_hom_eq_rightUnitor]
  exact Bicategory.rightUnitor_naturality (𝟙 a ◁ η)

/-- The native identity pseudofunctor keeps the original object literally. -/
private theorem identityPseudofunctor_obj (a : B) :
    (@Pseudofunctor.id B instB).obj a = a :=
  rfl

/-- The native identity pseudofunctor keeps the original one-cell literally. -/
private theorem identityPseudofunctor_map {a b : B} (f : a ⟶ b) :
    (@Pseudofunctor.id B instB).map f = f :=
  rfl

/-- The hom of the native identity pseudofunctor's identity cap is the
original identity two-cell. -/
private theorem identityPseudofunctor_mapId_hom (a : B) :
    ((@Pseudofunctor.id B instB).mapId a).hom =
      @CategoryStruct.id
        (@Quiver.Hom B instB.toCategoryStruct.toQuiver a a)
        (instB.homCategory a a).toCategoryStruct (𝟙 a) :=
  rfl

/-- The hom of the native identity pseudofunctor's compositor is the original
identity two-cell. -/
private theorem identityPseudofunctor_mapComp_hom
    {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    ((@Pseudofunctor.id B instB).mapComp f g).hom =
      @CategoryStruct.id
        (@Quiver.Hom B instB.toCategoryStruct.toQuiver a c)
        (instB.homCategory a c).toCategoryStruct (f ≫ g) :=
  rfl

/-- Identity compatibility of the actual counit, retaining the composite
identity cap rather than replacing the composite pseudofunctor by identity. -/
private theorem counitNaturality_id (a : B) :
    (@counitNaturality B instB a a (𝟙 a)).hom ≫
        𝟙 a ◁
          (@Pseudofunctor.mapId B instB B instB
            (@Pseudofunctor.id B instB) a).hom =
      (@Pseudofunctor.mapId B instB B instB
          (@Pseudofunctor.comp B instB (Paths B)
            (@stringBicategory B instB) B instB
            (@singletonPseudofunctor B instB)
            (@evaluationPseudofunctor B instB)) a).hom ▷ 𝟙 a ≫
        (λ_ (𝟙 a)).hom ≫ (ρ_ (𝟙 a)).inv := by
  rw [counitNaturality_hom_eq_rightUnitor,
    singletonEvaluation_mapId]
  simp only [identityPseudofunctor_obj, identityPseudofunctor_map,
    identityPseudofunctor_mapId_hom]
  bicategory

/-- Composition compatibility of the actual counit, retaining the explicit
composite pseudofunctor compositor. -/
private theorem counitNaturality_comp {a b c : B}
    (f : a ⟶ b) (g : b ⟶ c) :
    (@counitNaturality B instB a c (f ≫ g)).hom ≫
        𝟙 a ◁
          (@Pseudofunctor.mapComp B instB B instB
            (@Pseudofunctor.id B instB) a b c f g).hom =
      (@Pseudofunctor.mapComp B instB B instB
          (@Pseudofunctor.comp B instB (Paths B)
            (@stringBicategory B instB) B instB
            (@singletonPseudofunctor B instB)
            (@evaluationPseudofunctor B instB)) a b c f g).hom ▷ 𝟙 c ≫
        (α_ (𝟙 a ≫ f) (𝟙 b ≫ g) (𝟙 c)).hom ≫
        (𝟙 a ≫ f) ◁ (@counitNaturality B instB b c g).hom ≫
        (α_ (𝟙 a ≫ f) (𝟙 b) g).inv ≫
        (@counitNaturality B instB a b f).hom ▷ g ≫
        (α_ (𝟙 a) f g).hom := by
  rw [counitNaturality_hom_eq_rightUnitor,
    counitNaturality_hom_eq_rightUnitor,
    counitNaturality_hom_eq_rightUnitor,
    singletonEvaluation_mapComp]
  simp only [identityPseudofunctor_obj, identityPseudofunctor_map,
    identityPseudofunctor_mapComp_hom]
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom]
  bicategory

/-- The adjunction-direction counit from singleton followed by evaluation to
the identity on the original bicategory. -/
def counitStrongTrans :
    @Pseudofunctor.StrongTrans B instB B instB
      (@Pseudofunctor.comp B instB (Paths B)
        (@stringBicategory B instB) B instB
        (@singletonPseudofunctor B instB)
        (@evaluationPseudofunctor B instB))
      (@Pseudofunctor.id B instB) where
  app a := 𝟙 a
  naturality {a b} f := @counitNaturality B instB a b f
  naturality_naturality {a b} {f g} η := by
    exact @counitNaturality_naturality B instB a b f g η
  naturality_id a := by
    exact @counitNaturality_id B instB a
  naturality_comp {a b c} f g := by
    exact @counitNaturality_comp B instB a b c f g

/-- Every component is the actual identity one-cell. -/
theorem counitStrongTrans_app (a : B) :
    @Pseudofunctor.StrongTrans.app B instB B instB
      (@Pseudofunctor.comp B instB (Paths B)
        (@stringBicategory B instB) B instB
        (@singletonPseudofunctor B instB)
        (@evaluationPseudofunctor B instB))
      (@Pseudofunctor.id B instB) (@counitStrongTrans B instB) a = 𝟙 a :=
  rfl

/-- The full naturality isomorphism retains all three chosen factors. -/
theorem counitStrongTrans_naturality {a b : B} (f : a ⟶ b) :
    @Pseudofunctor.StrongTrans.naturality B instB B instB
        (@Pseudofunctor.comp B instB (Paths B)
          (@stringBicategory B instB) B instB
          (@singletonPseudofunctor B instB)
          (@evaluationPseudofunctor B instB))
        (@Pseudofunctor.id B instB) (@counitStrongTrans B instB) a b f =
      ρ_ (𝟙 a ≫ f) ≪≫ (@counitIso B instB a b).app f ≪≫ (λ_ f).symm :=
  rfl

/-- The three-factor naturality hom, before its internal left-unitor
cancellation is used in the coherence proofs. -/
theorem counitStrongTrans_naturality_hom {a b : B} (f : a ⟶ b) :
    (@Pseudofunctor.StrongTrans.naturality B instB B instB
      (@Pseudofunctor.comp B instB (Paths B)
        (@stringBicategory B instB) B instB
        (@singletonPseudofunctor B instB)
        (@evaluationPseudofunctor B instB))
      (@Pseudofunctor.id B instB)
      (@counitStrongTrans B instB) a b f).hom =
      (ρ_ (𝟙 a ≫ f)).hom ≫
        ((@counitIso B instB a b).app f).hom ≫ (λ_ f).inv :=
  rfl


/-!
## The reverse counit-direction strong transformation
-/

/-- Naturality of the reverse comparison. The three chosen factors retain the
right unitor, inverse hom-counit and the inverse left unitor at the composite
one-cell. -/
def reverseCounitNaturality {a b : B} (f : a ⟶ b) :
    f ≫ 𝟙 b ≅ 𝟙 a ≫ (𝟙 a ≫ f) :=
  ρ_ f ≪≫ ((@counitIso B instB a b).app f).symm ≪≫
    (λ_ (𝟙 a ≫ f)).symm

@[simp]
theorem reverseCounitNaturality_hom {a b : B} (f : a ⟶ b) :
    (@reverseCounitNaturality B instB a b f).hom =
      (ρ_ f).hom ≫ ((@counitIso B instB a b).app f).inv ≫
        (λ_ (𝟙 a ≫ f)).inv :=
  rfl


/-- Native-word characteristic of the complete reverse-counit naturality hom.
The chosen hom-counit is identified with the original left unitor before the
cell is used in a StrongTrans law. -/
private theorem reverseCounitNaturality_hom_eq_native {a b : B} (f : a ⟶ b) :
    (@reverseCounitNaturality B instB a b f).hom =
      (ρ_ f).hom ≫ (λ_ f).inv ≫ (λ_ (𝟙 a ≫ f)).inv := by
  have hC := @counitIso_inv_app B instB a b f
  have hCtx := congrArg
    (fun z : f ⟶ 𝟙 a ≫ f =>
      (ρ_ f).hom ≫ z ≫ (λ_ (𝟙 a ≫ f)).inv) hC
  unfold reverseCounitNaturality
  simp only [Iso.trans_hom]
  exact hCtx

/-- Two-cell naturality of the reverse comparison. -/
private theorem reverseCounitNaturality_naturality {a b : B}
    {f g : a ⟶ b} (η : f ⟶ g) :
    (η ▷ 𝟙 b) ≫ (@reverseCounitNaturality B instB a b g).hom =
      (@reverseCounitNaturality B instB a b f).hom ≫
        𝟙 a ◁ (𝟙 a ◁ η) := by
  rw [reverseCounitNaturality_hom_eq_native,
    reverseCounitNaturality_hom_eq_native]
  bicategory

/-- Identity compatibility for the reverse comparison with the actual composite
identity cap retained. -/
private theorem reverseCounitNaturality_id (a : B) :
    (@reverseCounitNaturality B instB a a (𝟙 a)).hom ≫
        𝟙 a ◁
          (@Pseudofunctor.mapId B instB B instB
            (@Pseudofunctor.comp B instB (Paths B)
              (@stringBicategory B instB) B instB
              (@singletonPseudofunctor B instB)
              (@evaluationPseudofunctor B instB)) a).hom =
      (@Pseudofunctor.mapId B instB B instB
          (@Pseudofunctor.id B instB) a).hom ▷ 𝟙 a ≫
        (λ_ (𝟙 a)).hom ≫ (ρ_ (𝟙 a)).inv := by
  rw [reverseCounitNaturality_hom_eq_native,
    singletonEvaluation_mapId]
  simp only [identityPseudofunctor_mapId_hom]
  bicategory

/-- Composition compatibility for the reverse comparison, retaining the actual
composite compositor and every associator bookend. -/
private theorem reverseCounitNaturality_comp {a b c : B}
    (f : a ⟶ b) (g : b ⟶ c) :
    (@reverseCounitNaturality B instB a c (f ≫ g)).hom ≫
        𝟙 a ◁
          (@Pseudofunctor.mapComp B instB B instB
            (@Pseudofunctor.comp B instB (Paths B)
              (@stringBicategory B instB) B instB
              (@singletonPseudofunctor B instB)
              (@evaluationPseudofunctor B instB)) a b c f g).hom =
      (@Pseudofunctor.mapComp B instB B instB
          (@Pseudofunctor.id B instB) a b c f g).hom ▷ 𝟙 c ≫
        (α_ f g (𝟙 c)).hom ≫
        f ◁ (@reverseCounitNaturality B instB b c g).hom ≫
        (α_ f (𝟙 b) (𝟙 b ≫ g)).inv ≫
        (@reverseCounitNaturality B instB a b f).hom ▷ (𝟙 b ≫ g) ≫
        (α_ (𝟙 a) (𝟙 a ≫ f) (𝟙 b ≫ g)).hom := by
  rw [reverseCounitNaturality_hom_eq_native,
    reverseCounitNaturality_hom_eq_native,
    reverseCounitNaturality_hom_eq_native,
    singletonEvaluation_mapComp]
  simp only [identityPseudofunctor_mapComp_hom,
    Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom]
  bicategory

/-- Reverse of the chosen counit comparison, from the identity pseudofunctor to
singleton followed by evaluation. -/
def reverseCounitStrongTrans :
    @Pseudofunctor.StrongTrans B instB B instB
      (@Pseudofunctor.id B instB)
      (@Pseudofunctor.comp B instB (Paths B)
        (@stringBicategory B instB) B instB
        (@singletonPseudofunctor B instB)
        (@evaluationPseudofunctor B instB)) where
  app a := 𝟙 a
  naturality {a b} f := @reverseCounitNaturality B instB a b f
  naturality_naturality {a b} {f g} η := by
    exact @reverseCounitNaturality_naturality B instB a b f g η
  naturality_id a := by
    exact @reverseCounitNaturality_id B instB a
  naturality_comp {a b c} f g := by
    exact @reverseCounitNaturality_comp B instB a b c f g

/-- Every reverse-counit component is the actual identity one-cell. -/
theorem reverseCounitStrongTrans_app (a : B) :
    @Pseudofunctor.StrongTrans.app B instB B instB
      (@Pseudofunctor.id B instB)
      (@Pseudofunctor.comp B instB (Paths B)
        (@stringBicategory B instB) B instB
        (@singletonPseudofunctor B instB)
        (@evaluationPseudofunctor B instB))
      (@reverseCounitStrongTrans B instB) a = 𝟙 a :=
  rfl

/-- The complete reverse-counit naturality Iso. -/
theorem reverseCounitStrongTrans_naturality {a b : B} (f : a ⟶ b) :
    @Pseudofunctor.StrongTrans.naturality B instB B instB
      (@Pseudofunctor.id B instB)
      (@Pseudofunctor.comp B instB (Paths B)
        (@stringBicategory B instB) B instB
        (@singletonPseudofunctor B instB)
        (@evaluationPseudofunctor B instB))
      (@reverseCounitStrongTrans B instB) a b f =
        ρ_ f ≪≫ ((@counitIso B instB a b).app f).symm ≪≫
          (λ_ (𝟙 a ≫ f)).symm :=
  rfl

/-- The complete three-factor reverse-counit naturality hom. -/
theorem reverseCounitStrongTrans_naturality_hom {a b : B} (f : a ⟶ b) :
    (@Pseudofunctor.StrongTrans.naturality B instB B instB
      (@Pseudofunctor.id B instB)
      (@Pseudofunctor.comp B instB (Paths B)
        (@stringBicategory B instB) B instB
        (@singletonPseudofunctor B instB)
        (@evaluationPseudofunctor B instB))
      (@reverseCounitStrongTrans B instB) a b f).hom =
        (ρ_ f).hom ≫ ((@counitIso B instB a b).app f).inv ≫
          (λ_ (𝟙 a ≫ f)).inv :=
  rfl


/-!
## The counit adjoint equivalence
-/

open scoped Pseudofunctor.StrongTrans

universe w₀ v₀ u₀

/-- Native structural frame for the unit modification, retaining the actual
comparison Iso and cancelling it only at the end. -/
private theorem counitEquivNativeUnitFrame
    {C : Type u₀} [Bicategory.{w₀, v₀} C] {X Y : C}
    (A B' : X ⟶ Y) (phi : A ≅ B') :
    A ◁ (ρ_ (𝟙 Y)).inv ≫ (α_ A (𝟙 Y) (𝟙 Y)).inv ≫
        ((ρ_ A).hom ≫ phi.hom ≫ (λ_ B').inv) ▷ 𝟙 Y ≫
        (α_ (𝟙 X) B' (𝟙 Y)).hom ≫
        𝟙 X ◁ ((ρ_ B').hom ≫ phi.inv ≫ (λ_ A).inv) ≫
        (α_ (𝟙 X) (𝟙 X) A).inv =
      ((ρ_ A).hom ≫ (λ_ A).inv) ≫ (ρ_ (𝟙 X)).inv ▷ A := by
  have hNorm :
      A ◁ (ρ_ (𝟙 Y)).inv ≫ (α_ A (𝟙 Y) (𝟙 Y)).inv ≫
          ((ρ_ A).hom ≫ phi.hom ≫ (λ_ B').inv) ▷ 𝟙 Y ≫
          (α_ (𝟙 X) B' (𝟙 Y)).hom ≫
          𝟙 X ◁ ((ρ_ B').hom ≫ phi.inv ≫ (λ_ A).inv) ≫
          (α_ (𝟙 X) (𝟙 X) A).inv =
        (ρ_ A).hom ≫ phi.hom ≫ phi.inv ≫ (λ_ A).inv ≫
          (ρ_ (𝟙 X)).inv ▷ A := by
    bicategory
  have hCancel :
      (ρ_ A).hom ≫ phi.hom ≫ phi.inv ≫ (λ_ A).inv ≫
          (ρ_ (𝟙 X)).inv ▷ A =
        ((ρ_ A).hom ≫ (λ_ A).inv) ≫ (ρ_ (𝟙 X)).inv ▷ A := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact Eq.trans hNorm hCancel

/-- Native structural frame for the counit modification, preserving the raw
rho component. -/
private theorem counitEquivNativeCounitFrame
    {C : Type u₀} [Bicategory.{w₀, v₀} C] {X Y : C}
    (A B' : X ⟶ Y) (phi : A ≅ B') :
    B' ◁ (ρ_ (𝟙 Y)).hom ≫ ((ρ_ B').hom ≫ (λ_ B').inv) =
      (α_ B' (𝟙 Y) (𝟙 Y)).inv ≫
        ((ρ_ B').hom ≫ phi.inv ≫ (λ_ A).inv) ▷ 𝟙 Y ≫
        (α_ (𝟙 X) A (𝟙 Y)).hom ≫
        𝟙 X ◁ ((ρ_ A).hom ≫ phi.hom ≫ (λ_ B').inv) ≫
        (α_ (𝟙 X) (𝟙 X) B').inv ≫ (ρ_ (𝟙 X)).hom ▷ B' := by
  have hNorm :
      (α_ B' (𝟙 Y) (𝟙 Y)).inv ≫
          ((ρ_ B').hom ≫ phi.inv ≫ (λ_ A).inv) ▷ 𝟙 Y ≫
          (α_ (𝟙 X) A (𝟙 Y)).hom ≫
          𝟙 X ◁ ((ρ_ A).hom ≫ phi.hom ≫ (λ_ B').inv) ≫
          (α_ (𝟙 X) (𝟙 X) B').inv ≫ (ρ_ (𝟙 X)).hom ▷ B' =
        B' ◁ (ρ_ (𝟙 Y)).hom ≫
          (ρ_ B').hom ≫ phi.inv ≫ phi.hom ≫ (λ_ B').inv := by
    bicategory
  have hCancel :
      B' ◁ (ρ_ (𝟙 Y)).hom ≫
          (ρ_ B').hom ≫ phi.inv ≫ phi.hom ≫ (λ_ B').inv =
        B' ◁ (ρ_ (𝟙 Y)).hom ≫
          ((ρ_ B').hom ≫ (λ_ B').inv) := by
    simp only [Iso.inv_hom_id_assoc]
  exact (Eq.trans hNorm hCancel).symm

/-- Naturality hom of epsilon followed by mu, with the chosen C comparison
retained in both directions. -/
private theorem counitReversePairNaturality_hom {a b : B} (f : a ⟶ b) :
    let A :=
      @Pseudofunctor.comp B instB (Paths B) (@stringBicategory B instB)
        B instB (@singletonPseudofunctor B instB)
        (@evaluationPseudofunctor B instB)
    ((show @Pseudofunctor.StrongTrans B instB B instB A A from
      Pseudofunctor.StrongTrans.vcomp
        (@counitStrongTrans B instB)
        (@reverseCounitStrongTrans B instB)).naturality f).hom =
      (α_ (A.map f) (𝟙 b) (𝟙 b)).inv ≫
        ((ρ_ (A.map f)).hom ≫
          ((@counitIso B instB a b).app f).hom ≫ (λ_ f).inv) ▷ 𝟙 b ≫
        (α_ (𝟙 a) f (𝟙 b)).hom ≫
        𝟙 a ◁ ((ρ_ f).hom ≫
          ((@counitIso B instB a b).app f).inv ≫
          (λ_ (A.map f)).inv) ≫
        (α_ (𝟙 a) (𝟙 a) (A.map f)).inv :=
  rfl

/-- Naturality hom of mu followed by epsilon. -/
private theorem reverseCounitPairNaturality_hom {a b : B} (f : a ⟶ b) :
    let A :=
      @Pseudofunctor.comp B instB (Paths B) (@stringBicategory B instB)
        B instB (@singletonPseudofunctor B instB)
        (@evaluationPseudofunctor B instB)
    ((show @Pseudofunctor.StrongTrans B instB B instB
        (@Pseudofunctor.id B instB) (@Pseudofunctor.id B instB) from
      Pseudofunctor.StrongTrans.vcomp
        (@reverseCounitStrongTrans B instB)
        (@counitStrongTrans B instB)).naturality f).hom =
      (α_ f (𝟙 b) (𝟙 b)).inv ≫
        ((ρ_ f).hom ≫ ((@counitIso B instB a b).app f).inv ≫
          (λ_ (A.map f)).inv) ▷ 𝟙 b ≫
        (α_ (𝟙 a) (A.map f) (𝟙 b)).hom ≫
        𝟙 a ◁ ((ρ_ (A.map f)).hom ≫
          ((@counitIso B instB a b).app f).hom ≫ (λ_ f).inv) ≫
        (α_ (𝟙 a) (𝟙 a) f).inv :=
  rfl

/-- Raw-rho unit modification for the counit adjoint equivalence. -/
def counitAdjointUnitIso :
    let A :=
      @Pseudofunctor.comp B instB (Paths B) (@stringBicategory B instB)
        B instB (@singletonPseudofunctor B instB)
        (@evaluationPseudofunctor B instB)
    𝟙 A ≅
      (show @Pseudofunctor.StrongTrans B instB B instB A A from
        Pseudofunctor.StrongTrans.vcomp
        (@counitStrongTrans B instB) (@reverseCounitStrongTrans B instB)) :=
  Pseudofunctor.StrongTrans.isoMk
    (fun a => (ρ_ (𝟙 a)).symm)
    (by
      intro a b f
      let A :=
        @Pseudofunctor.comp B instB (Paths B) (@stringBicategory B instB)
          B instB (@singletonPseudofunctor B instB)
          (@evaluationPseudofunctor B instB)
      let C := (@counitIso B instB a b).app f
      simp only [counitReversePairNaturality_hom,
        Pseudofunctor.StrongTrans.categoryStruct_id_naturality_hom,
        Iso.symm_hom]
      exact counitEquivNativeUnitFrame (A.map f) f C)

/-- Raw-rho counit modification for the counit adjoint equivalence. -/
def counitAdjointCounitIso :
    let A :=
      @Pseudofunctor.comp B instB (Paths B) (@stringBicategory B instB)
        B instB (@singletonPseudofunctor B instB)
        (@evaluationPseudofunctor B instB)
    let J := @Pseudofunctor.id B instB
    @Iso (@Pseudofunctor.StrongTrans B instB B instB J J)
      (@Pseudofunctor.StrongTrans.homCategory B instB B instB J J)
      (@Pseudofunctor.StrongTrans.vcomp B instB B instB J A J
        (@reverseCounitStrongTrans B instB) (@counitStrongTrans B instB))
      (@Pseudofunctor.StrongTrans.id B instB B instB J) :=
  Pseudofunctor.StrongTrans.isoMk
    (fun a => ρ_ (𝟙 a))
    (by
      intro a b f
      let A :=
        @Pseudofunctor.comp B instB (Paths B) (@stringBicategory B instB)
          B instB (@singletonPseudofunctor B instB)
          (@evaluationPseudofunctor B instB)
      let C := (@counitIso B instB a b).app f
      let H : Category.{w} (a ⟶ b) := instB.homCategory a b
      let Af : a ⟶ b := A.map f
      let iA : a ⟶ a := 𝟙 a
      let iB : b ⟶ b := 𝟙 b
      let left0 := f ◁ (ρ_ iB).hom
      let m0 := (α_ f iB iB).inv
      let m1 := ((ρ_ f).hom ≫ C.inv ≫ (λ_ Af).inv) ▷ iB
      let m2 := (α_ iA Af iB).hom
      let m3 := iA ◁ ((ρ_ Af).hom ≫ C.hom ≫ (λ_ f).inv)
      let m4 := (α_ iA iA f).inv
      let suffix := (ρ_ iA).hom ▷ f
      have hFrame := @counitEquivNativeCounitFrame B instB a b
        Af f C
      change
        left0 ≫ ((ρ_ f).hom ≫ (λ_ f).inv) =
          (m0 ≫ m1 ≫ m2 ≫ m3 ≫ m4) ≫ suffix
      change
        left0 ≫ ((ρ_ f).hom ≫ (λ_ f).inv) =
          m0 ≫ m1 ≫ m2 ≫ m3 ≫ m4 ≫ suffix at hFrame
      have h3 :
          (m3 ≫ m4) ≫ suffix = m3 ≫ m4 ≫ suffix :=
        H.assoc m3 m4 suffix
      have h2 :
          (m2 ≫ m3 ≫ m4) ≫ suffix =
            m2 ≫ m3 ≫ m4 ≫ suffix :=
        (H.assoc m2 (m3 ≫ m4) suffix).trans
          (congrArg (fun z => m2 ≫ z) h3)
      have h1 :
          (m1 ≫ m2 ≫ m3 ≫ m4) ≫ suffix =
            m1 ≫ m2 ≫ m3 ≫ m4 ≫ suffix :=
        (H.assoc m1 (m2 ≫ m3 ≫ m4) suffix).trans
          (congrArg (fun z => m1 ≫ z) h2)
      have h0 :
          (m0 ≫ m1 ≫ m2 ≫ m3 ≫ m4) ≫ suffix =
            m0 ≫ m1 ≫ m2 ≫ m3 ≫ m4 ≫ suffix :=
        (H.assoc m0 (m1 ≫ m2 ≫ m3 ≫ m4) suffix).trans
          (congrArg (fun z => m0 ≫ z) h1)
      exact hFrame.trans h0.symm)

/-- Direct adjoint equivalence between singleton-evaluation and identity,
preserving the raw-rho counit rather than adjointifying it. -/
def counitAdjointEquivalence :
    let A :=
      @Pseudofunctor.comp B instB (Paths B) (@stringBicategory B instB)
        B instB (@singletonPseudofunctor B instB)
        (@evaluationPseudofunctor B instB)
    Bicategory.Equivalence A (@Pseudofunctor.id B instB) := by
  let A :=
    @Pseudofunctor.comp B instB (Paths B) (@stringBicategory B instB)
      B instB (@singletonPseudofunctor B instB)
      (@evaluationPseudofunctor B instB)
  let epsilon := @counitStrongTrans B instB
  let mu := @reverseCounitStrongTrans B instB
  let eta := @counitAdjointUnitIso B instB
  let epsilonLoop := @counitAdjointCounitIso B instB
  exact {
    hom := epsilon
    inv := mu
    unit := eta
    counit := epsilonLoop
    left_triangle := by
      apply Iso.ext
      apply Pseudofunctor.StrongTrans.homCategory.ext
      intro a
      change
        Bicategory.leftZigzag
            (ρ_ (𝟙 a)).inv (ρ_ (𝟙 a)).hom =
          (λ_ (𝟙 a)).hom ≫ (ρ_ (𝟙 a)).inv
      exact Bicategory.Equivalence.left_triangle_hom
        (Bicategory.Equivalence.id a)
  }

/-- The forward comparison is the actual counit StrongTrans. -/
theorem counitAdjointEquivalence_hom :
    (counitAdjointEquivalence (B := B)).hom =
      @counitStrongTrans B instB :=
  rfl

/-- The reverse comparison is the actual independently constructed mu. -/
theorem counitAdjointEquivalence_inv :
    (counitAdjointEquivalence (B := B)).inv =
      @reverseCounitStrongTrans B instB :=
  rfl

/-- The unit modification is the raw rho-inverse loop. -/
theorem counitAdjointEquivalence_unit :
    (counitAdjointEquivalence (B := B)).unit =
      @counitAdjointUnitIso B instB :=
  rfl

/-- The counit modification is the raw rho loop, unchanged by adjointification. -/
theorem counitAdjointEquivalence_counit :
    (counitAdjointEquivalence (B := B)).counit =
      @counitAdjointCounitIso B instB :=
  rfl

/-- Full left triangle of the direct adjoint equivalence. -/
theorem counitAdjointEquivalence_left_triangle :
    let e := counitAdjointEquivalence (B := B)
    Bicategory.leftZigzagIso e.unit e.counit =
      λ_ e.hom ≪≫ (ρ_ e.hom).symm :=
  (counitAdjointEquivalence (B := B)).left_triangle

/-- Full right triangle, derived from the native equivalence API. -/
theorem counitAdjointEquivalence_right_triangle :
    let e := counitAdjointEquivalence (B := B)
    Bicategory.rightZigzagIso e.unit e.counit =
      ρ_ e.inv ≪≫ (λ_ e.inv).symm :=
  Bicategory.Equivalence.right_triangle (counitAdjointEquivalence (B := B))

end CategoryTheory.Bicategory.StrictificationHom
