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

public import MathlibExt.CategoryTheory.IsEqualityMorphism.Transport
public import MathlibExt.CategoryTheory.Bicategory.EndConjugation.CapTransport
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.App
public import MathlibExt.CategoryTheory.StrictThreeCategory.ConjugatedInterchange
public import MathlibExt.CategoryTheory.StrictThreeCategory.ToTricategory.Data
import MathlibExt.CategoryTheory.Bicategory.Adjunction.Operations
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod
import MathlibExt.CategoryTheory.Bicategory.Normalize.Using

/-!
# Strict counit centrality for the chosen square adjunction

The complete counit of the horizontal product of the specified equivalence
is central on the two strict unit-padded cells. All product, mapping and
composite adjunction caps and all strict boundary transports remain explicit.
-/

@[expose] public section

namespace CategoryTheory.StrictThreeCategory.CounitCentrality

open CategoryTheory Category Bicategory Pseudofunctor MonoidalCategory
  TricategoryStruct TricategoryData Bicategory.EndConjugation
  Bicategory.EndConjugation.CapTransport
open scoped Bicategory Pseudofunctor.StrongTrans TricategoryCells CategoryTheory.Prod

universe uC vC wC xC

private theorem map_three_comp {A D : Type*} [Category A] [Category D]
    (F : A ⥤ D) {a b c d : A} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    F.map (f ≫ (g ≫ h)) = F.map f ≫ (F.map g ≫ F.map h) :=
  (F.map_comp f (g ≫ h)).trans
    (congrArg (fun k => F.map f ≫ k) (F.map_comp g h))

private theorem map_four_comp {A D : Type*} [Category A] [Category D]
    (F : A ⥤ D) {a b c d e : A}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) :
    F.map (f ≫ (g ≫ (h ≫ i))) = (F.map f ≫ F.map g) ≫ (F.map h ≫ F.map i) :=
  (map_three_comp F f g (h ≫ i)).trans
    ((congrArg (fun k => F.map f ≫ (F.map g ≫ k)) (F.map_comp h i)).trans
      (Category.assoc _ _ _).symm)

/-- EndMonoidal tensor morphisms in a strict wrapper are strict 1-composites. -/
theorem strictEndMonoidal_tensorHom_eq_compThreeOne
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a b : StrictThreeCategory.AsTricategory C} {f : a ⟶ b}
    {X₁ Y₁ X₂ Y₂ : f ⟶ f}
    (α : X₁ ⟶ Y₁) (β : X₂ ⟶ Y₂) :
    α ⊗ₘ β = C.compThreeOne α β := by
  rw [MonoidalCategory.tensorHom_def]
  have hInter := C.interchangeThreeOneTwo α (C.idThree Y₁)
    (C.idThree X₂) β
  have hDef : Bicategory.whiskerRight α X₂ ≫
      Bicategory.whiskerLeft Y₁ β =
      C.compThreeTwo (C.compThreeOne α (C.idThree X₂))
        (C.compThreeOne (C.idThree Y₁) β) := rfl
  set_option backward.isDefEq.respectTransparency false in
  set_option backward.isDefEq.respectTransparency.types false in
    exact hDef.trans (hInter.trans (by
      rw [C.threeTwoIdRight, C.threeTwoIdLeft]))

/-- Wrapper-indexed left whiskering of an equality-induced 3-cell. -/
private theorem whiskerLeft_eqToHom_wrapper
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a b : StrictThreeCategory.AsTricategory C}
    {p q r : a ⟶ b} (e : p ⟶ q) {α β : q ⟶ r}
    (k : α = β) :
    C.compThreeOne (C.idThree e) (eqToHom k) =
      eqToHom (congrArg (e ≫ ·) k) := by
  cases k
  exact C.threeOneId _ _

/-- Wrapper-indexed right whiskering of an equality-induced 3-cell. -/
private theorem whiskerRight_eqToHom_wrapper
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a b : StrictThreeCategory.AsTricategory C}
    {p q r : a ⟶ b} {α β : p ⟶ q}
    (k : α = β) (e : q ⟶ r) :
    C.compThreeOne (eqToHom k) (C.idThree e) =
      eqToHom (congrArg (· ≫ e) k) := by
  cases k
  exact C.threeOneId _ _

/-- Strict-wrapper left whiskering preserves equality-induced morphisms. -/
theorem isEqHom_whiskerLeft_bicat
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a b : StrictThreeCategory.AsTricategory C}
    {f g h : a ⟶ b} {α β : g ⟶ h} {Γ : α ⟶ β}
    (e : f ⟶ g) (hΓ : IsEqualityMorphism Γ) :
    IsEqualityMorphism (e ◁ Γ) := by
  obtain ⟨k, rfl⟩ := hΓ
  dsimp only [Bicategory.whiskerLeft,
    StrictThreeCategory.homBicategory]
  exact ⟨_, whiskerLeft_eqToHom_wrapper C e k⟩

/-- Strict-wrapper right whiskering preserves equality-induced morphisms. -/
theorem isEqHom_whiskerRight_bicat
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a b : StrictThreeCategory.AsTricategory C}
    {f g h : a ⟶ b} {α β : f ⟶ g} {Γ : α ⟶ β}
    (e : g ⟶ h) (hΓ : IsEqualityMorphism Γ) :
    IsEqualityMorphism (Γ ▷ e) := by
  obtain ⟨k, rfl⟩ := hΓ
  dsimp only [Bicategory.whiskerRight,
    StrictThreeCategory.homBicategory]
  exact ⟨_, whiskerRight_eqToHom_wrapper C k e⟩

/-- The hom of a strict horizontal-composition compositor is
equality-induced. -/
theorem strictCompMapComp_hom_isEqHom
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a b c : StrictThreeCategory.AsTricategory C}
    {X Y Z : (a ⟶ b) × (b ⟶ c)} (f : X ⟶ Y) (g : Y ⟶ Z) :
    let H := TricategoryStruct.comp'
      (B := StrictThreeCategory.AsTricategory C)
      (a := a) (b := b) (c := c)
    IsEqualityMorphism (H.mapComp f g).hom := by
  dsimp only [TricategoryStruct.comp',
    StrictThreeCategory.structTricategoryStruct,
    StrictThreeCategory.compPseudofunctor, eqToIso]
  exact ⟨_, rfl⟩

/-- The inverse of a strict horizontal-composition compositor is
equality-induced. -/
theorem strictCompMapComp_inv_isEqHom
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a b c : StrictThreeCategory.AsTricategory C}
    {X Y Z : (a ⟶ b) × (b ⟶ c)} (f : X ⟶ Y) (g : Y ⟶ Z) :
    let H := TricategoryStruct.comp'
      (B := StrictThreeCategory.AsTricategory C)
      (a := a) (b := b) (c := c)
    IsEqualityMorphism (H.mapComp f g).inv := by
  exact isEqualityMorphism_isoInv (strictCompMapComp_hom_isEqHom C f g)

/-- The hom of the strict horizontal-composition identity constraint is
equality-induced. -/
theorem strictCompMapId_hom_isEqHom
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a b c : StrictThreeCategory.AsTricategory C}
    (X : (a ⟶ b) × (b ⟶ c)) :
    let H := TricategoryStruct.comp'
      (B := StrictThreeCategory.AsTricategory C)
      (a := a) (b := b) (c := c)
    IsEqualityMorphism (H.mapId X).hom := by
  dsimp only [TricategoryStruct.comp',
    StrictThreeCategory.structTricategoryStruct,
    StrictThreeCategory.compPseudofunctor, eqToIso]
  exact ⟨_, rfl⟩

/-- Strict-wrapper associator homs are equality-induced. -/
theorem isEqHom_bicat_associator_hom
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a b : StrictThreeCategory.AsTricategory C}
    {f g h k : a ⟶ b} (X : f ⟶ g) (Y : g ⟶ h) (Z : h ⟶ k) :
    IsEqualityMorphism (Bicategory.associator X Y Z).hom := by
  dsimp only [Bicategory.associator,
    StrictThreeCategory.homBicategory, eqToIso]
  exact ⟨_, rfl⟩

/-- Strict-wrapper associator inverses are equality-induced. -/
theorem isEqHom_bicat_associator_inv
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a b : StrictThreeCategory.AsTricategory C}
    {f g h k : a ⟶ b} (X : f ⟶ g) (Y : g ⟶ h) (Z : h ⟶ k) :
    IsEqualityMorphism (Bicategory.associator X Y Z).inv :=
  isEqualityMorphism_isoInv (isEqHom_bicat_associator_hom C X Y Z)

/-- Strict-wrapper left-unitor homs are equality-induced. -/
theorem isEqHom_bicat_leftUnitor_hom
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a b : StrictThreeCategory.AsTricategory C}
    {f g : a ⟶ b} (X : f ⟶ g) :
    IsEqualityMorphism (Bicategory.leftUnitor X).hom := by
  dsimp only [Bicategory.leftUnitor,
    StrictThreeCategory.homBicategory, eqToIso]
  exact ⟨_, rfl⟩

/-- Strict-wrapper left-unitor inverses are equality-induced. -/
theorem isEqHom_bicat_leftUnitor_inv
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a b : StrictThreeCategory.AsTricategory C}
    {f g : a ⟶ b} (X : f ⟶ g) :
    IsEqualityMorphism (Bicategory.leftUnitor X).inv :=
  isEqualityMorphism_isoInv (isEqHom_bicat_leftUnitor_hom C X)

/-- Strict-wrapper right-unitor homs are equality-induced. -/
theorem isEqHom_bicat_rightUnitor_hom
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a b : StrictThreeCategory.AsTricategory C}
    {f g : a ⟶ b} (X : f ⟶ g) :
    IsEqualityMorphism (Bicategory.rightUnitor X).hom := by
  dsimp only [Bicategory.rightUnitor,
    StrictThreeCategory.homBicategory, eqToIso]
  exact ⟨_, rfl⟩

theorem mapConjugationSourceEnter_isEqHom
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a b : C.Obj} {p q : C.One a b}
    (e : p ≌ q) (X Y : C.Two p p) :
    IsEqualityMorphism (mapConjugationSourceEnter e X Y) := by
  dsimp only [mapConjugationSourceEnter]
  apply isEqualityMorphism_comp
  · exact isEqHom_bicat_associator_hom C _ _ _
  · apply isEqualityMorphism_comp
    · exact isEqHom_whiskerLeft_bicat C e.inv
        (isEqHom_bicat_associator_hom C _ _ _)
    · exact isEqHom_whiskerLeft_bicat C e.inv
        (isEqHom_whiskerLeft_bicat C X
          (isEqHom_bicat_associator_inv C _ _ _))

theorem mapConjugationSourceExit_isEqHom
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a b : C.Obj} {p q : C.One a b}
    (e : p ≌ q) (X Y : C.Two p p) :
    IsEqualityMorphism (mapConjugationSourceExit e X Y) := by
  dsimp only [mapConjugationSourceExit]
  apply isEqualityMorphism_comp
  · exact isEqHom_whiskerLeft_bicat C e.inv
      (isEqHom_whiskerLeft_bicat C X
        (isEqHom_bicat_leftUnitor_hom C _))
  · exact isEqHom_whiskerLeft_bicat C e.inv
      (isEqHom_bicat_associator_inv C _ _ _)

theorem strictLUnitCompositeCounitFirst_isEqHom
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a : StrictThreeCategory.AsTricategory C} {q : a ⟶ a}
    (f : ((𝟙 a) ≫ (𝟙 a)) ≌ q) :
    IsEqualityMorphism (transViaAdjunctionCounitFirst
      (Bicategory.Equivalence.appEquiv
        (TricategoryData.leftUnitor
          (B := StrictThreeCategory.AsTricategory C) (a := a) (b := a))
        (𝟙 a)).symm f) := by
  have hCounit : IsEqualityMorphism
      (Bicategory.Equivalence.appEquiv
        (TricategoryData.leftUnitor
          (B := StrictThreeCategory.AsTricategory C) (a := a) (b := a))
        (𝟙 a)).symm.counit.hom := by
    dsimp only [Bicategory.Equivalence.appEquiv,
      TricategoryData.leftUnitor,
      StrictThreeCategory.dataTricategoryData,
      StrictThreeCategory.leftUnitorEquiv]
    refine ⟨StrictThreeCategory.castTwo_id_comp_left C
      (C.oneIdLeft (C.idOne a)), ?_⟩
    rfl
  dsimp only [transViaAdjunctionCounitFirst, bicategoricalComp]
  dsimp only [BicategoricalCoherence.iso]
  simp only [Iso.trans_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerRightIso_hom, Iso.refl_hom,
    Category.comp_id, Category.id_comp]
  apply isEqualityMorphism_comp
  · apply isEqualityMorphism_comp
    · apply isEqualityMorphism_comp
      · exact isEqHom_bicat_associator_hom C _ _ _
      · apply isEqHom_whiskerLeft_bicat C _
        apply isEqualityMorphism_comp
        · exact isEqHom_whiskerRight_bicat C _ (isEqualityMorphism_eqToHom rfl)
        · exact isEqHom_bicat_associator_inv C _ _ _
    · exact isEqHom_whiskerLeft_bicat C _
        (isEqHom_whiskerRight_bicat C _ hCounit)
  · exact isEqHom_whiskerLeft_bicat C _
      (isEqHom_bicat_leftUnitor_hom C _)

theorem compThreeZero_eqToHom
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a b c : C.Obj}
    {f g : C.One a b} {h k : C.One b c}
    {α β : C.Two f g} {γ δ : C.Two h k}
    (p : α = β) (q : γ = δ) :
    C.compThreeZero (eqToHom p) (eqToHom q) =
      eqToHom (congrArg₂ (fun x y => C.compTwoZero x y) p q) := by
  cases p
  cases q
  exact C.threeZeroId α γ

theorem unitInterchangeMiddle_endpoints
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a : C.Obj} {f : C.One a a} (X Y : C.Two f f) :
    let T := StrictThreeCategory.AsTricategory C
    let aT : T := a
    let H := TricategoryStruct.comp' (B := T)
      (a := aT) (b := aT) (c := aT)
    let p : (aT ⟶ aT) × (aT ⟶ aT) := (f, f)
    let q0 : p ⟶ p := (C.idTwo f, X)
    let q1 : p ⟶ p := (Y, C.idTwo f)
    H.map q0 ≫ H.map q1 = H.map q1 ≫ H.map q0 := by
  dsimp only
  change C.compTwoOne (C.compTwoZero (C.idTwo f) X)
      (C.compTwoZero Y (C.idTwo f)) =
    C.compTwoOne (C.compTwoZero Y (C.idTwo f))
      (C.compTwoZero (C.idTwo f) X)
  calc
    _ = C.compTwoZero
        (C.compTwoOne (C.idTwo f) Y)
        (C.compTwoOne X (C.idTwo f)) :=
      C.interchangeTwo (C.idTwo f) X Y (C.idTwo f)
    _ = C.compTwoZero Y X := by
      rw [C.twoOneIdLeft, C.twoOneIdRight]
    _ = C.compTwoZero
        (C.compTwoOne Y (C.idTwo f))
        (C.compTwoOne (C.idTwo f) X) := by
      rw [C.twoOneIdRight, C.twoOneIdLeft]
    _ = _ :=
      (C.interchangeTwo Y (C.idTwo f) (C.idTwo f) X).symm

theorem unitInterchangeMiddle_isEqHom
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a : C.Obj} {f : C.One a a} (X Y : C.Two f f) :
    IsEqualityMorphism (strictUnitInterchangeMiddle C X Y) := by
  dsimp only [StrictThreeCategory.strictUnitInterchangeMiddle,
    TricategoryStruct.comp',
    StrictThreeCategory.compPseudofunctor,
    Bicategory.leftUnitor, Bicategory.rightUnitor,
    StrictThreeCategory.homBicategory, eqToIso]
  simp only [compThreeZero_eqToHom]
  apply isEqualityMorphism_comp
  · exact ⟨_, rfl⟩
  · apply isEqualityMorphism_comp
    · exact ⟨_, rfl⟩
    · apply isEqualityMorphism_comp
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩

/-- Equality-transport Iso for the strict unit-padded middle word. -/
noncomputable def unitInterchangeMiddleIso
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a : C.Obj} {f : C.One a a} (X Y : C.Two f f) :=
  eqToIso (unitInterchangeMiddle_endpoints C X Y)

/-- Hom readback of the strict unit-padded middle Iso. -/
theorem unitInterchangeMiddleIso_hom
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a : C.Obj} {f : C.One a a} (X Y : C.Two f f) :
    (unitInterchangeMiddleIso C X Y).hom =
      StrictThreeCategory.strictUnitInterchangeMiddle C X Y := by
  apply isEqualityMorphism_eq
  · exact ⟨unitInterchangeMiddle_endpoints C X Y, rfl⟩
  · exact unitInterchangeMiddle_isEqHom C X Y

/-- The canonical identity-end braiding is its equality transport. -/
theorem identityEndBraidingMor_isEqHom
    (C : StrictThreeCategory.{uC, vC, wC, xC}) {a : C.Obj}
    (X Y : StrictThreeCategory.identityEndCarrier C a) :
    IsEqualityMorphism (StrictThreeCategory.identityEndBraidingMor C a X Y) :=
  ⟨C.eckmannHilton_comm X Y, rfl⟩

theorem strictConjugationWordIso_eq_braiding_of_mu_heq
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {aC : C.Obj} {q : C.One aC aC}
    (d : (C.idOne aC : C.One aC aC) ≌ q)
    (U V : C.Two q q) (φ : C.compTwoOne U V ≅ C.compTwoOne V U)
    (hφ : IsEqualityMorphism φ.hom)
    (hmu : HEq (conjugationMuIso d.symm U V).hom
      (conjugationMuIso d.symm V U).hom) :
    let J := conjugationFunctor d.symm
    conjugationWordIso d U V V U φ =
      StrictThreeCategory.identityEndBraiding C aC (J.obj U) (J.obj V) := by
  dsimp only
  let J := conjugationFunctor d.symm
  let muUV := conjugationMuIso d.symm U V
  let muVU := conjugationMuIso d.symm V U
  let braid := StrictThreeCategory.identityEndBraiding C aC (J.obj U) (J.obj V)
  have hMapped : IsEqualityMorphism (J.map φ.hom) := isEqualityMorphism_map J hφ
  have hBraid : IsEqualityMorphism braid.hom := by
    exact identityEndBraidingMor_isEqHom C (J.obj U) (J.obj V)
  have hSquare : muUV.hom ≫ J.map φ.hom = braid.hom ≫ muVU.hom :=
    (isEqualityMorphism_naturality_iff_heq muUV.hom (J.map φ.hom)
      braid.hom muVU.hom hBraid hMapped).2 hmu
  apply Iso.ext
  change muUV.hom ≫ (J.map φ.hom ≫ muVU.inv) = braid.hom
  exact (Category.assoc muUV.hom (J.map φ.hom) muVU.inv).symm.trans
    ((Iso.comp_inv_eq muVU).2 hSquare)


/-- Componentwise product of the two actual specified adjunctions. -/
noncomputable def strictSquareProductEquivalence
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a : C.Obj} {f : C.One a a}
    (e : (C.idOne a : C.One a a) ≌ f) :
    ((C.idOne a, C.idOne a) : (C.One a a) × (C.One a a)) ≌ (f, f) := by
  letI : IsIso e.adj.unit := by
    change IsIso e.unit.hom
    infer_instance
  letI : IsIso e.adj.counit := by
    change IsIso e.counit.hom
    infer_instance
  let rawAdj := Bicategory.Adjunction.prodAdj e.adj e.adj
  letI : IsIso rawAdj.unit.1 := by
    change IsIso e.adj.unit
    infer_instance
  letI : IsIso rawAdj.unit.2 := by
    change IsIso e.adj.unit
    infer_instance
  letI : IsIso rawAdj.counit.1 := by
    change IsIso e.adj.counit
    infer_instance
  letI : IsIso rawAdj.counit.2 := by
    change IsIso e.adj.counit
    infer_instance
  letI : IsIso rawAdj.unit := by
    apply (isIso_prod_iff (f := rawAdj.unit)).2
    exact ⟨inferInstance, inferInstance⟩
  letI : IsIso rawAdj.counit := by
    apply (isIso_prod_iff (f := rawAdj.counit)).2
    exact ⟨inferInstance, inferInstance⟩
  exact rawAdj.toEquivalence

/-- Horizontal mapping keeps the product's original unit and counit. -/
noncomputable def strictSquareTensorEquivalence
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a : C.Obj} {f : C.One a a}
    (e : (C.idOne a : C.One a a) ≌ f) :
    (C.compOne (C.idOne a) (C.idOne a) : C.One a a) ≌ C.compOne f f := by
  let T := StrictThreeCategory.AsTricategory C
  let aT : T := a
  let H := TricategoryStruct.comp' (B := T)
    (a := aT) (b := aT) (c := aT)
  exact H.mapEquivalenceViaAdjunction (strictSquareProductEquivalence C e)

/-- The strict unit equivalence precedes the complete horizontal product adjunction. -/
noncomputable def strictSquareEquivalence
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a : C.Obj} {f : C.One a a}
    (e : (C.idOne a : C.One a a) ≌ f) :
    (C.idOne a : C.One a a) ≌ C.compOne f f := by
  let T := StrictThreeCategory.AsTricategory C
  let aT : T := a
  let I : aT ⟶ aT := 𝟙 aT
  let unit := (Bicategory.Equivalence.appEquiv
    (TricategoryData.leftUnitor (B := T) (a := aT) (b := aT)) I).symm
  exact unit.transViaAdjunction (strictSquareTensorEquivalence C e)

/-- The mapped tensor counit contains the two actual original e counits. -/
theorem strictSquareTensorEquivalence_counit_hom
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a : C.Obj} {f : C.One a a}
    (e : (C.idOne a : C.One a a) ≌ f) :
    let T := StrictThreeCategory.AsTricategory C
    let aT : T := a
    let I : aT ⟶ aT := 𝟙 aT
    let H := TricategoryStruct.comp' (B := T)
      (a := aT) (b := aT) (c := aT)
    let pI : (aT ⟶ aT) × (aT ⟶ aT) := (I, I)
    let pf : (aT ⟶ aT) × (aT ⟶ aT) := (f, f)
    let r : pf ⟶ pI := (e.inv, e.inv)
    let l : pI ⟶ pf := (e.hom, e.hom)
    (strictSquareTensorEquivalence C e).counit.hom =
      (H.mapComp r l).inv ≫
        (H.map₂ (e.counit.hom, e.counit.hom) ≫ (H.mapId (f, f)).hom) := by
  unfold strictSquareTensorEquivalence
  dsimp only
  simp only [Pseudofunctor.mapEquivalenceViaAdjunction_counit,
    Iso.trans_hom, Iso.symm_hom, Pseudofunctor.map₂Iso_hom', Category.assoc]
  rfl

/-- The squared counit retains the strict-unit atom and the mapped product counit. -/
theorem strictSquareEquivalence_counit_hom_two
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a : C.Obj} {f : C.One a a}
    (e : (C.idOne a : C.One a a) ≌ f) :
    let T := StrictThreeCategory.AsTricategory C
    let aT : T := a
    let I : aT ⟶ aT := 𝟙 aT
    let unit := (Bicategory.Equivalence.appEquiv
      (TricategoryData.leftUnitor (B := T) (a := aT) (b := aT)) I).symm
    let tensor := strictSquareTensorEquivalence C e
    (strictSquareEquivalence C e).counit.hom =
      transViaAdjunctionCounitFirst unit tensor ≫ tensor.counit.hom := by
  dsimp only [strictSquareEquivalence]
  exact transViaAdjunction_counit_hom_two _ _

/-- Hom projection uses the original forward arrow twice. -/
theorem strictSquareEquivalence_hom
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a : C.Obj} {f : C.One a a}
    (e : (C.idOne a : C.One a a) ≌ f) :
    (strictSquareEquivalence C e).hom =
      TricategoryData.lUnit₂Inv (B := StrictThreeCategory.AsTricategory C)
        (C.idOne a) ≫ (e.hom ⊗ₜ e.hom) := by
  rfl

theorem strictThreeOneAssoc_heq
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a b : C.Obj} {f g h k : C.One a b}
    {α β : C.Two f g} {γ δ : C.Two g h} {ε ζ : C.Two h k}
    (Gamma : C.Three α β) (Delta : C.Three γ δ)
    (E : C.Three ε ζ) :
    HEq (C.compThreeOne (C.compThreeOne Gamma Delta) E)
      (C.compThreeOne Gamma (C.compThreeOne Delta E)) := by
  have castThree_heq : ∀
      {A A' B B' : C.Two f k}
      (hA : A = A') (hB : B = B') (X : C.Three A B),
      HEq (C.castThree hA hB X) X := by
    intro A A' B B' hA hB X
    cases hA
    cases hB
    exact HEq.rfl
  have hCast := castThree_heq
    (C.twoOneAssoc α γ ε) (C.twoOneAssoc β δ ζ)
    (C.compThreeOne (C.compThreeOne Gamma Delta) E)
  exact hCast.symm.trans (heq_of_eq (C.threeOneAssoc Gamma Delta E))

theorem strictCompThreeOne_congr
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a b : C.Obj}
    {f g h f' g' h' : C.One a b}
    (hf : f = f') (hg : g = g') (hh : h = h')
    {α β : C.Two f g} {γ δ : C.Two g h}
    {α' β' : C.Two f' g'} {γ' δ' : C.Two g' h'}
    (hα : HEq α α') (hβ : HEq β β')
    (hγ : HEq γ γ') (hδ : HEq δ δ')
    {X : C.Three α β} {Y : C.Three γ δ}
    {X' : C.Three α' β'} {Y' : C.Three γ' δ'}
    (hX : HEq X X') (hY : HEq Y Y') :
    HEq (C.compThreeOne X Y) (C.compThreeOne X' Y') := by
  cases hf
  cases hg
  cases hh
  cases hα
  cases hβ
  cases hγ
  cases hδ
  cases hX
  cases hY
  exact HEq.rfl

theorem strictWhiskerLeft_heq
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a b : C.Obj} {f g h : C.One a b}
    {alpha beta : C.Two f g} (A : C.Three alpha beta)
    {gamma delta gamma' delta' : C.Two g h}
    (hgamma : gamma = gamma') (hdelta : delta = delta')
    {Y : C.Three gamma delta} {Y' : C.Three gamma' delta'}
    (hY : HEq Y Y') :
    HEq (C.compThreeOne A Y) (C.compThreeOne A Y') := by
  cases hgamma
  cases hdelta
  cases hY
  exact HEq.rfl

theorem strictTwoGridFive
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a b c : C.Obj} {p q : C.One a c}
    {f₀ f₁ f₂ f₃ f₄ f₅ : C.One a b}
    {g₀ g₁ g₂ g₃ g₄ g₅ : C.One b c}
    (P : C.Two p (C.compOne f₀ g₀))
    (A₁ : C.Two f₀ f₁) (A₂ : C.Two g₀ g₁)
    (B₁ : C.Two f₁ f₂) (B₂ : C.Two g₁ g₂)
    (D₁ : C.Two f₂ f₃) (D₂ : C.Two g₂ g₃)
    (E₁ : C.Two f₃ f₄) (E₂ : C.Two g₃ g₄)
    (G₁ : C.Two f₄ f₅) (G₂ : C.Two g₄ g₅)
    (Q : C.Two (C.compOne f₅ g₅) q) :
    C.compTwoOne (C.compTwoOne P (C.compTwoZero A₁ A₂))
        (C.compTwoOne (C.compTwoZero B₁ B₂)
          (C.compTwoOne (C.compTwoZero D₁ D₂)
            (C.compTwoOne (C.compTwoZero E₁ E₂)
              (C.compTwoOne (C.compTwoZero G₁ G₂) Q)))) =
      C.compTwoOne P
        (C.compTwoOne
          (C.compTwoZero
            (C.compTwoOne A₁
              (C.compTwoOne B₁
                (C.compTwoOne D₁ (C.compTwoOne E₁ G₁))))
            (C.compTwoOne A₂
              (C.compTwoOne B₂
                (C.compTwoOne D₂ (C.compTwoOne E₂ G₂))))) Q) := by
  let ZEG := C.compTwoZero (C.compTwoOne E₁ G₁)
    (C.compTwoOne E₂ G₂)
  let ZDEG := C.compTwoZero
    (C.compTwoOne D₁ (C.compTwoOne E₁ G₁))
    (C.compTwoOne D₂ (C.compTwoOne E₂ G₂))
  let ZBDEG := C.compTwoZero
    (C.compTwoOne B₁
      (C.compTwoOne D₁ (C.compTwoOne E₁ G₁)))
    (C.compTwoOne B₂
      (C.compTwoOne D₂ (C.compTwoOne E₂ G₂)))
  let ZABDEG := C.compTwoZero
    (C.compTwoOne A₁
      (C.compTwoOne B₁
        (C.compTwoOne D₁ (C.compTwoOne E₁ G₁))))
    (C.compTwoOne A₂
      (C.compTwoOne B₂
        (C.compTwoOne D₂ (C.compTwoOne E₂ G₂))))
  have hEG : C.compTwoOne (C.compTwoZero E₁ E₂)
        (C.compTwoOne (C.compTwoZero G₁ G₂) Q) =
      C.compTwoOne ZEG Q := by
    calc
      _ = C.compTwoOne
          (C.compTwoOne (C.compTwoZero E₁ E₂)
            (C.compTwoZero G₁ G₂)) Q :=
        (C.twoOneAssoc _ _ _).symm
      _ = _ := congrArg (fun z => C.compTwoOne z Q)
        (C.interchangeTwo E₁ E₂ G₁ G₂)
  have hDEG : C.compTwoOne (C.compTwoZero D₁ D₂)
        (C.compTwoOne (C.compTwoZero E₁ E₂)
          (C.compTwoOne (C.compTwoZero G₁ G₂) Q)) =
      C.compTwoOne ZDEG Q := by
    calc
      _ = C.compTwoOne (C.compTwoZero D₁ D₂)
          (C.compTwoOne ZEG Q) :=
        congrArg (C.compTwoOne (C.compTwoZero D₁ D₂)) hEG
      _ = C.compTwoOne
          (C.compTwoOne (C.compTwoZero D₁ D₂) ZEG) Q :=
        (C.twoOneAssoc _ _ _).symm
      _ = _ := congrArg (fun z => C.compTwoOne z Q)
        (C.interchangeTwo D₁ D₂
          (C.compTwoOne E₁ G₁) (C.compTwoOne E₂ G₂))
  have hBDEG : C.compTwoOne (C.compTwoZero B₁ B₂)
        (C.compTwoOne (C.compTwoZero D₁ D₂)
          (C.compTwoOne (C.compTwoZero E₁ E₂)
            (C.compTwoOne (C.compTwoZero G₁ G₂) Q))) =
      C.compTwoOne ZBDEG Q := by
    calc
      _ = C.compTwoOne (C.compTwoZero B₁ B₂)
          (C.compTwoOne ZDEG Q) :=
        congrArg (C.compTwoOne (C.compTwoZero B₁ B₂)) hDEG
      _ = C.compTwoOne
          (C.compTwoOne (C.compTwoZero B₁ B₂) ZDEG) Q :=
        (C.twoOneAssoc _ _ _).symm
      _ = _ := congrArg (fun z => C.compTwoOne z Q)
        (C.interchangeTwo B₁ B₂
          (C.compTwoOne D₁ (C.compTwoOne E₁ G₁))
          (C.compTwoOne D₂ (C.compTwoOne E₂ G₂)))
  have hABDEG : C.compTwoOne (C.compTwoZero A₁ A₂)
        (C.compTwoOne (C.compTwoZero B₁ B₂)
          (C.compTwoOne (C.compTwoZero D₁ D₂)
            (C.compTwoOne (C.compTwoZero E₁ E₂)
              (C.compTwoOne (C.compTwoZero G₁ G₂) Q)))) =
      C.compTwoOne ZABDEG Q := by
    calc
      _ = C.compTwoOne (C.compTwoZero A₁ A₂)
          (C.compTwoOne ZBDEG Q) :=
        congrArg (C.compTwoOne (C.compTwoZero A₁ A₂)) hBDEG
      _ = C.compTwoOne
          (C.compTwoOne (C.compTwoZero A₁ A₂) ZBDEG) Q :=
        (C.twoOneAssoc _ _ _).symm
      _ = _ := congrArg (fun z => C.compTwoOne z Q)
        (C.interchangeTwo A₁ A₂
          (C.compTwoOne B₁
            (C.compTwoOne D₁ (C.compTwoOne E₁ G₁)))
          (C.compTwoOne B₂
            (C.compTwoOne D₂ (C.compTwoOne E₂ G₂))))
  exact (C.twoOneAssoc P (C.compTwoZero A₁ A₂) _).trans
    (congrArg (C.compTwoOne P) hABDEG)

theorem strictContextMiddle_heq
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a b : C.Obj}
    {f₀ f₁ f₂ f₃ f₄ f₅ f₆ f₇ : C.One a b}
    (P : C.Two f₀ f₁) (A : C.Two f₁ f₂)
    (B : C.Two f₂ f₃) {D₀ D₁ : C.Two f₃ f₄}
    (Gamma : C.Three D₀ D₁) (E : C.Two f₄ f₅)
    (G : C.Two f₅ f₆) (Q : C.Two f₆ f₇) :
    HEq
      (C.compThreeOne (C.idThree P)
        (C.compThreeOne
          (C.compThreeOne (C.idThree A)
            (C.compThreeOne (C.idThree B)
              (C.compThreeOne Gamma
                (C.idThree (C.compTwoOne E G)))))
          (C.idThree Q)))
      (C.compThreeOne (C.idThree (C.compTwoOne P A))
        (C.compThreeOne (C.idThree B)
          (C.compThreeOne Gamma
            (C.idThree (C.compTwoOne E (C.compTwoOne G Q)))))) := by
  simp only [← C.threeOneId]
  let p3 := C.idThree P
  let a3 := C.idThree A
  let b3 := C.idThree B
  let e3 := C.idThree E
  let g3 := C.idThree G
  let q3 := C.idThree Q
  let eg3 := C.compThreeOne e3 g3
  let xeg3 := C.compThreeOne Gamma eg3
  let bxeg3 := C.compThreeOne b3 xeg3
  have h0 := strictThreeOneAssoc_heq C a3 bxeg3 q3
  have hp0 : HEq
      (C.compThreeOne p3 (C.compThreeOne (C.compThreeOne a3 bxeg3) q3))
      (C.compThreeOne p3 (C.compThreeOne a3 (C.compThreeOne bxeg3 q3))) := by
    exact strictWhiskerLeft_heq C p3
      (C.twoOneAssoc A
        (C.compTwoOne B (C.compTwoOne D₀ (C.compTwoOne E G))) Q)
      (C.twoOneAssoc A
        (C.compTwoOne B (C.compTwoOne D₁ (C.compTwoOne E G))) Q) h0
  have h1 := strictThreeOneAssoc_heq C b3 xeg3 q3
  have ha1 : HEq
      (C.compThreeOne a3 (C.compThreeOne (C.compThreeOne b3 xeg3) q3))
      (C.compThreeOne a3 (C.compThreeOne b3 (C.compThreeOne xeg3 q3))) := by
    exact strictWhiskerLeft_heq C a3
      (C.twoOneAssoc B (C.compTwoOne D₀ (C.compTwoOne E G)) Q)
      (C.twoOneAssoc B (C.compTwoOne D₁ (C.compTwoOne E G)) Q) h1
  have hp1 : HEq
      (C.compThreeOne p3
        (C.compThreeOne a3 (C.compThreeOne (C.compThreeOne b3 xeg3) q3)))
      (C.compThreeOne p3
        (C.compThreeOne a3 (C.compThreeOne b3 (C.compThreeOne xeg3 q3)))) := by
    exact strictWhiskerLeft_heq C p3
      (congrArg (C.compTwoOne A)
        (C.twoOneAssoc B (C.compTwoOne D₀ (C.compTwoOne E G)) Q))
      (congrArg (C.compTwoOne A)
        (C.twoOneAssoc B (C.compTwoOne D₁ (C.compTwoOne E G)) Q)) ha1
  have h2 := strictThreeOneAssoc_heq C Gamma eg3 q3
  have hb2 : HEq
      (C.compThreeOne b3 (C.compThreeOne (C.compThreeOne Gamma eg3) q3))
      (C.compThreeOne b3 (C.compThreeOne Gamma (C.compThreeOne eg3 q3))) := by
    exact strictWhiskerLeft_heq C b3
      (C.twoOneAssoc D₀ (C.compTwoOne E G) Q)
      (C.twoOneAssoc D₁ (C.compTwoOne E G) Q) h2
  have ha2 : HEq
      (C.compThreeOne a3
        (C.compThreeOne b3 (C.compThreeOne (C.compThreeOne Gamma eg3) q3)))
      (C.compThreeOne a3
        (C.compThreeOne b3 (C.compThreeOne Gamma (C.compThreeOne eg3 q3)))) := by
    exact strictWhiskerLeft_heq C a3
      (congrArg (C.compTwoOne B)
        (C.twoOneAssoc D₀ (C.compTwoOne E G) Q))
      (congrArg (C.compTwoOne B)
        (C.twoOneAssoc D₁ (C.compTwoOne E G) Q)) hb2
  have hp2 : HEq
      (C.compThreeOne p3
        (C.compThreeOne a3
          (C.compThreeOne b3 (C.compThreeOne (C.compThreeOne Gamma eg3) q3))))
      (C.compThreeOne p3
        (C.compThreeOne a3
          (C.compThreeOne b3 (C.compThreeOne Gamma (C.compThreeOne eg3 q3))))) := by
    exact strictWhiskerLeft_heq C p3
      (congrArg (C.compTwoOne A)
        (congrArg (C.compTwoOne B)
          (C.twoOneAssoc D₀ (C.compTwoOne E G) Q)))
      (congrArg (C.compTwoOne A)
        (congrArg (C.compTwoOne B)
          (C.twoOneAssoc D₁ (C.compTwoOne E G) Q))) ha2
  have h3 := strictThreeOneAssoc_heq C e3 g3 q3
  have hx3 : HEq
      (C.compThreeOne Gamma (C.compThreeOne (C.compThreeOne e3 g3) q3))
      (C.compThreeOne Gamma (C.compThreeOne e3 (C.compThreeOne g3 q3))) := by
    exact strictWhiskerLeft_heq C Gamma
      (C.twoOneAssoc E G Q) (C.twoOneAssoc E G Q) h3
  have hb3 : HEq
      (C.compThreeOne b3
        (C.compThreeOne Gamma (C.compThreeOne (C.compThreeOne e3 g3) q3)))
      (C.compThreeOne b3
        (C.compThreeOne Gamma (C.compThreeOne e3 (C.compThreeOne g3 q3)))) := by
    exact strictWhiskerLeft_heq C b3
      (congrArg (C.compTwoOne D₀) (C.twoOneAssoc E G Q))
      (congrArg (C.compTwoOne D₁) (C.twoOneAssoc E G Q)) hx3
  have ha3 : HEq
      (C.compThreeOne a3
        (C.compThreeOne b3
          (C.compThreeOne Gamma (C.compThreeOne (C.compThreeOne e3 g3) q3))))
      (C.compThreeOne a3
        (C.compThreeOne b3
          (C.compThreeOne Gamma (C.compThreeOne e3 (C.compThreeOne g3 q3))))) := by
    exact strictWhiskerLeft_heq C a3
      (congrArg (C.compTwoOne B)
        (congrArg (C.compTwoOne D₀) (C.twoOneAssoc E G Q)))
      (congrArg (C.compTwoOne B)
        (congrArg (C.compTwoOne D₁) (C.twoOneAssoc E G Q))) hb3
  have hp3 : HEq
      (C.compThreeOne p3
        (C.compThreeOne a3
          (C.compThreeOne b3
            (C.compThreeOne Gamma (C.compThreeOne (C.compThreeOne e3 g3) q3)))))
      (C.compThreeOne p3
        (C.compThreeOne a3
          (C.compThreeOne b3
            (C.compThreeOne Gamma (C.compThreeOne e3 (C.compThreeOne g3 q3)))))) := by
    exact strictWhiskerLeft_heq C p3
      (congrArg (C.compTwoOne A)
        (congrArg (C.compTwoOne B)
          (congrArg (C.compTwoOne D₀) (C.twoOneAssoc E G Q))))
      (congrArg (C.compTwoOne A)
        (congrArg (C.compTwoOne B)
          (congrArg (C.compTwoOne D₁) (C.twoOneAssoc E G Q)))) ha3
  let tail3 := C.compThreeOne b3
    (C.compThreeOne Gamma (C.compThreeOne e3 (C.compThreeOne g3 q3)))
  have hFinal := strictThreeOneAssoc_heq C p3 a3 tail3
  exact hp0.trans (hp1.trans (hp2.trans (hp3.trans hFinal.symm)))

theorem strictIdentityEndLUnitTransport_heq
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a : C.Obj} (h : C.compOne (C.idOne a) (C.idOne a) = C.idOne a)
    {alpha beta : C.Two (C.compOne (C.idOne a) (C.idOne a))
      (C.compOne (C.idOne a) (C.idOne a))}
    (Gamma : C.Three alpha beta) :
    HEq
      (C.compThreeOne
        (C.idThree (C.castTwo rfl h.symm (C.idTwo (C.idOne a))))
        (C.compThreeOne Gamma
          (C.idThree
            (C.castTwo rfl h
              (C.idTwo (C.compOne (C.idOne a) (C.idOne a)))))))
      Gamma := by
  let I := C.idOne a
  let II := C.compOne I I
  let lInv := C.castTwo rfl h.symm (C.idTwo I)
  let lHom := C.castTwo rfl h (C.idTwo II)
  have castTwo_heq : ∀ {f f' g g' : C.One a a}
      (hf : f = f') (hg : g = g') {α : C.Two f g},
      HEq (C.castTwo hf hg α) α := by
    intro f f' g g' hf hg α
    cases hf
    cases hg
    exact HEq.rfl
  have castThree_heq : ∀ {f g : C.One a a}
      {α α' β β' : C.Two f g}
      (hα : α = α') (hβ : β = β') (X : C.Three α β),
      HEq (C.castThree hα hβ X) X := by
    intro f g α α' β β' hα hβ X
    cases hα
    cases hβ
    exact HEq.rfl
  have idThree_congr : ∀ {f f' g g' : C.One a a}
      (hf : f = f') (hg : g = g')
      {α : C.Two f g} {α' : C.Two f' g'}, HEq α α' →
      HEq (C.idThree α) (C.idThree α') := by
    intro f f' g g' hf hg α α' hα
    cases hf
    cases hg
    cases hα
    exact HEq.rfl
  have compTwoOne_congr : ∀
      {f g k f' g' k' : C.One a a}
      (hf : f = f') (hg : g = g') (hk : k = k')
      {α : C.Two f g} {γ : C.Two g k}
      {α' : C.Two f' g'} {γ' : C.Two g' k'},
      HEq α α' → HEq γ γ' →
      HEq (C.compTwoOne α γ) (C.compTwoOne α' γ') := by
    intro f g k f' g' k' hf hg hk α γ α' γ' hα hγ
    cases hf
    cases hg
    cases hk
    cases hα
    cases hγ
    exact HEq.rfl
  have compThreeOne_congr : ∀
      {f g k f' g' k' : C.One a a}
      (hf : f = f') (hg : g = g') (hk : k = k')
      {α β : C.Two f g} {γ δ : C.Two g k}
      {α' β' : C.Two f' g'} {γ' δ' : C.Two g' k'}
      {X : C.Three α β} {Y : C.Three γ δ}
      {X' : C.Three α' β'} {Y' : C.Three γ' δ'},
      HEq α α' → HEq β β' →
      HEq γ γ' → HEq δ δ' →
      HEq X X' → HEq Y Y' →
      HEq (C.compThreeOne X Y) (C.compThreeOne X' Y') := by
    intro f g k f' g' k' hf hg hk α β γ δ α' β' γ' δ'
      X Y X' Y' hα hβ hγ hδ hX hY
    cases hf
    cases hg
    cases hk
    cases hα
    cases hβ
    cases hγ
    cases hδ
    cases hX
    cases hY
    exact HEq.rfl
  have hInvTwo0 : HEq lInv (C.idTwo I) :=
    castTwo_heq rfl h.symm
  have hInvTwo : HEq lInv (C.idTwo II) :=
    hInvTwo0.trans ((castTwo_heq h.symm h.symm).symm.trans
      (heq_of_eq (C.castTwo_idTwo h.symm)))
  have hHomTwo : HEq lHom (C.idTwo II) :=
    castTwo_heq rfl h
  have hInvId : HEq (C.idThree lInv) (C.idThree (C.idTwo II)) :=
    idThree_congr h.symm rfl hInvTwo
  have hHomId : HEq (C.idThree lHom) (C.idThree (C.idTwo II)) :=
    idThree_congr rfl h.symm hHomTwo
  have hInnerPad : HEq
      (C.compThreeOne Gamma (C.idThree lHom))
      (C.compThreeOne Gamma (C.idThree (C.idTwo II))) :=
    compThreeOne_congr rfl rfl h.symm
      HEq.rfl HEq.rfl hHomTwo hHomTwo HEq.rfl hHomId
  have hInnerCollapse : HEq
      (C.compThreeOne Gamma (C.idThree (C.idTwo II))) Gamma :=
    (castThree_heq _ _ _).symm.trans
      (heq_of_eq (C.threeOneIdRight Gamma))
  have hInner : HEq
      (C.compThreeOne Gamma (C.idThree lHom)) Gamma :=
    hInnerPad.trans hInnerCollapse
  have hInnerSource0 : HEq (C.compTwoOne alpha lHom)
      (C.compTwoOne alpha (C.idTwo II)) :=
    compTwoOne_congr rfl rfl h.symm HEq.rfl hHomTwo
  have hInnerTarget0 : HEq (C.compTwoOne beta lHom)
      (C.compTwoOne beta (C.idTwo II)) :=
    compTwoOne_congr rfl rfl h.symm HEq.rfl hHomTwo
  have hInnerSource : HEq (C.compTwoOne alpha lHom) alpha :=
    hInnerSource0.trans (heq_of_eq (C.twoOneIdRight alpha))
  have hInnerTarget : HEq (C.compTwoOne beta lHom) beta :=
    hInnerTarget0.trans (heq_of_eq (C.twoOneIdRight beta))
  have hOuterPad : HEq
      (C.compThreeOne (C.idThree lInv)
        (C.compThreeOne Gamma (C.idThree lHom)))
      (C.compThreeOne (C.idThree (C.idTwo II)) Gamma) :=
    compThreeOne_congr h.symm rfl h.symm
      hInvTwo hInvTwo hInnerSource hInnerTarget hInvId hInner
  have hOuterCollapse : HEq
      (C.compThreeOne (C.idThree (C.idTwo II)) Gamma) Gamma :=
    (castThree_heq _ _ _).symm.trans
      (heq_of_eq (C.threeOneIdLeft Gamma))
  exact hOuterPad.trans hOuterCollapse

theorem strictInvConjugationMu_leftUnit_factor
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a : C.Obj} {f : C.One a a}
    (e : (C.idOne a : C.One a a) ≌ f) (Z : C.Two f f) :
    let J := Bicategory.EndConjugation.conjugationFunctor e.symm
    let eps := Bicategory.EndConjugation.conjugationEpsIso e.symm
    let mu := Bicategory.EndConjugation.conjugationMuIso
      e.symm (C.idTwo f) Z
    let s := Bicategory.whiskerRightIso eps (J.obj Z)
    let w := Bicategory.leftUnitor (J.obj Z)
    let t := J.mapIso (Bicategory.leftUnitor Z)
    mu.hom = s.inv ≫ (w.hom ≫ t.inv) := by
  dsimp only
  let J := Bicategory.EndConjugation.conjugationFunctor e.symm
  let _ : J.Monoidal :=
    Bicategory.EndConjugation.conjugationMonoidal e.symm
  let eps := Bicategory.EndConjugation.conjugationEpsIso e.symm
  let mu := Bicategory.EndConjugation.conjugationMuIso
    e.symm (C.idTwo f) Z
  let s := Bicategory.whiskerRightIso eps (J.obj Z)
  let w := Bicategory.leftUnitor (J.obj Z)
  let t := J.mapIso (Bicategory.leftUnitor Z)
  have h0 := Functor.LaxMonoidal.left_unitality J Z
  have h : w.hom = s.hom ≫ (mu.hom ≫ t.hom) := by
    exact h0
  apply (cancel_epi s.hom).mp
  apply (cancel_mono t.hom).mp
  change (s.hom ≫ mu.hom) ≫ t.hom =
    (s.hom ≫ (s.inv ≫ (w.hom ≫ t.inv))) ≫ t.hom
  calc
    (s.hom ≫ mu.hom) ≫ t.hom =
        s.hom ≫ (mu.hom ≫ t.hom) := Category.assoc _ _ _
    _ = w.hom := h.symm
    _ = (s.hom ≫ (s.inv ≫ (w.hom ≫ t.inv))) ≫ t.hom := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc,
        Iso.inv_hom_id, Category.comp_id]

theorem strictInvConjugationMu_rightUnit_factor
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a : C.Obj} {f : C.One a a}
    (e : (C.idOne a : C.One a a) ≌ f) (Z : C.Two f f) :
    let J := Bicategory.EndConjugation.conjugationFunctor e.symm
    let eps := Bicategory.EndConjugation.conjugationEpsIso e.symm
    let mu := Bicategory.EndConjugation.conjugationMuIso
      e.symm Z (C.idTwo f)
    let s := Bicategory.whiskerLeftIso (J.obj Z) eps
    let w := Bicategory.rightUnitor (J.obj Z)
    let t := J.mapIso (Bicategory.rightUnitor Z)
    mu.hom = s.inv ≫ (w.hom ≫ t.inv) := by
  dsimp only
  let J := Bicategory.EndConjugation.conjugationFunctor e.symm
  let _ : J.Monoidal :=
    Bicategory.EndConjugation.conjugationMonoidal e.symm
  let eps := Bicategory.EndConjugation.conjugationEpsIso e.symm
  let mu := Bicategory.EndConjugation.conjugationMuIso
    e.symm Z (C.idTwo f)
  let s := Bicategory.whiskerLeftIso (J.obj Z) eps
  let w := Bicategory.rightUnitor (J.obj Z)
  let t := J.mapIso (Bicategory.rightUnitor Z)
  have h0 := Functor.LaxMonoidal.right_unitality J Z
  have h : w.hom = s.hom ≫ (mu.hom ≫ t.hom) := by
    exact h0
  apply (cancel_epi s.hom).mp
  apply (cancel_mono t.hom).mp
  change (s.hom ≫ mu.hom) ≫ t.hom =
    (s.hom ≫ (s.inv ≫ (w.hom ≫ t.inv))) ≫ t.hom
  calc
    (s.hom ≫ mu.hom) ≫ t.hom =
        s.hom ≫ (mu.hom ≫ t.hom) := Category.assoc _ _ _
    _ = w.hom := h.symm
    _ = (s.hom ≫ (s.inv ≫ (w.hom ≫ t.inv))) ≫ t.hom := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc,
        Iso.inv_hom_id, Category.comp_id]

theorem strictInvConjugationMu_unitPairLeft_heq
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a : C.Obj} {f : C.One a a}
    (e : (C.idOne a : C.One a a) ≌ f)
    (X Y : C.Two f f) :
    let J := Bicategory.EndConjugation.conjugationFunctor e.symm
    let eps := Bicategory.EndConjugation.conjugationEpsIso e.symm
    let mu0Y := Bicategory.EndConjugation.conjugationMuIso
      e.symm (C.idTwo f) Y
    let muX0 := Bicategory.EndConjugation.conjugationMuIso
      e.symm X (C.idTwo f)
    HEq (mu0Y.hom ⊗ₘ muX0.hom)
      (Bicategory.whiskerRight eps.inv (J.obj Y) ⊗ₘ
        Bicategory.whiskerLeft (J.obj X) eps.inv) := by
  dsimp only
  let J := Bicategory.EndConjugation.conjugationFunctor e.symm
  let _ : J.Monoidal :=
    Bicategory.EndConjugation.conjugationMonoidal e.symm
  let eps := Bicategory.EndConjugation.conjugationEpsIso e.symm
  let mu0Y := Bicategory.EndConjugation.conjugationMuIso
    e.symm (C.idTwo f) Y
  let muX0 := Bicategory.EndConjugation.conjugationMuIso
    e.symm X (C.idTwo f)
  let s0Y := Bicategory.whiskerRightIso eps (J.obj Y)
  let sX0 := Bicategory.whiskerLeftIso (J.obj X) eps
  let w0Y := Bicategory.leftUnitor (J.obj Y)
  let wX0 := Bicategory.rightUnitor (J.obj X)
  let t0Y := J.mapIso (Bicategory.leftUnitor Y)
  let tX0 := J.mapIso (Bicategory.rightUnitor X)
  let q0Y := w0Y.hom ≫ t0Y.inv
  let qX0 := wX0.hom ≫ tX0.inv
  let base := s0Y.inv ⊗ₘ sX0.inv
  let suffix := q0Y ⊗ₘ qX0
  have h0Y : mu0Y.hom = s0Y.inv ≫ q0Y := by
    exact strictInvConjugationMu_leftUnit_factor C e Y
  have hX0 : muX0.hom = sX0.inv ≫ qX0 := by
    exact strictInvConjugationMu_rightUnit_factor C e X
  have hq0Y : IsEqualityMorphism q0Y := by
    apply isEqualityMorphism_comp
    · exact isEqHom_bicat_leftUnitor_hom C (J.obj Y)
    · apply isEqualityMorphism_isoInv
      exact isEqualityMorphism_map J (isEqHom_bicat_leftUnitor_hom C Y)
  have hqX0 : IsEqualityMorphism qX0 := by
    apply isEqualityMorphism_comp
    · exact isEqHom_bicat_rightUnitor_hom C (J.obj X)
    · apply isEqualityMorphism_isoInv
      exact isEqualityMorphism_map J (isEqHom_bicat_rightUnitor_hom C X)
  have hSuffix : IsEqualityMorphism suffix := isEqualityMorphism_tensor hq0Y hqX0
  have hFactor : mu0Y.hom ⊗ₘ muX0.hom = base ≫ suffix := by
    rw [h0Y, hX0]
    rw [MonoidalCategory.tensorHom_comp_tensorHom]
  exact (heq_of_eq hFactor).trans
    (heq_comp_right_of_isEqualityMorphism base hSuffix)

theorem strictInvConjugationMu_unitPairRight_heq
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a : C.Obj} {f : C.One a a}
    (e : (C.idOne a : C.One a a) ≌ f)
    (X Y : C.Two f f) :
    let J := Bicategory.EndConjugation.conjugationFunctor e.symm
    let eps := Bicategory.EndConjugation.conjugationEpsIso e.symm
    let muY0 := Bicategory.EndConjugation.conjugationMuIso
      e.symm Y (C.idTwo f)
    let mu0X := Bicategory.EndConjugation.conjugationMuIso
      e.symm (C.idTwo f) X
    HEq (muY0.hom ⊗ₘ mu0X.hom)
      (Bicategory.whiskerLeft (J.obj Y) eps.inv ⊗ₘ
        Bicategory.whiskerRight eps.inv (J.obj X)) := by
  dsimp only
  let J := Bicategory.EndConjugation.conjugationFunctor e.symm
  let _ : J.Monoidal :=
    Bicategory.EndConjugation.conjugationMonoidal e.symm
  let eps := Bicategory.EndConjugation.conjugationEpsIso e.symm
  let muY0 := Bicategory.EndConjugation.conjugationMuIso
    e.symm Y (C.idTwo f)
  let mu0X := Bicategory.EndConjugation.conjugationMuIso
    e.symm (C.idTwo f) X
  let sY0 := Bicategory.whiskerLeftIso (J.obj Y) eps
  let s0X := Bicategory.whiskerRightIso eps (J.obj X)
  let wY0 := Bicategory.rightUnitor (J.obj Y)
  let w0X := Bicategory.leftUnitor (J.obj X)
  let tY0 := J.mapIso (Bicategory.rightUnitor Y)
  let t0X := J.mapIso (Bicategory.leftUnitor X)
  let qY0 := wY0.hom ≫ tY0.inv
  let q0X := w0X.hom ≫ t0X.inv
  let base := sY0.inv ⊗ₘ s0X.inv
  let suffix := qY0 ⊗ₘ q0X
  have hY0 : muY0.hom = sY0.inv ≫ qY0 := by
    exact strictInvConjugationMu_rightUnit_factor C e Y
  have h0X : mu0X.hom = s0X.inv ≫ q0X := by
    exact strictInvConjugationMu_leftUnit_factor C e X
  have hqY0 : IsEqualityMorphism qY0 := by
    apply isEqualityMorphism_comp
    · exact isEqHom_bicat_rightUnitor_hom C (J.obj Y)
    · apply isEqualityMorphism_isoInv
      exact isEqualityMorphism_map J (isEqHom_bicat_rightUnitor_hom C Y)
  have hq0X : IsEqualityMorphism q0X := by
    apply isEqualityMorphism_comp
    · exact isEqHom_bicat_leftUnitor_hom C (J.obj X)
    · apply isEqualityMorphism_isoInv
      exact isEqualityMorphism_map J (isEqHom_bicat_leftUnitor_hom C X)
  have hSuffix : IsEqualityMorphism suffix := isEqualityMorphism_tensor hqY0 hq0X
  have hFactor : muY0.hom ⊗ₘ mu0X.hom = base ≫ suffix := by
    rw [hY0, h0X]
    rw [MonoidalCategory.tensorHom_comp_tensorHom]
  exact (heq_of_eq hFactor).trans
    (heq_comp_right_of_isEqualityMorphism base hSuffix)

theorem strictIdentityEnd_fourShuffle_heq
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a : C.Obj} {s t : C.Two (C.idOne a) (C.idOne a)}
    (k : C.Three s t)
    (X Y : C.Two (C.idOne a) (C.idOne a)) :
    HEq
      (C.compThreeOne
        (C.compThreeOne k (C.idThree Y))
        (C.compThreeOne (C.idThree X) k))
      (C.compThreeOne
        (C.compThreeOne (C.idThree Y) k)
        (C.compThreeOne k (C.idThree X))) := by
  let A := k
  let B := C.idThree Y
  let D := C.idThree X
  have hOuterLeft :=
    StrictThreeCategory.identityEnd_compThreeOne_comm_heq
      C a (C.compThreeOne A B) (C.compThreeOne D A)
  have hDA :=
    StrictThreeCategory.identityEnd_compThreeOne_comm_heq C a D A
  have hAB :=
    StrictThreeCategory.identityEnd_compThreeOne_comm_heq C a A B
  have hMiddle : HEq
      (C.compThreeOne (C.compThreeOne D A) (C.compThreeOne A B))
      (C.compThreeOne (C.compThreeOne A D) (C.compThreeOne B A)) := by
    exact strictCompThreeOne_congr C rfl rfl rfl
      (heq_of_eq (C.eckmannHilton_comm X s))
      (heq_of_eq (C.eckmannHilton_comm X t))
      (heq_of_eq (C.eckmannHilton_comm s Y))
      (heq_of_eq (C.eckmannHilton_comm t Y)) hDA hAB
  have hOuterRight :=
    StrictThreeCategory.identityEnd_compThreeOne_comm_heq
      C a (C.compThreeOne B A) (C.compThreeOne A D)
  exact hOuterLeft.trans (hMiddle.trans hOuterRight.symm)

theorem strictInvConjugationMu_unitExchange_heq
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a : C.Obj} {f : C.One a a}
    (e : (C.idOne a : C.One a a) ≌ f)
    (X Y : C.Two f f) :
    let mu0Y := Bicategory.EndConjugation.conjugationMuIso
      e.symm (C.idTwo f) Y
    let muX0 := Bicategory.EndConjugation.conjugationMuIso
      e.symm X (C.idTwo f)
    let muY0 := Bicategory.EndConjugation.conjugationMuIso
      e.symm Y (C.idTwo f)
    let mu0X := Bicategory.EndConjugation.conjugationMuIso
      e.symm (C.idTwo f) X
    HEq (mu0Y.hom ⊗ₘ muX0.hom) (muY0.hom ⊗ₘ mu0X.hom) := by
  dsimp only
  let J := Bicategory.EndConjugation.conjugationFunctor e.symm
  let eps := Bicategory.EndConjugation.conjugationEpsIso e.symm
  let mu0Y := Bicategory.EndConjugation.conjugationMuIso
    e.symm (C.idTwo f) Y
  let muX0 := Bicategory.EndConjugation.conjugationMuIso
    e.symm X (C.idTwo f)
  let muY0 := Bicategory.EndConjugation.conjugationMuIso
    e.symm Y (C.idTwo f)
  let mu0X := Bicategory.EndConjugation.conjugationMuIso
    e.symm (C.idTwo f) X
  let baseL := Bicategory.whiskerRight eps.inv (J.obj Y) ⊗ₘ
    Bicategory.whiskerLeft (J.obj X) eps.inv
  let baseR := Bicategory.whiskerLeft (J.obj Y) eps.inv ⊗ₘ
    Bicategory.whiskerRight eps.inv (J.obj X)
  have hL : HEq (mu0Y.hom ⊗ₘ muX0.hom) baseL :=
    strictInvConjugationMu_unitPairLeft_heq C e X Y
  have hR : HEq (muY0.hom ⊗ₘ mu0X.hom) baseR :=
    strictInvConjugationMu_unitPairRight_heq C e X Y
  have hBase : HEq baseL baseR := by
    dsimp only [baseL, baseR]
    rw [StrictThreeCategory.identityEnd_tensorHom_eq_compThreeOne C a,
      StrictThreeCategory.identityEnd_tensorHom_eq_compThreeOne C a]
    dsimp only [Bicategory.whiskerLeft, Bicategory.whiskerRight,
      StrictThreeCategory.homBicategory]
    exact strictIdentityEnd_fourShuffle_heq C eps.inv
      (J.obj X) (J.obj Y)
  exact hL.trans (hBase.trans hR.symm)

theorem strictInvConjugationMuCounit_tensor_heq
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a : C.Obj} {f : C.One a a}
    (e : (C.idOne a : C.One a a) ≌ f)
    (X₁ Y₁ X₂ Y₂ : C.Two f f) :
    let c₁ := invConjugationMuCounit e X₁ Y₁
    let c₂ := invConjugationMuCounit e X₂ Y₂
    let mu₁ := Bicategory.EndConjugation.conjugationMuIso e.symm X₁ Y₁
    let mu₂ := Bicategory.EndConjugation.conjugationMuIso e.symm X₂ Y₂
    HEq (c₁ ⊗ₘ c₂) (mu₁.hom ⊗ₘ mu₂.hom) := by
  dsimp only
  let enter₁ := invConjugationMuEnter e X₁ Y₁
  let enter₂ := invConjugationMuEnter e X₂ Y₂
  let c₁ := invConjugationMuCounit e X₁ Y₁
  let c₂ := invConjugationMuCounit e X₂ Y₂
  let exit₁ := invConjugationMuExit e X₁ Y₁
  let exit₂ := invConjugationMuExit e X₂ Y₂
  let mu₁ := Bicategory.EndConjugation.conjugationMuIso e.symm X₁ Y₁
  let mu₂ := Bicategory.EndConjugation.conjugationMuIso e.symm X₂ Y₂
  let pre := enter₁ ⊗ₘ enter₂
  let mid := c₁ ⊗ₘ c₂
  let post := exit₁ ⊗ₘ exit₂
  have hEnter₁ : IsEqualityMorphism enter₁ := by
    change IsEqualityMorphism (mapConjugationSourceEnter e.symm X₁ Y₁)
    exact mapConjugationSourceEnter_isEqHom C e.symm X₁ Y₁
  have hEnter₂ : IsEqualityMorphism enter₂ := by
    change IsEqualityMorphism (mapConjugationSourceEnter e.symm X₂ Y₂)
    exact mapConjugationSourceEnter_isEqHom C e.symm X₂ Y₂
  have hExit₁ : IsEqualityMorphism exit₁ := by
    change IsEqualityMorphism (mapConjugationSourceExit e.symm X₁ Y₁)
    exact mapConjugationSourceExit_isEqHom C e.symm X₁ Y₁
  have hExit₂ : IsEqualityMorphism exit₂ := by
    change IsEqualityMorphism (mapConjugationSourceExit e.symm X₂ Y₂)
    exact mapConjugationSourceExit_isEqHom C e.symm X₂ Y₂
  have hPre : IsEqualityMorphism pre := isEqualityMorphism_tensor hEnter₁ hEnter₂
  have hPost : IsEqualityMorphism post := isEqualityMorphism_tensor hExit₁ hExit₂
  have hMu₁ := invConjugationMuIso_hom_three e X₁ Y₁
  have hMu₂ := invConjugationMuIso_hom_three e X₂ Y₂
  have hFactor : mu₁.hom ⊗ₘ mu₂.hom = pre ≫ (mid ≫ post) := by
    set_option backward.isDefEq.respectTransparency false in
    set_option backward.isDefEq.respectTransparency.types false in
      rw [hMu₁, hMu₂]
      rw [MonoidalCategory.tensorHom_comp_tensorHom]
      rw [MonoidalCategory.tensorHom_comp_tensorHom]
  exact (heq_comp_cancel_of_isEqualityMorphism_early
    pre mid post (mu₁.hom ⊗ₘ mu₂.hom) hPre hPost).1
      (heq_of_eq hFactor.symm)

theorem strictSquareCounitCore_heq
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a : C.Obj} {f : C.One a a}
    (e : (C.idOne a : C.One a a) ≌ f)
    (X Y : C.Two f f) :
    let T := StrictThreeCategory.AsTricategory C
    let aT : T := a
    let I : aT ⟶ aT := 𝟙 aT
    let H := TricategoryStruct.comp' (B := T)
      (a := aT) (b := aT) (c := aT)
    let unit := (Bicategory.Equivalence.appEquiv
      (TricategoryData.leftUnitor (B := T) (a := aT) (b := aT)) I).symm
    let p : (aT ⟶ aT) × (aT ⟶ aT) := (f, f)
    let pI : (aT ⟶ aT) × (aT ⟶ aT) := (I, I)
    let rp : p ⟶ pI := (e.inv, e.inv)
    let lp : pI ⟶ p := (e.hom, e.hom)
    let c : rp ≫ lp ⟶ 𝟙 p := (e.counit.hom, e.counit.hom)
    let U := H.map ((C.idTwo f, X) : p ⟶ p)
    let V := H.map ((Y, C.idTwo f) : p ⟶ p)
    let l := unit.hom ≫ H.map ((e.hom, e.hom) : pI ⟶ p)
    let r := H.map ((e.inv, e.inv) : p ⟶ pI) ≫ unit.inv
    let core := H.map₂ c
    HEq (Bicategory.whiskerLeft l
        (Bicategory.whiskerLeft U
          (Bicategory.whiskerRight core (V ≫ r))))
      (Bicategory.whiskerLeft l
        (Bicategory.whiskerLeft V
          (Bicategory.whiskerRight core (U ≫ r)))) := by
  dsimp only
  let T := StrictThreeCategory.AsTricategory C
  let aT : T := a
  let I : C.One a a := C.idOne a
  let H : ((C.One a a) × (C.One a a)) ⥤ᵖ (C.One a a) :=
    StrictThreeCategory.compPseudofunctor C
  let unit : (C.idOne a : C.One a a) ≌ C.compOne (C.idOne a) (C.idOne a) :=
    (Bicategory.Equivalence.appEquiv
    (TricategoryData.leftUnitor (B := T) (a := aT) (b := aT)) I).symm
  let p : (C.One a a) × (C.One a a) := (f, f)
  let pI : (C.One a a) × (C.One a a) := (I, I)
  let rp : p ⟶ pI := (e.inv, e.inv)
  let lp : pI ⟶ p := (e.hom, e.hom)
  let c : rp ≫ lp ⟶ 𝟙 p := (e.counit.hom, e.counit.hom)
  let U := H.map ((C.idTwo f, X) : p ⟶ p)
  let V := H.map ((Y, C.idTwo f) : p ⟶ p)
  let l := unit.hom ≫ H.map lp
  let r := H.map rp ≫ unit.inv
  let core := H.map₂ c
  let left := Bicategory.whiskerLeft l
    (Bicategory.whiskerLeft U
      (Bicategory.whiskerRight core (V ≫ r)))
  let right := Bicategory.whiskerLeft l
    (Bicategory.whiskerLeft V
      (Bicategory.whiskerRight core (U ≫ r)))
  let c0Y := invConjugationMuCounit e (C.idTwo f) (Y)
  let cX0 := invConjugationMuCounit e (X) (C.idTwo f)
  let cY0 := invConjugationMuCounit e (Y) (C.idTwo f)
  let c0X := invConjugationMuCounit e (C.idTwo f) (X)
  let wrap : C.Two (H.obj pI) (H.obj pI) ⥤ C.Two I I :=
    Bicategory.postcomp (H.obj pI) unit.inv ⋙ Bicategory.precomp I unit.hom
  have hLeft : HEq left (C.compThreeZero c0Y cX0) := by
    let wrapped := C.compThreeOne (C.idThree unit.hom)
      (C.compThreeOne (C.compThreeZero c0Y cX0)
        (C.idThree unit.inv))
    have hUnit0 := strictIdentityEndLUnitTransport_heq C
      (C.oneIdLeft (C.idOne (a)))
      (C.compThreeZero c0Y cX0)
    have hUnit : HEq wrapped (C.compThreeZero c0Y cX0) := by
      exact hUnit0
    have hGrid : HEq left wrapped := by
      let ep := strictSquareProductEquivalence C e
      let u : p ⟶ p := (C.idTwo f, X)
      let v : p ⟶ p := (Y, C.idTwo f)
      let dom := mapConjugationUnitDomainIso H ep.symm u v
      let cod := mapConjugationUnitCodomainIso H ep.symm u v
      have hDomHom : IsEqualityMorphism dom.hom := by
        dsimp only [dom, mapConjugationUnitDomainIso]
        simp only [Iso.trans_hom,
          Bicategory.whiskerLeftIso_hom,
          Bicategory.whiskerRightIso_hom]
        apply isEqualityMorphism_comp
        · exact strictCompMapComp_hom_isEqHom C _ _
        · apply isEqHom_whiskerLeft_bicat C _
          apply isEqualityMorphism_comp
          · exact strictCompMapComp_hom_isEqHom C _ _
          · apply isEqHom_whiskerLeft_bicat C _
            apply isEqualityMorphism_comp
            · exact strictCompMapComp_hom_isEqHom C _ _
            · apply isEqualityMorphism_comp
              · exact isEqHom_whiskerRight_bicat C _
                  (strictCompMapComp_hom_isEqHom C _ _)
              · exact isEqHom_whiskerLeft_bicat C _
                  (strictCompMapComp_hom_isEqHom C _ _)
      have hCodHom : IsEqualityMorphism cod.hom := by
        dsimp only [cod, mapConjugationUnitCodomainIso]
        simp only [Iso.trans_hom,
          Bicategory.whiskerLeftIso_hom,
          Bicategory.whiskerRightIso_hom]
        apply isEqualityMorphism_comp
        · exact strictCompMapComp_hom_isEqHom C _ _
        · apply isEqHom_whiskerLeft_bicat C _
          apply isEqualityMorphism_comp
          · exact strictCompMapComp_hom_isEqHom C _ _
          · apply isEqHom_whiskerLeft_bicat C _
            apply isEqualityMorphism_comp
            · exact strictCompMapComp_hom_isEqHom C _ _
            · apply isEqualityMorphism_comp
              · exact isEqHom_whiskerRight_bicat C _
                  (strictCompMapId_hom_isEqHom C _)
              · exact isEqHom_whiskerLeft_bicat C _
                  (strictCompMapComp_hom_isEqHom C _ _)
      let mapped := H.map₂ (mapConjugationSourceUnit ep.symm u v)
      let target := mapConjugationTargetUnit H ep.symm u v
      let s := unit.hom ◁ (dom.inv ▷ unit.inv)
      let m := unit.hom ◁ (mapped ▷ unit.inv)
      let t := unit.hom ◁ (cod.hom ▷ unit.inv)
      let z := unit.hom ◁ (target ▷ unit.inv)
      have hMap : dom.inv ≫ (mapped ≫ cod.hom) = target :=
        mapConjugationMuIso_core_counit H ep.symm u v
      have hLift0 : wrap.map (dom.inv ≫ (mapped ≫ cod.hom)) = wrap.map target :=
        congrArg (fun q => wrap.map q) hMap
      have hLift : s ≫ (m ≫ t) = z := by
        change wrap.map dom.inv ≫ (wrap.map mapped ≫ wrap.map cod.hom) = wrap.map target
        simpa only [Functor.map_comp] using hLift0
      have hS : IsEqualityMorphism s := by
        exact isEqHom_whiskerLeft_bicat C unit.hom
          (isEqHom_whiskerRight_bicat C unit.inv
            (isEqualityMorphism_isoInv hDomHom))
      have hT : IsEqualityMorphism t := by
        exact isEqHom_whiskerLeft_bicat C unit.hom
          (isEqHom_whiskerRight_bicat C unit.inv hCodHom)
      have hMappedTarget : HEq m z :=
        (heq_comp_cancel_of_isEqualityMorphism_early s m t z hS hT).1
          (heq_of_eq hLift)
      have hMW : HEq m wrapped := by
        dsimp only [m, mapped, wrapped, ep, u, v,
          mapConjugationSourceUnit]
        unfold strictSquareProductEquivalence
        dsimp only [_root_.id,
          Bicategory.Adjunction.toEquivalence, asIso]
        simp only [Bicategory.Equivalence.symm_hom,
          Bicategory.Equivalence.symm_inv,
          Bicategory.Equivalence.symm_unit,
          Iso.symm_inv]
        dsimp only [H, TricategoryStruct.comp',
          StrictThreeCategory.structTricategoryStruct,
          StrictThreeCategory.compPseudofunctor,
          Bicategory.whiskerLeft, Bicategory.whiskerRight,
          StrictThreeCategory.homBicategory]
        dsimp only [Bicategory.Adjunction.prodAdj]
        rfl
      let tail := H.map v ≫ H.map rp
      let pre0 := H.map lp ◁ H.map u ◁
        ((H.mapComp rp lp).inv ▷ tail)
      let mid0 := H.map lp ◁ H.map u ◁
        (H.map₂ c ▷ tail)
      let post0 := H.map lp ◁ H.map u ◁
        ((H.mapId p).hom ▷ tail)
      let pre := unit.hom ◁ (pre0 ▷ unit.inv)
      let mid := unit.hom ◁ (mid0 ▷ unit.inv)
      let post := unit.hom ◁ (post0 ▷ unit.inv)
      have hPre : IsEqualityMorphism pre := by
        exact isEqHom_whiskerLeft_bicat C unit.hom
          (isEqHom_whiskerRight_bicat C unit.inv
            (isEqHom_whiskerLeft_bicat C (H.map ep.hom)
              (isEqHom_whiskerLeft_bicat C (H.map u)
                (isEqHom_whiskerRight_bicat C tail
                  (strictCompMapComp_inv_isEqHom C _ _)))))
      have hPost : IsEqualityMorphism post := by
        exact isEqHom_whiskerLeft_bicat C unit.hom
          (isEqHom_whiskerRight_bicat C unit.inv
            (isEqHom_whiskerLeft_bicat C (H.map ep.hom)
              (isEqHom_whiskerLeft_bicat C (H.map u)
                (isEqHom_whiskerRight_bicat C tail
                  (strictCompMapId_hom_isEqHom C p)))))
      have hTarget : target = pre0 ≫ (mid0 ≫ post0) := by
        dsimp only [target, pre0, mid0, post0, tail,
          mapConjugationTargetUnit]
        dsimp only [ep]
        unfold strictSquareProductEquivalence
        dsimp only [_root_.id,
          Bicategory.Adjunction.toEquivalence, asIso]
        dsimp only [Bicategory.Adjunction.prodAdj,
          Bicategory.Equivalence.adj, lp, rp, c]
        dsimp only [p]
        simp only [Bicategory.Equivalence.symm_hom,
          Bicategory.Equivalence.symm_inv,
          Bicategory.Equivalence.symm_unit, Iso.symm_inv]
        simp only [Bicategory.comp_whiskerRight,
          Bicategory.whiskerLeft_comp, Category.assoc]
      have hZFactor : z = pre ≫ (mid ≫ post) := by
        change wrap.map target = wrap.map pre0 ≫ (wrap.map mid0 ≫ wrap.map post0)
        exact (congrArg wrap.map hTarget).trans (map_three_comp wrap pre0 mid0 post0)
      have hMidZ : HEq mid z :=
        (heq_comp_cancel_of_isEqualityMorphism_early pre mid post z hPre hPost).1
          (heq_of_eq hZFactor.symm)
      have hZMid : HEq z mid := hMidZ.symm
      have hMidLeft : HEq mid left := by
        dsimp only [mid, mid0, tail, left, l, r, core, U, V, u, v]
        exact strictContextMiddle_heq C unit.hom (H.map lp) U core
          V (H.map rp) unit.inv
      exact (hZMid.trans hMidLeft).symm.trans
        (hMappedTarget.symm.trans hMW)
    exact hGrid.trans hUnit
  have hRight : HEq right (C.compThreeZero cY0 c0X) := by
    let wrapped := C.compThreeOne (C.idThree unit.hom)
      (C.compThreeOne (C.compThreeZero cY0 c0X)
        (C.idThree unit.inv))
    have hUnit0 := strictIdentityEndLUnitTransport_heq C
      (C.oneIdLeft (C.idOne (a)))
      (C.compThreeZero cY0 c0X)
    have hUnit : HEq wrapped (C.compThreeZero cY0 c0X) := by
      exact hUnit0
    have hGrid : HEq right wrapped := by
      let ep := strictSquareProductEquivalence C e
      let u : p ⟶ p := (Y, C.idTwo f)
      let v : p ⟶ p := (C.idTwo f, X)
      let dom := mapConjugationUnitDomainIso H ep.symm u v
      let cod := mapConjugationUnitCodomainIso H ep.symm u v
      have hDomHom : IsEqualityMorphism dom.hom := by
        dsimp only [dom, mapConjugationUnitDomainIso]
        simp only [Iso.trans_hom,
          Bicategory.whiskerLeftIso_hom,
          Bicategory.whiskerRightIso_hom]
        apply isEqualityMorphism_comp
        · exact strictCompMapComp_hom_isEqHom C _ _
        · apply isEqHom_whiskerLeft_bicat C _
          apply isEqualityMorphism_comp
          · exact strictCompMapComp_hom_isEqHom C _ _
          · apply isEqHom_whiskerLeft_bicat C _
            apply isEqualityMorphism_comp
            · exact strictCompMapComp_hom_isEqHom C _ _
            · apply isEqualityMorphism_comp
              · exact isEqHom_whiskerRight_bicat C _
                  (strictCompMapComp_hom_isEqHom C _ _)
              · exact isEqHom_whiskerLeft_bicat C _
                  (strictCompMapComp_hom_isEqHom C _ _)
      have hCodHom : IsEqualityMorphism cod.hom := by
        dsimp only [cod, mapConjugationUnitCodomainIso]
        simp only [Iso.trans_hom,
          Bicategory.whiskerLeftIso_hom,
          Bicategory.whiskerRightIso_hom]
        apply isEqualityMorphism_comp
        · exact strictCompMapComp_hom_isEqHom C _ _
        · apply isEqHom_whiskerLeft_bicat C _
          apply isEqualityMorphism_comp
          · exact strictCompMapComp_hom_isEqHom C _ _
          · apply isEqHom_whiskerLeft_bicat C _
            apply isEqualityMorphism_comp
            · exact strictCompMapComp_hom_isEqHom C _ _
            · apply isEqualityMorphism_comp
              · exact isEqHom_whiskerRight_bicat C _
                  (strictCompMapId_hom_isEqHom C _)
              · exact isEqHom_whiskerLeft_bicat C _
                  (strictCompMapComp_hom_isEqHom C _ _)
      let mapped := H.map₂ (mapConjugationSourceUnit ep.symm u v)
      let target := mapConjugationTargetUnit H ep.symm u v
      let s := unit.hom ◁ (dom.inv ▷ unit.inv)
      let m := unit.hom ◁ (mapped ▷ unit.inv)
      let t := unit.hom ◁ (cod.hom ▷ unit.inv)
      let z := unit.hom ◁ (target ▷ unit.inv)
      have hMap : dom.inv ≫ (mapped ≫ cod.hom) = target :=
        mapConjugationMuIso_core_counit H ep.symm u v
      have hLift0 : wrap.map (dom.inv ≫ (mapped ≫ cod.hom)) = wrap.map target :=
        congrArg (fun q => wrap.map q) hMap
      have hLift : s ≫ (m ≫ t) = z := by
        change wrap.map dom.inv ≫ (wrap.map mapped ≫ wrap.map cod.hom) = wrap.map target
        simpa only [Functor.map_comp] using hLift0
      have hS : IsEqualityMorphism s := by
        exact isEqHom_whiskerLeft_bicat C unit.hom
          (isEqHom_whiskerRight_bicat C unit.inv
            (isEqualityMorphism_isoInv hDomHom))
      have hT : IsEqualityMorphism t := by
        exact isEqHom_whiskerLeft_bicat C unit.hom
          (isEqHom_whiskerRight_bicat C unit.inv hCodHom)
      have hMappedTarget : HEq m z :=
        (heq_comp_cancel_of_isEqualityMorphism_early s m t z hS hT).1
          (heq_of_eq hLift)
      have hMW : HEq m wrapped := by
        dsimp only [m, mapped, wrapped, ep, u, v,
          mapConjugationSourceUnit]
        unfold strictSquareProductEquivalence
        dsimp only [_root_.id,
          Bicategory.Adjunction.toEquivalence, asIso]
        simp only [Bicategory.Equivalence.symm_hom,
          Bicategory.Equivalence.symm_inv,
          Bicategory.Equivalence.symm_unit,
          Iso.symm_inv]
        dsimp only [H, TricategoryStruct.comp',
          StrictThreeCategory.structTricategoryStruct,
          StrictThreeCategory.compPseudofunctor,
          Bicategory.whiskerLeft, Bicategory.whiskerRight,
          StrictThreeCategory.homBicategory]
        dsimp only [Bicategory.Adjunction.prodAdj]
        rfl
      let tail := H.map v ≫ H.map rp
      let pre0 := H.map lp ◁ H.map u ◁
        ((H.mapComp rp lp).inv ▷ tail)
      let mid0 := H.map lp ◁ H.map u ◁
        (H.map₂ c ▷ tail)
      let post0 := H.map lp ◁ H.map u ◁
        ((H.mapId p).hom ▷ tail)
      let pre := unit.hom ◁ (pre0 ▷ unit.inv)
      let mid := unit.hom ◁ (mid0 ▷ unit.inv)
      let post := unit.hom ◁ (post0 ▷ unit.inv)
      have hPre : IsEqualityMorphism pre := by
        exact isEqHom_whiskerLeft_bicat C unit.hom
          (isEqHom_whiskerRight_bicat C unit.inv
            (isEqHom_whiskerLeft_bicat C (H.map ep.hom)
              (isEqHom_whiskerLeft_bicat C (H.map u)
                (isEqHom_whiskerRight_bicat C tail
                  (strictCompMapComp_inv_isEqHom C _ _)))))
      have hPost : IsEqualityMorphism post := by
        exact isEqHom_whiskerLeft_bicat C unit.hom
          (isEqHom_whiskerRight_bicat C unit.inv
            (isEqHom_whiskerLeft_bicat C (H.map ep.hom)
              (isEqHom_whiskerLeft_bicat C (H.map u)
                (isEqHom_whiskerRight_bicat C tail
                  (strictCompMapId_hom_isEqHom C p)))))
      have hTarget : target = pre0 ≫ (mid0 ≫ post0) := by
        dsimp only [target, pre0, mid0, post0, tail,
          mapConjugationTargetUnit]
        dsimp only [ep]
        unfold strictSquareProductEquivalence
        dsimp only [_root_.id,
          Bicategory.Adjunction.toEquivalence, asIso]
        dsimp only [Bicategory.Adjunction.prodAdj,
          Bicategory.Equivalence.adj, lp, rp, c]
        dsimp only [p]
        simp only [Bicategory.Equivalence.symm_hom,
          Bicategory.Equivalence.symm_inv,
          Bicategory.Equivalence.symm_unit, Iso.symm_inv]
        simp only [Bicategory.comp_whiskerRight,
          Bicategory.whiskerLeft_comp, Category.assoc]
      have hZFactor : z = pre ≫ (mid ≫ post) := by
        change wrap.map target = wrap.map pre0 ≫ (wrap.map mid0 ≫ wrap.map post0)
        exact (congrArg wrap.map hTarget).trans (map_three_comp wrap pre0 mid0 post0)
      have hMidZ : HEq mid z :=
        (heq_comp_cancel_of_isEqualityMorphism_early pre mid post z hPre hPost).1
          (heq_of_eq hZFactor.symm)
      have hZMid : HEq z mid := hMidZ.symm
      have hMidRight : HEq mid right := by
        dsimp only [mid, mid0, tail, right, l, r, core, U, V, u, v]
        exact strictContextMiddle_heq C unit.hom (H.map lp) V core
          U (H.map rp) unit.inv
      exact (hZMid.trans hMidRight).symm.trans
        (hMappedTarget.symm.trans hMW)
    exact hGrid.trans hUnit
  have hCrossLeft :=
    StrictThreeCategory.identityEnd_compThreeZero_heq_compThreeOne
      C (a) c0Y cX0
  have hCrossRight :=
    StrictThreeCategory.identityEnd_compThreeZero_heq_compThreeOne
      C (a) cY0 c0X
  have hPair : HEq (C.compThreeOne c0Y cX0)
      (C.compThreeOne cY0 c0X) := by
    let mu0Y := Bicategory.EndConjugation.conjugationMuIso
      e.symm (C.idTwo f) (Y)
    let muX0 := Bicategory.EndConjugation.conjugationMuIso
      e.symm (X) (C.idTwo f)
    let muY0 := Bicategory.EndConjugation.conjugationMuIso
      e.symm (Y) (C.idTwo f)
    let mu0X := Bicategory.EndConjugation.conjugationMuIso
      e.symm (C.idTwo f) (X)
    have hLeftTensor := strictInvConjugationMuCounit_tensor_heq C e
      (C.idTwo f) (Y) (X) (C.idTwo f)
    have hRightTensor := strictInvConjugationMuCounit_tensor_heq C e
      (Y) (C.idTwo f) (C.idTwo f) (X)
    have hExchange := strictInvConjugationMu_unitExchange_heq C e
      (X) (Y)
    have hLeftComp : c0Y ⊗ₘ cX0 = C.compThreeOne c0Y cX0 :=
      strictEndMonoidal_tensorHom_eq_compThreeOne C c0Y cX0
    have hRightComp : cY0 ⊗ₘ c0X = C.compThreeOne cY0 c0X :=
      strictEndMonoidal_tensorHom_eq_compThreeOne C cY0 c0X
    exact (heq_of_eq hLeftComp.symm).trans
      (hLeftTensor.trans
        (hExchange.trans
          (hRightTensor.symm.trans (heq_of_eq hRightComp))))
  change HEq left right
  exact hLeft.trans (hCrossLeft.trans
    (hPair.trans (hCrossRight.symm.trans hRight.symm)))

theorem strictSquareCounitContext_heq
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a : C.Obj} {f : C.One a a}
    (e : (C.idOne a : C.One a a) ≌ f)
    (X Y : C.Two f f) :
    let square := strictSquareEquivalence C e
    let T := StrictThreeCategory.AsTricategory C
    let aT : T := a
    let H := TricategoryStruct.comp' (B := T)
      (a := aT) (b := aT) (c := aT)
    let p : (aT ⟶ aT) × (aT ⟶ aT) := (f, f)
    let U := H.map ((C.idTwo f, X) : p ⟶ p)
    let V := H.map ((Y, C.idTwo f) : p ⟶ p)
    HEq (invConjugationMuCounit square U V)
      (invConjugationMuCounit square V U) := by
  dsimp only
  let T := StrictThreeCategory.AsTricategory C
  let aT : T := a
  let H : ((C.One a a) × (C.One a a)) ⥤ᵖ (C.One a a) :=
    StrictThreeCategory.compPseudofunctor C
  let square := strictSquareEquivalence C e
  let p : (C.One a a) × (C.One a a) := (f, f)
  let U := H.map ((C.idTwo f, X) : p ⟶ p)
  let V := H.map ((Y, C.idTwo f) : p ⟶ p)
  let I : C.One a a := C.idOne a
  let unit : (C.idOne a : C.One a a) ≌ C.compOne (C.idOne a) (C.idOne a) :=
    (Bicategory.Equivalence.appEquiv
    (TricategoryData.leftUnitor (B := T) (a := aT) (b := aT)) I).symm
  let tensor := strictSquareTensorEquivalence C e
  let ep := strictSquareProductEquivalence C e
  let pI : (C.One a a) × (C.One a a) := (I, I)
  let rp : p ⟶ pI := ep.inv
  let lp : pI ⟶ p := ep.hom
  let c : rp ≫ lp ⟶ 𝟙 p := ep.counit.hom
  let l := unit.hom ≫ H.map lp
  let r := H.map rp ≫ unit.inv
  let core := H.map₂ c
  let first := transViaAdjunctionCounitFirst unit tensor
  let comp := (H.mapComp rp lp).inv
  let ident := (H.mapId p).hom
  let tailUV := V ≫ r
  let tailVU := U ≫ r
  let preUV := (l ◁ U ◁ (first ▷ tailUV)) ≫
    (l ◁ U ◁ (comp ▷ tailUV))
  let preVU := (l ◁ V ◁ (first ▷ tailVU)) ≫
    (l ◁ V ◁ (comp ▷ tailVU))
  let midUV := l ◁ U ◁ (core ▷ tailUV)
  let midVU := l ◁ V ◁ (core ▷ tailVU)
  let postUV := l ◁ U ◁ (ident ▷ tailUV)
  let postVU := l ◁ V ◁ (ident ▷ tailVU)
  let fullUV := invConjugationMuCounit square U V
  let fullVU := invConjugationMuCounit square V U
  let contextUV : C.Two (H.obj p) (H.obj p) ⥤ C.Two I I :=
    Bicategory.postcomp (H.obj p) tailUV ⋙ Bicategory.precomp I U ⋙ Bicategory.precomp I l
  let contextVU : C.Two (H.obj p) (H.obj p) ⥤ C.Two I I :=
    Bicategory.postcomp (H.obj p) tailVU ⋙ Bicategory.precomp I V ⋙ Bicategory.precomp I l
  let counit : (r ≫ l) ⟶ 𝟙 (H.obj p) := square.counit.hom
  let tensorCounit : (H.map rp ≫ H.map lp) ⟶ 𝟙 (H.obj p) := tensor.counit.hom
  have hSquareCounit : counit = first ≫ tensorCounit :=
    strictSquareEquivalence_counit_hom_two C e
  have hTensorCounit : tensorCounit = comp ≫ (core ≫ ident) :=
    strictSquareTensorEquivalence_counit_hom C e
  have hCounit : counit = first ≫ (comp ≫ (core ≫ ident)) :=
    hSquareCounit.trans
      (congrArg (fun q : (H.map rp ≫ H.map lp) ⟶ 𝟙 (H.obj p) => first ≫ q) hTensorCounit)
  have hFirst : IsEqualityMorphism first := by
    dsimp only [first, unit, I, tensor]
    exact strictLUnitCompositeCounitFirst_isEqHom C _
  have hComp : IsEqualityMorphism comp := by
    dsimp only [comp]
    exact strictCompMapComp_inv_isEqHom C _ _
  have hIdent : IsEqualityMorphism ident := by
    dsimp only [ident]
    exact strictCompMapId_hom_isEqHom C p
  have hPreUV : IsEqualityMorphism preUV := by
    apply isEqualityMorphism_comp
    · exact isEqHom_whiskerLeft_bicat C l
        (isEqHom_whiskerLeft_bicat C U
          (isEqHom_whiskerRight_bicat C tailUV hFirst))
    · exact isEqHom_whiskerLeft_bicat C l
        (isEqHom_whiskerLeft_bicat C U
          (isEqHom_whiskerRight_bicat C tailUV hComp))
  have hPreVU : IsEqualityMorphism preVU := by
    apply isEqualityMorphism_comp
    · exact isEqHom_whiskerLeft_bicat C l
        (isEqHom_whiskerLeft_bicat C V
          (isEqHom_whiskerRight_bicat C tailVU hFirst))
    · exact isEqHom_whiskerLeft_bicat C l
        (isEqHom_whiskerLeft_bicat C V
          (isEqHom_whiskerRight_bicat C tailVU hComp))
  have hPostUV : IsEqualityMorphism postUV := by
    exact isEqHom_whiskerLeft_bicat C l
      (isEqHom_whiskerLeft_bicat C U
        (isEqHom_whiskerRight_bicat C tailUV hIdent))
  have hPostVU : IsEqualityMorphism postVU := by
    exact isEqHom_whiskerLeft_bicat C l
      (isEqHom_whiskerLeft_bicat C V
        (isEqHom_whiskerRight_bicat C tailVU hIdent))
  have hFactorUV : fullUV = preUV ≫ (midUV ≫ postUV) := by
    change contextUV.map counit = (contextUV.map first ≫ contextUV.map comp) ≫
      (contextUV.map core ≫ contextUV.map ident)
    exact (congrArg contextUV.map hCounit).trans (map_four_comp contextUV first comp core ident)
  have hFactorVU : fullVU = preVU ≫ (midVU ≫ postVU) := by
    change contextVU.map counit = (contextVU.map first ≫ contextVU.map comp) ≫
      (contextVU.map core ≫ contextVU.map ident)
    exact (congrArg contextVU.map hCounit).trans (map_four_comp contextVU first comp core ident)
  have hStripUV : HEq fullUV midUV :=
    (heq_of_eq hFactorUV).trans
      ((heq_comp_cancel_of_isEqualityMorphism_early
        preUV midUV postUV midUV hPreUV hPostUV).2 HEq.rfl)
  have hStripVU : HEq fullVU midVU :=
    (heq_of_eq hFactorVU).trans
      ((heq_comp_cancel_of_isEqualityMorphism_early
        preVU midVU postVU midVU hPreVU hPostVU).2 HEq.rfl)
  have hCore : HEq midUV midVU := by
    dsimp only [midUV, midVU, tailUV, tailVU, l, r, core, unit,
      tensor, ep, pI, rp, lp, c, I]
    exact strictSquareCounitCore_heq C e X Y
  change HEq fullUV fullVU
  exact hStripUV.trans (hCore.trans hStripVU.symm)

/-- The two complete square tensorators exchange. Both e caps remain the
original chosen ones through the product and mapped adjunctions. -/
theorem strictSquareConjugationMu_heq
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a : C.Obj} {f : C.One a a}
    (e : (C.idOne a : C.One a a) ≌ f) (X Y : C.Two f f) :
    let square := strictSquareEquivalence C e
    let U := C.compTwoZero (C.idTwo f) X
    let V := C.compTwoZero Y (C.idTwo f)
    HEq (conjugationMuIso square.symm U V).hom
      (conjugationMuIso square.symm V U).hom := by
  dsimp only
  let square := strictSquareEquivalence C e
  let U := C.compTwoZero (C.idTwo f) X
  let V := C.compTwoZero Y (C.idTwo f)
  let enterUV := invConjugationMuEnter square U V
  let enterVU := invConjugationMuEnter square V U
  let cUV := invConjugationMuCounit square U V
  let cVU := invConjugationMuCounit square V U
  let exitUV := invConjugationMuExit square U V
  let exitVU := invConjugationMuExit square V U
  let muUV := conjugationMuIso square.symm U V
  let muVU := conjugationMuIso square.symm V U
  have hEnterUV : IsEqualityMorphism enterUV := by
    change IsEqualityMorphism (mapConjugationSourceEnter square.symm U V)
    exact mapConjugationSourceEnter_isEqHom C square.symm U V
  have hEnterVU : IsEqualityMorphism enterVU := by
    change IsEqualityMorphism (mapConjugationSourceEnter square.symm V U)
    exact mapConjugationSourceEnter_isEqHom C square.symm V U
  have hExitUV : IsEqualityMorphism exitUV := by
    change IsEqualityMorphism (mapConjugationSourceExit square.symm U V)
    exact mapConjugationSourceExit_isEqHom C square.symm U V
  have hExitVU : IsEqualityMorphism exitVU := by
    change IsEqualityMorphism (mapConjugationSourceExit square.symm V U)
    exact mapConjugationSourceExit_isEqHom C square.symm V U
  have hFactorUV : muUV.hom = enterUV ≫ (cUV ≫ exitUV) :=
    invConjugationMuIso_hom_three square U V
  have hFactorVU : muVU.hom = enterVU ≫ (cVU ≫ exitVU) :=
    invConjugationMuIso_hom_three square V U
  have hLeft : HEq muUV.hom cUV :=
    (heq_of_eq hFactorUV).trans
      ((heq_comp_cancel_of_isEqualityMorphism_early enterUV cUV exitUV cUV
        hEnterUV hExitUV).2 HEq.rfl)
  have hRight : HEq muVU.hom cVU :=
    (heq_of_eq hFactorVU).trans
      ((heq_comp_cancel_of_isEqualityMorphism_early enterVU cVU exitVU cVU
        hEnterVU hExitVU).2 HEq.rfl)
  have hCore : HEq cUV cVU := by
    set_option backward.isDefEq.respectTransparency false in
    set_option backward.isDefEq.respectTransparency.types false in
      exact strictSquareCounitContext_heq C e X Y
  change HEq muUV.hom muVU.hom
  exact hLeft.trans (hCore.trans hRight.symm)

/-- The complete actual strict-unit horizontal interchange under the
generic original square adjunction is the canonical identity-end braiding.
No exchange or braiding equation is supplied as a premise. -/
theorem strictSquareConjugationWordIso_eq_braiding
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a : C.Obj} {f : C.One a a}
    (e : (C.idOne a : C.One a a) ≌ f) (X Y : C.Two f f) :
    let square := strictSquareEquivalence C e
    let U := C.compTwoZero (C.idTwo f) X
    let V := C.compTwoZero Y (C.idTwo f)
    let J := conjugationFunctor square.symm
    conjugationWordIso square U V V U
        (unitInterchangeMiddleIso C X Y) =
      StrictThreeCategory.identityEndBraiding C a (J.obj U) (J.obj V) := by
  dsimp only
  let square := strictSquareEquivalence C e
  let U := C.compTwoZero (C.idTwo f) X
  let V := C.compTwoZero Y (C.idTwo f)
  let J := conjugationFunctor square.symm
  let muUV := conjugationMuIso square.symm U V
  let muVU := conjugationMuIso square.symm V U
  let middle := unitInterchangeMiddleIso C X Y
  let braid := StrictThreeCategory.identityEndBraiding C a (J.obj U) (J.obj V)
  have hmu : HEq muUV.hom muVU.hom :=
    strictSquareConjugationMu_heq C e X Y
  have hMiddle : IsEqualityMorphism middle.hom := by
    dsimp only [middle]
    rw [unitInterchangeMiddleIso_hom]
    exact unitInterchangeMiddle_isEqHom C X Y
  have hMapped : IsEqualityMorphism (J.map middle.hom) := isEqualityMorphism_map J hMiddle
  have hBraid : IsEqualityMorphism braid.hom := by
    exact identityEndBraidingMor_isEqHom C (J.obj U) (J.obj V)
  have hSquare : muUV.hom ≫ J.map middle.hom = braid.hom ≫ muVU.hom :=
    (isEqualityMorphism_naturality_iff_heq muUV.hom (J.map middle.hom)
      braid.hom muVU.hom hBraid hMapped).2 hmu
  apply Iso.ext
  change muUV.hom ≫ (J.map middle.hom ≫ muVU.inv) = braid.hom
  exact (Category.assoc muUV.hom (J.map middle.hom) muVU.inv).symm.trans
    ((Iso.comp_inv_eq muVU).2 hSquare)

end CategoryTheory.StrictThreeCategory.CounitCentrality
