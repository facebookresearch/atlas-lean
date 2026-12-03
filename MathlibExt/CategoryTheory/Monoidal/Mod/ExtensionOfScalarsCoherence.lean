/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Mod.ExtensionOfScalars
public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Coherence of extension and restriction of scalars

Restriction precomposes the module action with the scalar
map. Its identity and composition comparisons have identity carrier maps.
Their adjoint mates give the comparisons for the extension-of-scalars functors.
In particular the extension compositor retains the two generators.

This is the categorical scalar-change construction used in the proof of
Schwede--Shipley's module comparison theorem and in EKMM, Chapter III, §4.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory Limits MonoidalCategory Functor
open scoped CategoryTheory.MonObj

namespace CategoryTheory.Mod.ExtensionOfScalars

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {A B D : C} [MonObj A] [MonObj B] [MonObj D]

/-- Restriction of scalars along `𝟙 A` is naturally isomorphic to the identity functor on
`Mod C A`; each component is the identity on its underlying object. -/
def _root_.CategoryTheory.Mod.restrictScalarsId : Mod.comap (D := C) (𝟙 A) ≅ 𝟭 (Mod C A) :=
  NatIso.ofComponents (F := Mod.comap (D := C) (𝟙 A)) (G := 𝟭 (Mod C A)) (fun M =>
    { hom := Mod.Hom.mk' (M := (Mod.comap (D := C) (𝟙 A)).obj M) (N := M) (𝟙 M.X) (by
        change (((𝟙 A) ▷ M.X) ≫ M.mod.smul) ≫ 𝟙 M.X =
          (A ◁ 𝟙 M.X) ≫ M.mod.smul
        simp)
      inv := Mod.Hom.mk' (M := M) (N := (Mod.comap (D := C) (𝟙 A)).obj M) (𝟙 M.X) (by
        change M.mod.smul ≫ 𝟙 M.X =
          (A ◁ 𝟙 M.X) ≫ ((𝟙 A) ▷ M.X) ≫ M.mod.smul
        simp)
      hom_inv_id := by
        apply Mod.hom_ext
        change (𝟙 M.X) ≫ 𝟙 M.X = 𝟙 M.X
        simp
      inv_hom_id := by
        apply Mod.hom_ext
        change (𝟙 M.X) ≫ 𝟙 M.X = 𝟙 M.X
        simp })
    (by
      intro M N f
      apply Mod.hom_ext
      change f.hom ≫ 𝟙 N.X = 𝟙 M.X ≫ f.hom
      simp)

/-- Restriction along `q` followed by restriction along `p` is naturally isomorphic to
restriction along `p ≫ q`, with identity components on underlying objects. -/
def _root_.CategoryTheory.Mod.restrictScalarsComp (p : A ⟶ B) [IsMonHom p]
    (q : B ⟶ D) [IsMonHom q] :
    Mod.comap (D := C) q ⋙ Mod.comap (D := C) p ≅ Mod.comap (D := C) (p ≫ q) :=
  NatIso.ofComponents (F := Mod.comap (D := C) q ⋙ Mod.comap (D := C) p)
    (G := Mod.comap (D := C) (p ≫ q)) (fun M =>
    { hom := Mod.Hom.mk' (M := (Mod.comap (D := C) q ⋙ Mod.comap (D := C) p).obj M)
        (N := (Mod.comap (D := C) (p ≫ q)).obj M) (𝟙 M.X) (by
        change ((p ▷ M.X) ≫ (q ▷ M.X) ≫ M.mod.smul) ≫ 𝟙 M.X =
          (A ◁ 𝟙 M.X) ≫ ((p ≫ q) ▷ M.X) ≫ M.mod.smul
        simp [comp_whiskerRight, Category.assoc])
      inv := Mod.Hom.mk' (M := (Mod.comap (D := C) (p ≫ q)).obj M)
        (N := (Mod.comap (D := C) q ⋙ Mod.comap (D := C) p).obj M) (𝟙 M.X) (by
        change (((p ≫ q) ▷ M.X) ≫ M.mod.smul) ≫ 𝟙 M.X =
          (A ◁ 𝟙 M.X) ≫ (p ▷ M.X) ≫ (q ▷ M.X) ≫ M.mod.smul
        simp [comp_whiskerRight, Category.assoc])
      hom_inv_id := by
        apply Mod.hom_ext
        change (𝟙 M.X) ≫ 𝟙 M.X = 𝟙 M.X
        simp
      inv_hom_id := by
        apply Mod.hom_ext
        change (𝟙 M.X) ≫ 𝟙 M.X = 𝟙 M.X
        simp })
    (by
      intro M N f
      apply Mod.hom_ext
      change f.hom ≫ 𝟙 N.X = 𝟙 M.X ≫ f.hom
      simp)

/-- The forward identity-restriction comparison is the identity on the underlying object. -/
@[simp]
theorem _root_.CategoryTheory.Mod.restrictScalarsId_hom_hom (M : Mod C A) :
    ((restrictScalarsId (A := A)).hom.app M).hom = 𝟙 M.X := rfl

/-- The inverse identity-restriction comparison is the identity on the underlying object. -/
@[simp]
theorem _root_.CategoryTheory.Mod.restrictScalarsId_inv_hom (M : Mod C A) :
    ((restrictScalarsId (A := A)).inv.app M).hom = 𝟙 M.X := rfl

/-- The forward composition comparison for restriction has identity underlying maps. -/
@[simp]
theorem _root_.CategoryTheory.Mod.restrictScalarsComp_hom_hom (p : A ⟶ B) [IsMonHom p]
    (q : B ⟶ D) [IsMonHom q] (M : Mod C D) :
    ((restrictScalarsComp p q).hom.app M).hom = 𝟙 M.X := rfl

/-- The inverse composition comparison for restriction has identity underlying maps. -/
@[simp]
theorem _root_.CategoryTheory.Mod.restrictScalarsComp_inv_hom (p : A ⟶ B) [IsMonHom p]
    (q : B ⟶ D) [IsMonHom q] (M : Mod C D) :
    ((restrictScalarsComp p q).inv.app M).hom = 𝟙 M.X := rfl

/-- If `Mod C A` has coequalizers, extension of scalars along `𝟙 A` is naturally isomorphic
to the identity functor. -/
def _root_.CategoryTheory.Mod.extendScalarsId [HasCoequalizers (Mod C A)] :
    Mod.extendScalars (𝟙 A) ≅ 𝟭 (Mod C A) :=
  (conjugateIsoEquiv (Adjunction.id (C := Mod C A)) (Mod.extendRestrictScalarsAdj (𝟙 A))).symm
    (restrictScalarsId (A := A)).symm

/-- If the target module categories have coequalizers, extension along `p` followed by
extension along `q` is naturally isomorphic to extension along `p ≫ q`. -/
def _root_.CategoryTheory.Mod.extendScalarsComp (p : A ⟶ B) [IsMonHom p] (q : B ⟶ D) [IsMonHom q]
    [HasCoequalizers (Mod C B)] [HasCoequalizers (Mod C D)] :
    Mod.extendScalars p ⋙ Mod.extendScalars q ≅ Mod.extendScalars (p ≫ q) :=
  (conjugateIsoEquiv (Mod.extendRestrictScalarsAdj (p ≫ q))
    ((Mod.extendRestrictScalarsAdj p).comp (Mod.extendRestrictScalarsAdj q))).symm
    (restrictScalarsComp p q).symm

/-- The identity comparison for extension is the adjoint mate of the inverse identity
comparison for restriction. -/
theorem _root_.CategoryTheory.Mod.extendScalarsId_conjugate [HasCoequalizers (Mod C A)] :
    conjugateEquiv (Adjunction.id (C := Mod C A)) (Mod.extendRestrictScalarsAdj (𝟙 A))
      (extendScalarsId (A := A)).hom = (restrictScalarsId (A := A)).inv :=
  (conjugateEquiv _ _).apply_symm_apply _

/-- The composition comparison for extension is the adjoint mate of the inverse
composition comparison for restriction. -/
theorem _root_.CategoryTheory.Mod.extendScalarsComp_conjugate (p : A ⟶ B) [IsMonHom p]
    (q : B ⟶ D) [IsMonHom q]
    [HasCoequalizers (Mod C B)] [HasCoequalizers (Mod C D)] :
    conjugateEquiv (Mod.extendRestrictScalarsAdj (p ≫ q))
      ((Mod.extendRestrictScalarsAdj p).comp (Mod.extendRestrictScalarsAdj q))
      (extendScalarsComp p q).hom = (restrictScalarsComp p q).inv :=
  (conjugateEquiv _ _).apply_symm_apply _

/-- The identity-extension comparison sends the unit generator of `M` to `𝟙 M.X`. -/
theorem extendScalarsId_generator [HasCoequalizers (Mod C A)] (M : Mod C A) :
    generator (𝟙 A) M ≫ ((extendScalarsId (A := A)).hom.app M).hom = 𝟙 M.X := by
  have h := congrArg Mod.Hom.hom
    (unit_conjugateEquiv (Adjunction.id (C := Mod C A)) (Mod.extendRestrictScalarsAdj (𝟙 A))
      (extendScalarsId (A := A)).hom M)
  rw [extendScalarsId_conjugate] at h
  change (𝟙 M.X) ≫ 𝟙 M.X =
    ((Mod.extendRestrictScalarsAdj (𝟙 A)).unit.app M).hom ≫
      ((extendScalarsId (A := A)).hom.app M).hom at h
  rw [unit_hom, Category.id_comp] at h
  exact h.symm

/-- The composition comparison for extension sends the two successive unit generators
to the generator for the composite scalar map. -/
theorem extendScalarsComp_generator (p : A ⟶ B) [IsMonHom p]
    (q : B ⟶ D) [IsMonHom q]
    [HasCoequalizers (Mod C B)] [HasCoequalizers (Mod C D)] (M : Mod C A) :
    generator p M ≫ generator q (object p M) ≫ ((extendScalarsComp p q).hom.app M).hom =
      generator (p ≫ q) M := by
  have h := congrArg Mod.Hom.hom
    (unit_conjugateEquiv (Mod.extendRestrictScalarsAdj (p ≫ q))
      ((Mod.extendRestrictScalarsAdj p).comp (Mod.extendRestrictScalarsAdj q))
      (extendScalarsComp p q).hom M)
  rw [extendScalarsComp_conjugate] at h
  change ((Mod.extendRestrictScalarsAdj (p ≫ q)).unit.app M).hom ≫ 𝟙 _ =
    (((Mod.extendRestrictScalarsAdj p).comp (Mod.extendRestrictScalarsAdj q)).unit.app M).hom ≫
      ((extendScalarsComp p q).hom.app M).hom at h
  have hu :
      (((Mod.extendRestrictScalarsAdj p).comp (Mod.extendRestrictScalarsAdj q)).unit.app M).hom =
      generator p M ≫ generator q (object p M) := by
    rw [Adjunction.comp_unit_app, Mod.comp_hom']
    change ((Mod.extendRestrictScalarsAdj p).unit.app M).hom ≫
      ((Mod.extendRestrictScalarsAdj q).unit.app (object p M)).hom = _
    rw [unit_hom, unit_hom]
    rfl
  rw [unit_hom, hu] at h
  change generator (p ≫ q) M ≫ 𝟙 (object (p ≫ q) M).X =
    (generator p M ≫ generator q (object p M)) ≫ ((extendScalarsComp p q).hom.app M).hom at h
  exact (Category.assoc (generator p M) (generator q (object p M))
    ((extendScalarsComp p q).hom.app M).hom).symm.trans (h.symm.trans (Category.comp_id _))

/-- Equal monoid maps induce naturally isomorphic restriction functors, by equality transport. -/
def _root_.CategoryTheory.Mod.restrictScalarsCongr {p p' : A ⟶ B}
    [IsMonHom p] [IsMonHom p'] (h : p = p') :
    Mod.comap (D := C) p ≅ Mod.comap (D := C) p' := by
  cases h
  exact Iso.refl _

/-- The forward restriction comparison induced by equality of scalar maps is the identity
on underlying objects. -/
@[simp]
theorem _root_.CategoryTheory.Mod.restrictScalarsCongr_hom_hom
    {p p' : A ⟶ B} [IsMonHom p] [IsMonHom p']
    (h : p = p') (M : Mod C B) :
    ((restrictScalarsCongr h).hom.app M).hom = 𝟙 M.X := by
  cases h
  rfl

/-- The inverse restriction comparison induced by equality of scalar maps is the identity
on underlying objects. -/
@[simp]
theorem _root_.CategoryTheory.Mod.restrictScalarsCongr_inv_hom
    {p p' : A ⟶ B} [IsMonHom p] [IsMonHom p']
    (h : p = p') (M : Mod C B) :
    ((restrictScalarsCongr h).inv.app M).hom = 𝟙 M.X := by
  cases h
  rfl

/-- Equal monoid maps induce naturally isomorphic extension functors when the target
module category has coequalizers. -/
def _root_.CategoryTheory.Mod.extendScalarsCongr {p p' : A ⟶ B} [IsMonHom p] [IsMonHom p']
    [HasCoequalizers (Mod C B)] (h : p = p') : Mod.extendScalars p ≅ Mod.extendScalars p' := by
  cases h
  exact Iso.refl _

/-- The extension comparison induced by equality of scalar maps is the adjoint mate
of the inverse restriction comparison. -/
theorem _root_.CategoryTheory.Mod.extendScalarsCongr_conjugate
    {p p' : A ⟶ B} [IsMonHom p] [IsMonHom p']
    [HasCoequalizers (Mod C B)] (h : p = p') :
    conjugateEquiv (Mod.extendRestrictScalarsAdj p') (Mod.extendRestrictScalarsAdj p)
      (extendScalarsCongr h).hom =
      (restrictScalarsCongr h).inv := by
  cases h
  simp [extendScalarsCongr, restrictScalarsCongr]

/-- The two compositions of restriction comparators agree after the functor associator
and equality transport along associativity of the three scalar maps. -/
theorem _root_.CategoryTheory.Mod.restrictScalars_associativity {E : C} [MonObj E]
    (p : A ⟶ B) [IsMonHom p] (q : B ⟶ D) [IsMonHom q] (r : D ⟶ E) [IsMonHom r] :
    whiskerRight (restrictScalarsComp q r).hom (Mod.comap (D := C) p) ≫
        (restrictScalarsComp p (q ≫ r)).hom =
      (Functor.associator (Mod.comap (D := C) r) (Mod.comap (D := C) q)
        (Mod.comap (D := C) p)).hom ≫
        whiskerLeft (Mod.comap (D := C) r) (restrictScalarsComp p q).hom ≫
          (restrictScalarsComp (p ≫ q) r).hom ≫
            (restrictScalarsCongr (Category.assoc p q r)).hom := by
  apply NatTrans.ext
  funext M
  apply Mod.hom_ext
  change (𝟙 M.X) ≫ 𝟙 M.X =
    (𝟙 M.X) ≫ 𝟙 M.X ≫ 𝟙 M.X ≫
      ((restrictScalarsCongr (Category.assoc p q r)).hom.app M).hom
  simp only [restrictScalarsCongr_hom_hom]
  change (𝟙 M.X) ≫ 𝟙 M.X = (𝟙 M.X) ≫ 𝟙 M.X ≫ 𝟙 M.X ≫ 𝟙 M.X
  simp only [Category.id_comp]

/-- The restriction comparator for a source identity agrees with the right functor unitor
after scalar-identity transport. -/
theorem _root_.CategoryTheory.Mod.restrictScalars_unit_source (p : A ⟶ B) [IsMonHom p] :
    (restrictScalarsComp (𝟙 A) p).hom ≫ (restrictScalarsCongr (Category.id_comp p)).hom =
      whiskerLeft (Mod.comap (D := C) p) (restrictScalarsId (A := A)).hom ≫
        (Functor.rightUnitor (Mod.comap (D := C) p)).hom := by
  apply NatTrans.ext
  funext M
  apply Mod.hom_ext
  change (𝟙 M.X) ≫ ((restrictScalarsCongr (Category.id_comp p)).hom.app M).hom =
    (𝟙 M.X) ≫ 𝟙 M.X
  simp only [restrictScalarsCongr_hom_hom]
  rfl

/-- The restriction comparator for a target identity agrees with the left functor unitor
after scalar-identity transport. -/
theorem _root_.CategoryTheory.Mod.restrictScalars_unit_target (p : A ⟶ B) [IsMonHom p] :
    (restrictScalarsComp p (𝟙 B)).hom ≫ (restrictScalarsCongr (Category.comp_id p)).hom =
      whiskerRight (restrictScalarsId (A := B)).hom (Mod.comap (D := C) p) ≫
        (Functor.leftUnitor (Mod.comap (D := C) p)).hom := by
  apply NatTrans.ext
  funext M
  apply Mod.hom_ext
  change (𝟙 M.X) ≫ ((restrictScalarsCongr (Category.comp_id p)).hom.app M).hom =
    (𝟙 M.X) ≫ 𝟙 M.X
  simp only [restrictScalarsCongr_hom_hom]
  rfl

/-- When the relevant module categories have coequalizers, the extension comparator
for a source identity agrees with the left functor unitor after scalar-identity transport. -/
theorem _root_.CategoryTheory.Mod.extendScalars_unit_source (p : A ⟶ B) [IsMonHom p]
    [HasCoequalizers (Mod C A)] [HasCoequalizers (Mod C B)] :
    (extendScalarsComp (𝟙 A) p).hom ≫ (extendScalarsCongr (Category.id_comp p)).hom =
      whiskerRight (extendScalarsId (A := A)).hom (Mod.extendScalars p) ≫
        (Functor.leftUnitor (Mod.extendScalars p)).hom := by
  apply (conjugateEquiv (Mod.extendRestrictScalarsAdj p)
    ((Mod.extendRestrictScalarsAdj (𝟙 A)).comp (Mod.extendRestrictScalarsAdj p))).injective
  rw [← conjugateEquiv_comp (Mod.extendRestrictScalarsAdj p)
    (Mod.extendRestrictScalarsAdj (𝟙 A ≫ p))
    ((Mod.extendRestrictScalarsAdj (𝟙 A)).comp (Mod.extendRestrictScalarsAdj p))]
  rw [← conjugateEquiv_comp (Mod.extendRestrictScalarsAdj p)
    ((Adjunction.id (C := Mod C A)).comp (Mod.extendRestrictScalarsAdj p))
    ((Mod.extendRestrictScalarsAdj (𝟙 A)).comp (Mod.extendRestrictScalarsAdj p))]
  rw [extendScalarsCongr_conjugate, extendScalarsComp_conjugate,
    conjugateEquiv_leftUnitor_hom, conjugateEquiv_whiskerRight, extendScalarsId_conjugate]
  apply NatTrans.ext
  funext M
  apply Mod.hom_ext
  change ((restrictScalarsCongr (Category.id_comp p)).inv.app M).hom ≫ 𝟙 M.X =
    (𝟙 M.X) ≫ 𝟙 M.X
  simp only [restrictScalarsCongr_inv_hom]
  rfl

/-- When the target module category has coequalizers, the extension comparator
for a target identity agrees with the right functor unitor after scalar-identity transport. -/
theorem _root_.CategoryTheory.Mod.extendScalars_unit_target (p : A ⟶ B)
    [IsMonHom p] [HasCoequalizers (Mod C B)] :
    (extendScalarsComp p (𝟙 B)).hom ≫ (extendScalarsCongr (Category.comp_id p)).hom =
      whiskerLeft (Mod.extendScalars p) (extendScalarsId (A := B)).hom ≫
        (Functor.rightUnitor (Mod.extendScalars p)).hom := by
  apply (conjugateEquiv (Mod.extendRestrictScalarsAdj p)
    ((Mod.extendRestrictScalarsAdj p).comp (Mod.extendRestrictScalarsAdj (𝟙 B)))).injective
  rw [← conjugateEquiv_comp (Mod.extendRestrictScalarsAdj p)
    (Mod.extendRestrictScalarsAdj (p ≫ 𝟙 B))
    ((Mod.extendRestrictScalarsAdj p).comp (Mod.extendRestrictScalarsAdj (𝟙 B)))]
  rw [← conjugateEquiv_comp (Mod.extendRestrictScalarsAdj p)
    ((Mod.extendRestrictScalarsAdj p).comp (Adjunction.id (C := Mod C B)))
    ((Mod.extendRestrictScalarsAdj p).comp (Mod.extendRestrictScalarsAdj (𝟙 B)))]
  rw [extendScalarsCongr_conjugate, extendScalarsComp_conjugate,
    conjugateEquiv_rightUnitor_hom, conjugateEquiv_whiskerLeft, extendScalarsId_conjugate]
  apply NatTrans.ext
  funext M
  apply Mod.hom_ext
  change ((restrictScalarsCongr (Category.comp_id p)).inv.app M).hom ≫ 𝟙 M.X =
    (𝟙 M.X) ≫ 𝟙 M.X
  simp only [restrictScalarsCongr_inv_hom]
  rfl

/-- When the three target module categories have coequalizers, the two compositions
of extension comparators agree after the functor associator and scalar-associativity transport. -/
theorem _root_.CategoryTheory.Mod.extendScalars_associativity {E : C} [MonObj E]
    (p : A ⟶ B) [IsMonHom p] (q : B ⟶ D) [IsMonHom q] (r : D ⟶ E) [IsMonHom r]
    [HasCoequalizers (Mod C B)] [HasCoequalizers (Mod C D)] [HasCoequalizers (Mod C E)] :
    whiskerRight (extendScalarsComp p q).hom (Mod.extendScalars r) ≫
        (extendScalarsComp (p ≫ q) r).hom ≫
          (extendScalarsCongr (Category.assoc p q r)).hom =
      (Functor.associator (Mod.extendScalars p) (Mod.extendScalars q) (Mod.extendScalars r)).hom ≫
        whiskerLeft (Mod.extendScalars p) (extendScalarsComp q r).hom ≫
          (extendScalarsComp p (q ≫ r)).hom := by
  apply (conjugateEquiv (Mod.extendRestrictScalarsAdj (p ≫ q ≫ r))
    (((Mod.extendRestrictScalarsAdj p).comp (Mod.extendRestrictScalarsAdj q)).comp
      (Mod.extendRestrictScalarsAdj r))).injective
  rw [← conjugateEquiv_comp (Mod.extendRestrictScalarsAdj (p ≫ q ≫ r))
    ((Mod.extendRestrictScalarsAdj (p ≫ q)).comp (Mod.extendRestrictScalarsAdj r))
    (((Mod.extendRestrictScalarsAdj p).comp (Mod.extendRestrictScalarsAdj q)).comp
      (Mod.extendRestrictScalarsAdj r))]
  rw [← conjugateEquiv_comp (Mod.extendRestrictScalarsAdj (p ≫ q ≫ r))
    (Mod.extendRestrictScalarsAdj ((p ≫ q) ≫ r))
    ((Mod.extendRestrictScalarsAdj (p ≫ q)).comp (Mod.extendRestrictScalarsAdj r))]
  rw [← conjugateEquiv_comp (Mod.extendRestrictScalarsAdj (p ≫ q ≫ r))
    ((Mod.extendRestrictScalarsAdj p).comp
      ((Mod.extendRestrictScalarsAdj q).comp (Mod.extendRestrictScalarsAdj r)))
    (((Mod.extendRestrictScalarsAdj p).comp (Mod.extendRestrictScalarsAdj q)).comp
      (Mod.extendRestrictScalarsAdj r))]
  rw [← conjugateEquiv_comp (Mod.extendRestrictScalarsAdj (p ≫ q ≫ r))
    ((Mod.extendRestrictScalarsAdj p).comp (Mod.extendRestrictScalarsAdj (q ≫ r)))
    ((Mod.extendRestrictScalarsAdj p).comp
      ((Mod.extendRestrictScalarsAdj q).comp (Mod.extendRestrictScalarsAdj r)))]
  rw [extendScalarsCongr_conjugate, extendScalarsComp_conjugate,
    conjugateEquiv_whiskerRight, extendScalarsComp_conjugate,
    extendScalarsComp_conjugate, conjugateEquiv_whiskerLeft, extendScalarsComp_conjugate,
    conjugateEquiv_associator_hom]
  apply NatTrans.ext
  funext M
  apply Mod.hom_ext
  change (((restrictScalarsCongr (Category.assoc p q r)).inv.app M).hom ≫ 𝟙 M.X) ≫ 𝟙 M.X =
    ((𝟙 M.X) ≫ 𝟙 M.X) ≫ 𝟙 M.X
  simp only [restrictScalarsCongr_inv_hom]
  rfl

end CategoryTheory.Mod.ExtensionOfScalars
