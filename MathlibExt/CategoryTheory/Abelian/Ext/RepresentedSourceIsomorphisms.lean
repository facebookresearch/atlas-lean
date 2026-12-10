/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.RepresentedDerivedNaturality

/-!
# Isomorphisms and changes of ordinary Hom representation

An isomorphism of represented functors gives an actual isomorphism of representing objects in
the reverse direction. An actual object isomorphism reindexes an ordinary Hom representation.
Native Ext source isomorphisms and derived natural isomorphisms commute with the constructed
derived-Hom comparisons. The positive raw representatives retain the same precomposition rule.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w

namespace CategoryTheory.AdditiveHomRepresentation

variable {C : Type u} [Category.{v} C] [Abelian C]
  {Z W T : C} {G H J : C ⥤ AddCommGrpCat.{w}}
  (ρ : AdditiveHomRepresentation Z G) (σ : AdditiveHomRepresentation W H)

/-- An ordinary isomorphism of represented functors gives an actual contravariant isomorphism of
the representing objects, with both inverse equations earned by additive Yoneda. -/
def representingIso (e : G ≅ H) : W ≅ Z where
  hom := ρ.representingMap σ e.hom
  inv := σ.representingMap ρ e.inv
  hom_inv_id := by
    rw [← σ.representingMap_comp ρ σ e.inv e.hom, e.inv_hom_id, σ.representingMap_id]
  inv_hom_id := by
    rw [← ρ.representingMap_comp σ ρ e.hom e.inv, e.hom_inv_id, ρ.representingMap_id]

/-- The forward representing isomorphism is the native map of the ordinary transformation. -/
@[simp]
theorem representingIso_hom (e : G ≅ H) :
    (ρ.representingIso σ e).hom = ρ.representingMap σ e.hom := rfl

/-- Its inverse is the native map of the actual inverse transformation. -/
@[simp]
theorem representingIso_inv (e : G ≅ H) :
    (ρ.representingIso σ e).inv = σ.representingMap ρ e.inv := rfl

/-- An actual source-object isomorphism induces the ordinary represented-functor isomorphism. -/
def sourceFunctorIso (a : W ≅ Z) : G ≅ H where
  hom := ρ.sourceTransformation σ a.hom
  inv := σ.sourceTransformation ρ a.inv
  hom_inv_id := by
    rw [ρ.sourceTransformation_comp σ ρ, a.inv_hom_id, ρ.sourceTransformation_id]
  inv_hom_id := by
    rw [σ.sourceTransformation_comp ρ σ, a.hom_inv_id, σ.sourceTransformation_id]

/-- Additive Yoneda recovers the actual source isomorphism used by the functor isomorphism. -/
@[simp]
theorem representingIso_sourceFunctorIso (a : W ≅ Z) :
    ρ.representingIso σ (ρ.sourceFunctorIso σ a) = a := by
  apply Iso.ext
  exact ρ.representingMap_sourceTransformation σ a.hom

/-- Every ordinary represented-functor isomorphism is its actual source-induced isomorphism. -/
@[simp]
theorem sourceFunctorIso_representingIso (e : G ≅ H) :
    ρ.sourceFunctorIso σ (ρ.representingIso σ e) = e := by
  apply Iso.ext
  exact ρ.sourceTransformation_representingMap σ e.hom

/-- Two ordinary representations of the same functor have a canonical representing-object
isomorphism. The identity functor transformation, not a chosen derived comparison, defines it. -/
def changeRepresentation (σ' : AdditiveHomRepresentation W G) : W ≅ Z :=
  ρ.representingIso σ' (Iso.refl G)

/-- Change of ordinary representation retains every represented Hom value. -/
theorem changeRepresentation_apply (σ' : AdditiveHomRepresentation W G)
    (Q : C) (x : Z ⟶ Q) :
    σ'.equiv Q ((ρ.changeRepresentation σ').hom ≫ x) = ρ.equiv Q x :=
  (ρ.representingMap_apply σ' (𝟙 G) Q x).symm

/-- Reindex the representing object by an actual object isomorphism while keeping the coefficient
functor and the same actual ordinary values. -/
def reindex (a : W ≅ Z) : AdditiveHomRepresentation W G where
  equiv Q :=
    { toFun := fun x => ρ.equiv Q (a.inv ≫ x)
      invFun := fun x => a.hom ≫ (ρ.equiv Q).symm x
      left_inv x := by
        rw [(ρ.equiv Q).symm_apply_apply, ← Category.assoc,
          a.hom_inv_id, Category.id_comp]
      right_inv x := by
        rw [← Category.assoc, a.inv_hom_id, Category.id_comp,
          (ρ.equiv Q).apply_symm_apply]
      map_add' x y := by rw [Preadditive.comp_add, (ρ.equiv Q).map_add] }
  naturality {Q Q'} f x := by
    change ρ.equiv Q' (a.inv ≫ (x ≫ f)) = G.map f (ρ.equiv Q (a.inv ≫ x))
    rw [← Category.assoc, ρ.naturality]

/-- The reindexed inverse ordinary representation is actual source-isomorphism precomposition. -/
@[simp]
theorem reindex_symm_apply (a : W ≅ Z) (Q : C) (x : G.obj Q) :
    ((ρ.reindex a).equiv Q).symm x = a.hom ≫ (ρ.equiv Q).symm x := rfl

/-- The identity natural transformation between the two representations has the actual object
isomorphism as its native representing map. -/
theorem reindex_representingMap (a : W ≅ Z) :
    ρ.representingMap (ρ.reindex a) (𝟙 G) = a.hom := by
  symm
  apply ρ.representingMap_unique (ρ.reindex a) (𝟙 G) a.hom
  intro Q x
  change ρ.equiv Q x = ρ.equiv Q (a.inv ≫ (a.hom ≫ x))
  rw [← Category.assoc, a.inv_hom_id, Category.id_comp]

/-- Reindexing makes no change in the actual coefficient transformation. -/
theorem reindex_sourceTransformation (a : W ≅ Z) :
    ρ.sourceTransformation (ρ.reindex a) a.hom = 𝟙 G := by
  rw [← ρ.reindex_representingMap a, ρ.sourceTransformation_representingMap]

section Derived

variable [EnoughInjectives C] [HasExt.{w} C] [G.Additive] [H.Additive]

/-- The source isomorphism in native Ext and the derived ordinary natural isomorphism commute
with the canonical derived-Hom comparisons. -/
theorem comparison_ordinaryIso (e : G ≅ H) (n : ℕ) :
    (Abelian.extFunctor.{w} n).mapIso (ρ.representingIso σ e).op ≪≫ σ.comparisonIso n =
      ρ.comparisonIso n ≪≫ Functor.rightDerivedIsoOfNatIso e n := by
  apply Iso.ext
  change (Abelian.extFunctor.{w} n).map (ρ.representingMap σ e.hom).op ≫
      (σ.comparisonIso n).hom =
    (ρ.comparisonIso n).hom ≫ NatTrans.rightDerived e.hom n
  exact ρ.comparison_transformation σ e.hom n

/-- An actual source isomorphism gives the native derived natural isomorphism on every component. -/
theorem comparison_sourceIso (a : W ≅ Z) (Q : C) (n : ℕ)
    (x : Abelian.Ext.{w} Z Q n) :
    σ.comparison Q n ((((Abelian.extFunctor.{w} n).map a.hom.op).app Q) x) =
      (Functor.rightDerivedIsoOfNatIso (ρ.sourceFunctorIso σ a) n).hom.app Q
        (ρ.comparison Q n x) :=
  ρ.comparison_source_map σ a.hom Q n x

/-- A change of ordinary representation has the identity derived coefficient map and the actual
contravariant native Ext isomorphism of representing objects. -/
theorem comparison_changeRepresentation (σ' : AdditiveHomRepresentation W G)
    (Q : C) (n : ℕ) (x : Abelian.Ext.{w} Z Q n) :
    σ'.comparison Q n
        ((((Abelian.extFunctor.{w} n).map (ρ.changeRepresentation σ').hom.op).app Q) x) =
      ρ.comparison Q n x := by
  have h := ρ.comparison_transformation_apply σ' (𝟙 G) Q n x
  simpa only [extTransformation, changeRepresentation, representingIso,
    NatTrans.rightDerived_id, CategoryTheory.id_apply] using h

/-- Reindexing a representation commutes with the native Ext source map in every degree. -/
theorem comparison_reindex (a : W ≅ Z) (Q : C) (n : ℕ)
    (x : Abelian.Ext.{w} Z Q n) :
    (ρ.reindex a).comparison Q n ((((Abelian.extFunctor.{w} n).map a.hom.op).app Q) x) =
      ρ.comparison Q n x := by
  have h := ρ.comparison_transformation_apply (ρ.reindex a) (𝟙 G) Q n x
  rw [extTransformation, ρ.reindex_representingMap] at h
  simpa only [NatTrans.rightDerived_id, CategoryTheory.id_apply] using h

/-- Reindexing changes a positive Hom representative by the actual source isomorphism. -/
theorem positive_representative_reindex (a : W ≅ Z) (Q : C) (n : ℕ)
    (z : Abelian.resolvedPositiveCycles G Q n) :
    Abelian.resolvedPositiveHomRepresentative W G (ρ.reindex a).equiv Q n z =
      a.hom ≫ Abelian.resolvedPositiveHomRepresentative Z G ρ.equiv Q n z := rfl

/-- The corresponding source cycle map is identity on actual coefficient cycles. -/
theorem positive_cycle_reindex (a : W ≅ Z) (Q : C) (n : ℕ)
    (z : Abelian.resolvedPositiveCycles G Q n) :
    ρ.sourcePositiveCycleMap (ρ.reindex a) a.hom Q n z = z := by
  apply Subtype.ext
  change ρ.equiv ((injectiveResolution Q).cocomplex.X (n + 1))
      (a.inv ≫ (a.hom ≫
        (ρ.equiv ((injectiveResolution Q).cocomplex.X (n + 1))).symm z.val)) = z.val
  rw [← Category.assoc, a.inv_hom_id, Category.id_comp, (ρ.equiv _).apply_symm_apply]

/-- The native cycle Ext class reindexes by the actual source isomorphism, retaining its value. -/
theorem positive_ext_class_reindex (a : W ≅ Z) (Q : C) (n : ℕ)
    (z : Abelian.resolvedPositiveCycles G Q n) :
    Abelian.resolvedPositiveExtCycleMap W G (ρ.reindex a).equiv
        (fun f x => (ρ.reindex a).naturality f x) Q n z =
      (Abelian.Ext.mk₀ a.hom).comp
        (Abelian.resolvedPositiveExtCycleMap Z G ρ.equiv
          (fun f x => ρ.naturality f x) Q n z) (zero_add (n + 1)) := by
  have h := ρ.sourcePositiveCycleMap_extMk (ρ.reindex a) a.hom Q n z
  rw [ρ.positive_cycle_reindex] at h
  exact h

end Derived
end CategoryTheory.AdditiveHomRepresentation
