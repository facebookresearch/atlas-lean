/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.RepresentedUniverseMaps

/-!
# Actual source and coefficient maps on supplied resolution representatives

A source morphism $W\to Z$ and an actual resolution lift $I\to I'$ carry a closed Hom
representative $Z\to I^q$ to $W\to Z\to I^q\to I'^q$. Native Ext source and coefficient
composition compute its class. The canonical represented derived-Hom comparison then gives the
actual derived natural-transformation square. Both the resolution maps and the ordinary
representing data are supplied; no derived comparison equation is supplied.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w

namespace CategoryTheory.AdditiveHomRepresentation

variable {C : Type u} [Category.{v} C] [Abelian C]
  {Z W T Q Q' Q'' : C}

/-- The actual joint source/coefficient map on the existing closed Hom-representative group of a
supplied injective resolution. Both closure and additivity are proved from the actual maps. -/
def closedSourceCoefficientMap (a : W ⟶ Z)
    (R : InjectiveResolution Q) (R' : InjectiveResolution Q')
    {f : Q ⟶ Q'} (φ : InjectiveResolution.Hom R R' f) (q : ℕ) :
    DerivedCoyoneda.cocycleSubgroup Z R q →+ DerivedCoyoneda.cocycleSubgroup W R' q where
  toFun c := ⟨(a ≫ c.val) ≫ φ.hom.f q, by
    have hc : c.val ≫ R.cocomplex.d q (q + 1) = 0 := c.property
    change ((a ≫ c.val) ≫ φ.hom.f q) ≫ R'.cocomplex.d q (q + 1) = 0
    simp only [Category.assoc]
    rw [φ.hom.comm q (q + 1), ← Category.assoc c.val,
      hc, CategoryTheory.Limits.zero_comp, CategoryTheory.Limits.comp_zero]⟩
  map_zero' := by
    apply Subtype.ext
    change (a ≫ 0) ≫ φ.hom.f q = 0
    rw [CategoryTheory.Limits.comp_zero, CategoryTheory.Limits.zero_comp]
  map_add' c c' := by
    apply Subtype.ext
    change (a ≫ (c.val + c'.val)) ≫ φ.hom.f q =
      (a ≫ c.val) ≫ φ.hom.f q + (a ≫ c'.val) ≫ φ.hom.f q
    rw [Preadditive.comp_add, Preadditive.add_comp]

/-- The joint representative map has the actual source/precomposition and lift/postcomposition
formula, with no choice of a representing value. -/
@[simp]
theorem closedSourceCoefficientMap_val (a : W ⟶ Z)
    (R : InjectiveResolution Q) (R' : InjectiveResolution Q')
    {f : Q ⟶ Q'} (φ : InjectiveResolution.Hom R R' f) (q : ℕ)
    (c : DerivedCoyoneda.cocycleSubgroup Z R q) :
    (closedSourceCoefficientMap a R R' φ q c).val = (a ≫ c.val) ≫ φ.hom.f q := rfl

/-- Two actual source maps and two actual resolution lifts compose on raw representatives in the
contravariant source order and the covariant coefficient order. -/
theorem closedSourceCoefficientMap_composition_value (a : W ⟶ Z) (b : T ⟶ W)
    (R : InjectiveResolution Q) (R' : InjectiveResolution Q')
    (R'' : InjectiveResolution Q'') {f : Q ⟶ Q'} {g : Q' ⟶ Q''}
    (φ : InjectiveResolution.Hom R R' f) (ψ : InjectiveResolution.Hom R' R'' g)
    (q : ℕ) (c : DerivedCoyoneda.cocycleSubgroup Z R q) :
    (closedSourceCoefficientMap b R' R'' ψ q
      (closedSourceCoefficientMap a R R' φ q c)).val =
        ((b ≫ a) ≫ c.val) ≫ (φ.hom ≫ ψ.hom).f q := by
  simp only [closedSourceCoefficientMap_val, HomologicalComplex.comp_f, Category.assoc]

/-- Addition of actual source maps gives the sum of the actual joint representative images. -/
theorem closedSourceCoefficientMap_add_source (a b : W ⟶ Z)
    (R : InjectiveResolution Q) (R' : InjectiveResolution Q')
    {f : Q ⟶ Q'} (φ : InjectiveResolution.Hom R R' f) (q : ℕ)
    (c : DerivedCoyoneda.cocycleSubgroup Z R q) :
    closedSourceCoefficientMap (a + b) R R' φ q c =
      closedSourceCoefficientMap a R R' φ q c + closedSourceCoefficientMap b R R' φ q c := by
  apply Subtype.ext
  simp only [closedSourceCoefficientMap_val, Preadditive.add_comp]

section Ext

variable [HasExt.{w} C]

/-- Native Ext source and coefficient composition give the class of the actual joint raw
representative, for every supplied injective resolution and every degree. -/
theorem closedSourceCoefficientMap_extMk (a : W ⟶ Z)
    (R : InjectiveResolution Q) (R' : InjectiveResolution Q')
    {f : Q ⟶ Q'} (φ : InjectiveResolution.Hom R R' f) (q : ℕ)
    (c : DerivedCoyoneda.cocycleSubgroup Z R q) :
    R'.extMk (closedSourceCoefficientMap a R R' φ q c).val (q + 1) rfl
        (closedSourceCoefficientMap a R R' φ q c).property =
      ((Abelian.Ext.mk₀ a).comp (R.extMk c.val (q + 1) rfl c.property) (zero_add q)).comp
        (Abelian.Ext.mk₀ f) (add_zero q) := by
  rw [R.mk₀_comp_extMk, R.extMk_comp_mk₀]

/-- Actual lifts of the same coefficient morphism give the same native Ext source image. This
asserts equality of classes, while their raw Hom representatives may differ. -/
theorem closedSourceCoefficientMap_lift_independent (a : W ⟶ Z)
    (R : InjectiveResolution Q) (R' : InjectiveResolution Q')
    {f : Q ⟶ Q'} (φ ψ : InjectiveResolution.Hom R R' f) (q : ℕ)
    (c : DerivedCoyoneda.cocycleSubgroup Z R q) :
    R'.extMk (closedSourceCoefficientMap a R R' φ q c).val (q + 1) rfl
        (closedSourceCoefficientMap a R R' φ q c).property =
      R'.extMk (closedSourceCoefficientMap a R R' ψ q c).val (q + 1) rfl
        (closedSourceCoefficientMap a R R' ψ q c).property := by
  rw [closedSourceCoefficientMap_extMk, closedSourceCoefficientMap_extMk]

end Ext

section Represented

variable {G H : C ⥤ AddCommGrpCat.{w}}
  (ρ : AdditiveHomRepresentation Z G) (σ : AdditiveHomRepresentation W H)

/-- The actual coefficient value of the joint Hom representative is computed by the represented
source transformation and the actual degree component of the coefficient-resolution lift. -/
theorem closedSourceCoefficientMap_represented_value (a : W ⟶ Z)
    (R : InjectiveResolution Q) (R' : InjectiveResolution Q')
    {f : Q ⟶ Q'} (φ : InjectiveResolution.Hom R R' f) (q : ℕ)
    (c : DerivedCoyoneda.cocycleSubgroup Z R q) :
    σ.equiv (R'.cocomplex.X q) (closedSourceCoefficientMap a R R' φ q c).val =
      (ρ.sourceTransformation σ a).app (R'.cocomplex.X q)
        (G.map (φ.hom.f q) (ρ.equiv (R.cocomplex.X q) c.val)) := by
  rw [closedSourceCoefficientMap_val, sourceTransformation_apply,
    ← ρ.naturality, (ρ.equiv _).symm_apply_apply, Category.assoc]

/-- An actual natural transformation computes the same raw value through its native Yoneda
representing map, with the actual coefficient-resolution component. -/
theorem closedSourceCoefficientMap_actual_value (η : G ⟶ H)
    (R : InjectiveResolution Q) (R' : InjectiveResolution Q')
    {f : Q ⟶ Q'} (φ : InjectiveResolution.Hom R R' f) (q : ℕ)
    (c : DerivedCoyoneda.cocycleSubgroup Z R q) :
    σ.equiv (R'.cocomplex.X q)
        (closedSourceCoefficientMap (ρ.representingMap σ η) R R' φ q c).val =
      η.app (R'.cocomplex.X q)
        (G.map (φ.hom.f q) (ρ.equiv (R.cocomplex.X q) c.val)) := by
  rw [ρ.closedSourceCoefficientMap_represented_value σ,
    ρ.sourceTransformation_representingMap]

variable [EnoughInjectives C] [HasExt.{w} C] [G.Additive] [H.Additive]

/-- A supplied actual closed Hom representative determines its canonical represented derived
class through the already-constructed native Ext comparison. -/
def suppliedResolutionClass (R : InjectiveResolution Q) (q : ℕ)
    (c : DerivedCoyoneda.cocycleSubgroup Z R q) : (G.rightDerived q).obj Q :=
  ρ.comparison Q q (R.extMk c.val (q + 1) rfl c.property)

/-- The actual source/coefficient representative maps give the actual derived natural square on
every supplied resolution class. Only ordinary representation and actual lift data are used. -/
theorem suppliedResolutionClass_naturality (η : G ⟶ H)
    (R : InjectiveResolution Q) (R' : InjectiveResolution Q')
    {f : Q ⟶ Q'} (φ : InjectiveResolution.Hom R R' f) (q : ℕ)
    (c : DerivedCoyoneda.cocycleSubgroup Z R q) :
    σ.suppliedResolutionClass R' q
        (closedSourceCoefficientMap (ρ.representingMap σ η) R R' φ q c) =
      (NatTrans.rightDerived η q).app Q'
        ((G.rightDerived q).map f (ρ.suppliedResolutionClass R q c)) := by
  rw [suppliedResolutionClass, suppliedResolutionClass,
    closedSourceCoefficientMap_extMk,
    Abelian.Ext.comp_assoc _ _ _ (zero_add q) (add_zero q) (zero_add q)]
  exact ρ.comparison_two_sided_source σ η f q (R.extMk c.val (q + 1) rfl c.property)

/-- A concrete source morphism gives the same supplied-resolution class square. -/
theorem suppliedResolutionClass_source (a : W ⟶ Z)
    (R : InjectiveResolution Q) (R' : InjectiveResolution Q')
    {f : Q ⟶ Q'} (φ : InjectiveResolution.Hom R R' f) (q : ℕ)
    (c : DerivedCoyoneda.cocycleSubgroup Z R q) :
    σ.suppliedResolutionClass R' q (closedSourceCoefficientMap a R R' φ q c) =
      (NatTrans.rightDerived (ρ.sourceTransformation σ a) q).app Q'
        ((G.rightDerived q).map f (ρ.suppliedResolutionClass R q c)) := by
  have h := ρ.suppliedResolutionClass_naturality σ (ρ.sourceTransformation σ a) R R' φ q c
  rw [ρ.representingMap_sourceTransformation σ] at h
  exact h

end Represented
end CategoryTheory.AdditiveHomRepresentation
