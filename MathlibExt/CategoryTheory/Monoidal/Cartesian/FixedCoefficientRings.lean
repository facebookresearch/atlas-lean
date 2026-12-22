/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.IdempotentMonadFixedPoints
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.RingFunctor
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Coefficient ring objects on fixed carriers

Taking commutative ring objects in a product-closed full subcategory is equivalent
to restricting ambient commutative ring objects to those carriers. The comparison
applies to the unit-fixed objects of an adjunction when those objects are closed
under the chosen terminal object and binary products. Neither comparison changes
a carrier morphism.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj

namespace CategoryTheory.ObjectProperty

universe u v

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (P : ObjectProperty C) [P.IsMonoidal]

local instance subcategoryCartesian : CartesianMonoidalCategory P.FullSubcategory where
  __ := ObjectProperty.fullMonoidalSubcategory P
  isTerminalTensorUnit := IsTerminal.ofUniqueHom (fun X ↦ homMk (toUnit X.obj))
    fun _ _ ↦ by
      apply ObjectProperty.hom_ext P
      apply toUnit_unique
  fst X Y := homMk (fst X.obj Y.obj)
  snd X Y := homMk (snd X.obj Y.obj)
  tensorProductIsBinaryProduct X Y :=
    BinaryFan.IsLimit.mk _ (fun f g ↦ homMk (CartesianMonoidalCategory.lift f.hom g.hom))
      (by aesop_cat) (by aesop_cat) (by aesop_cat)
  fst_def X Y := ObjectProperty.hom_ext P (fst_def X.obj Y.obj)
  snd_def X Y := ObjectProperty.hom_ext P (snd_def X.obj Y.obj)

local instance subcategoryBraided : BraidedCategory P.FullSubcategory :=
  ObjectProperty.fullBraidedSubcategory P

@[instance_reducible]
private def liftRing (X : P.FullSubcategory) [CommRingObj X.obj] : CommRingObj X := by
  letI : AddGrpObj X :=
    { zero := homMk (AddMonObj.zero (X := X.obj))
      add := homMk (AddMonObj.add (X := X.obj))
      zero_add := by apply ObjectProperty.hom_ext; exact AddMonObj.zero_add X.obj
      add_zero := by apply ObjectProperty.hom_ext; exact AddMonObj.add_zero X.obj
      add_assoc := by apply ObjectProperty.hom_ext; exact AddMonObj.add_assoc X.obj
      neg := homMk (AddGrpObj.neg (X := X.obj))
      left_neg := by apply ObjectProperty.hom_ext; exact AddGrpObj.left_neg X.obj
      right_neg := by apply ObjectProperty.hom_ext; exact AddGrpObj.right_neg X.obj }
  letI : MonObj X :=
    { one := homMk (MonObj.one (X := X.obj))
      mul := homMk (MonObj.mul (X := X.obj))
      one_mul := by apply ObjectProperty.hom_ext; exact MonObj.one_mul X.obj
      mul_one := by apply ObjectProperty.hom_ext; exact MonObj.mul_one X.obj
      mul_assoc := by apply ObjectProperty.hom_ext; exact MonObj.mul_assoc X.obj }
  exact
    { toAddGrpObj := inferInstance
      toMonObj := inferInstance
      toIsCommAddMonObj := ⟨by apply ObjectProperty.hom_ext; exact IsCommAddMonObj.add_comm X.obj⟩
      toIsCommMonObj := ⟨by apply ObjectProperty.hom_ext; exact IsCommMonObj.mul_comm X.obj⟩
      mul_add := by apply ObjectProperty.hom_ext; exact RingObj.mul_add X.obj
      add_mul := by apply ObjectProperty.hom_ext; exact RingObj.add_mul X.obj }

local notation "Q[" P "]" => (fun R : CommRingObjCat C ↦ P (CommRingObjCat.X R) :
  ObjectProperty (CommRingObjCat C))

local notation "F[" P "]" => ObjectProperty.lift (Q[P])
  (Functor.mapCommRingObj (ObjectProperty.ι P))
  (fun R ↦ ObjectProperty.FullSubcategory.property (CommRingObjCat.X R))

private abbrev liftObject (R : FullSubcategory (Q[P])) : CommRingObjCat P.FullSubcategory :=
  { X := ⟨R.obj.X, R.property⟩, commRingObj := liftRing P ⟨R.obj.X, R.property⟩ }

private def G : FullSubcategory (Q[P]) ⥤ CommRingObjCat P.FullSubcategory where
  obj := liftObject P
  map {R S} f := by
    letI : CommRingObj (liftObject P R).X := (liftObject P R).commRingObj
    letI : CommRingObj (liftObject P S).X := (liftObject P S).commRingObj
    exact
      { hom := homMk f.hom.hom
        isRingHom :=
          { zero_hom := by apply ObjectProperty.hom_ext; exact IsAddMonHom.zero_hom f.hom.hom
            add_hom := by apply ObjectProperty.hom_ext; exact IsAddMonHom.add_hom f.hom.hom
            one_hom := by apply ObjectProperty.hom_ext; exact IsMonHom.one_hom f.hom.hom
            mul_hom := by apply ObjectProperty.hom_ext; exact IsMonHom.mul_hom f.hom.hom } }
  map_id R := CommRingObjCat.hom_ext (ObjectProperty.hom_ext P rfl)
  map_comp f g := CommRingObjCat.hom_ext (ObjectProperty.hom_ext P rfl)

private def counitAt (R : FullSubcategory (Q[P])) : (F[P]).obj ((G P).obj R) ≅ R := by
  let X := R.obj.X
  letI : CommRingObj X := R.obj.commRingObj
  let z := AddMonObj.zero (X := X)
  let a := AddMonObj.add (X := X)
  let e := MonObj.one (X := X)
  let m := MonObj.mul (X := X)
  let S := (F[P]).obj ((G P).obj R)
  let f : S.obj ⟶ R.obj :=
    { hom := 𝟙 X
      isRingHom :=
        { zero_hom := by change (𝟙 _ ≫ z) ≫ 𝟙 X = z; simp
          add_hom := by change (𝟙 _ ≫ a) ≫ 𝟙 X = (𝟙 X ⊗ₘ 𝟙 X) ≫ a; simp
          one_hom := by change (𝟙 _ ≫ e) ≫ 𝟙 X = e; simp
          mul_hom := by change (𝟙 _ ≫ m) ≫ 𝟙 X = (𝟙 X ⊗ₘ 𝟙 X) ≫ m; simp } }
  let g : R.obj ⟶ S.obj :=
    { hom := 𝟙 X
      isRingHom :=
        { zero_hom := by change z ≫ 𝟙 X = 𝟙 _ ≫ z; simp
          add_hom := by change a ≫ 𝟙 X = (𝟙 X ⊗ₘ 𝟙 X) ≫ 𝟙 _ ≫ a; simp
          one_hom := by change e ≫ 𝟙 X = 𝟙 _ ≫ e; simp
          mul_hom := by change m ≫ 𝟙 X = (𝟙 X ⊗ₘ 𝟙 X) ≫ 𝟙 _ ≫ m; simp } }
  exact ObjectProperty.isoMk (Q[P])
    { hom := f, inv := g,
      hom_inv_id := CommRingObjCat.hom_ext (Category.id_comp _),
      inv_hom_id := CommRingObjCat.hom_ext (Category.id_comp _) }

private def fullyFaithful : (F[P]).FullyFaithful where
  preimage {R S} f := by
    letI := f.hom.isRingHom
    exact
      { hom := homMk f.hom.hom
        isRingHom :=
          { toIsAddMonHom := P.fullyFaithfulι.isAddMonHom_preimage f.hom.hom
            toIsMonHom := P.fullyFaithfulι.isMonHom_preimage f.hom.hom } }
  map_preimage f := ObjectProperty.hom_ext (Q[P]) (CommRingObjCat.hom_ext rfl)
  preimage_map f := CommRingObjCat.hom_ext (ObjectProperty.hom_ext P rfl)

private def commRingCarrierEquivalence :
    CommRingObjCat P.FullSubcategory ≌ FullSubcategory (Q[P]) where
  functor := F[P]
  inverse := G P
  unitIso := NatIso.ofComponents (fun R ↦ (fullyFaithful P).preimageIso
    (counitAt P ((F[P]).obj R)).symm) (by
      intro X Y f
      apply (fullyFaithful P).map_injective
      simp only [Functor.map_comp, Functor.FullyFaithful.preimageIso_hom,
        Functor.FullyFaithful.map_preimage]
      apply ObjectProperty.hom_ext
      apply CommRingObjCat.hom_ext
      change f.hom.hom ≫ 𝟙 _ = 𝟙 _ ≫ f.hom.hom
      simp)
  counitIso := NatIso.ofComponents (counitAt P) (by
    intro X Y f
    apply ObjectProperty.hom_ext
    apply CommRingObjCat.hom_ext
    change f.hom.hom ≫ 𝟙 _ = 𝟙 _ ≫ f.hom.hom
    simp)
  functor_unitIso_comp X := by
    change (F[P]).map ((fullyFaithful P).preimage ((counitAt P ((F[P]).obj X)).inv)) ≫
      (counitAt P ((F[P]).obj X)).hom = 𝟙 _
    exact (congrArg (· ≫ (counitAt P ((F[P]).obj X)).hom)
      ((fullyFaithful P).map_preimage _)).trans (counitAt P ((F[P]).obj X)).inv_hom_id

omit [P.IsMonoidal] in
/-- For an adjunction whose unit-fixed carriers contain the terminal object and are
closed under binary products, the commutative ring objects in the fixed category
are equivalent to the ambient ring objects with unit-fixed carriers. The unit and
counit of this equivalence have identity maps on the ambient carriers. -/
def _root_.CategoryTheory.Adjunction.fixedCoefficientRingEquivalence
    {D : Type*} [Category* D] {F : C ⥤ D} {G : D ⥤ C} (q : F ⊣ G)
    [q.toMonad.fixedPointProperty.IsMonoidal] :
    CommRingObjCat q.toMonad.FixedPoints ≌
      FullSubcategory (Q[q.toMonad.fixedPointProperty]) :=
  commRingCarrierEquivalence q.toMonad.fixedPointProperty

end CategoryTheory.ObjectProperty
