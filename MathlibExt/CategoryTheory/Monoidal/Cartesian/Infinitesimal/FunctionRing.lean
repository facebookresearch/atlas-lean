/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Monoidal.Ring

/-!
# Pointwise ring objects of functions

Let `X` be an object with a closed structure in a cartesian monoidal category `C`. The internal
hom `(ihom X).obj R`, the object of functions from `X` to `R`, carries the pointwise structure of
`R`: uncurrying identifies the generalized elements `T ⟶ (ihom X).obj R` with the morphisms
`X ⊗ T ⟶ R`, and sums, products, units and inverses are computed there:
`uncurry (f * g) = uncurry f * uncurry g`, `uncurry 1 = 1`, `uncurry (f + g) = uncurry f +
uncurry g`, `uncurry 0 = 0` and `uncurry (-f) = -uncurry f`. In this way `(ihom X).obj R` is a
monoid object, an additive group object, a ring object, or a commutative one, whenever `R` is.
These structures are scoped instances of `CategoryTheory.MonoidalClosed.Pointwise`, as Mathlib
scopes its transported structures on `F.obj X` in `CategoryTheory.Obj`; the pointwise monoid is
Mathlib's transported monoid for the finite-product monoidal structure of `ihom X`
(`monObjObj_eq_monObj`).

For a ring object `R`, the constant functions `const X R : R ⟶ (ihom X).obj R`, precomposition
`(pre h).app R` along `h : Y ⟶ X`, postcomposition `(ihom X).map φ` along a ring morphism `φ`,
and evaluation `evalAt p R` at a global element `p : 𝟙_ C ⟶ X` are ring morphisms; they are
recognized by `IsRingHom.of_comp`, which checks a ring morphism on generalized elements.

Only `Closed X` (and `Closed Y` for precomposition) is assumed: the category need not be monoidal
closed, and no limits are used.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open scoped AddMonObj MonObj RingObj

namespace CategoryTheory.MonoidalClosed

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

section Structures

variable (X : C) [Closed X] (R : C)

/-- For an object `X` with a closed structure and a monoid object `R`, the pointwise monoid
object structure on `(ihom X).obj R`: its unit is `curry 1` and its multiplication is
`curry (uncurry (fst _ _) * uncurry (snd _ _))`. It is a scoped instance of
`CategoryTheory.MonoidalClosed.Pointwise`. -/
@[instance_reducible]
def monObj [MonObj R] : MonObj ((ihom X).obj R) :=
  MonObj.ofRepresentableBy _ ((tensorLeft X).op ⋙ yonedaMonObj R)
    ((ihom.adjunction X).representableBy R)

/-- For an object `X` with a closed structure and an additive group object `R`, the pointwise
additive group object structure on `(ihom X).obj R`: its zero is `curry 0`, its addition is
`curry (uncurry (fst _ _) + uncurry (snd _ _))` and its negation is `curry (-uncurry (𝟙 _))`. It
is a scoped instance of `CategoryTheory.MonoidalClosed.Pointwise`. -/
@[instance_reducible]
def addGrpObj [AddGrpObj R] : AddGrpObj ((ihom X).obj R) :=
  AddGrpObj.ofRepresentableBy _ ((tensorLeft X).op ⋙ yonedaAddGrpObj R)
    ((ihom.adjunction X).representableBy R)

scoped[CategoryTheory.MonoidalClosed.Pointwise] attribute [instance] monObj addGrpObj

open scoped CategoryTheory.MonoidalClosed.Pointwise

variable {X R}

/-- Uncurrying sends the pointwise product of generalized elements `f g : T ⟶ (ihom X).obj R` to
the product `uncurry f * uncurry g` in the monoid `X ⊗ T ⟶ R`. -/
@[simp]
theorem uncurry_mul [MonObj R] {T : C} (f g : T ⟶ (ihom X).obj R) :
    uncurry (f * g) = uncurry f * uncurry g :=
  ((yonedaMonObjIsoOfRepresentableBy _ ((tensorLeft X).op ⋙ yonedaMonObj R)
    ((ihom.adjunction X).representableBy R)).hom.app (op T)).hom.map_mul f g

/-- Uncurrying sends the unit of `T ⟶ (ihom X).obj R` to the unit of `X ⊗ T ⟶ R`. -/
@[simp]
theorem uncurry_one [MonObj R] (T : C) : uncurry (1 : T ⟶ (ihom X).obj R) = 1 :=
  ((yonedaMonObjIsoOfRepresentableBy _ ((tensorLeft X).op ⋙ yonedaMonObj R)
    ((ihom.adjunction X).representableBy R)).hom.app (op T)).hom.map_one

/-- Uncurrying sends the pointwise sum of generalized elements `f g : T ⟶ (ihom X).obj R` to the
sum `uncurry f + uncurry g` in the group `X ⊗ T ⟶ R`. -/
@[simp]
theorem uncurry_add [AddGrpObj R] {T : C} (f g : T ⟶ (ihom X).obj R) :
    uncurry (f + g) = uncurry f + uncurry g :=
  ((yonedaAddGrpObjIsoOfRepresentableBy _ ((tensorLeft X).op ⋙ yonedaAddGrpObj R)
    ((ihom.adjunction X).representableBy R)).hom.app (op T)).hom.map_add f g

/-- Uncurrying sends the zero of `T ⟶ (ihom X).obj R` to the zero of `X ⊗ T ⟶ R`. -/
@[simp]
theorem uncurry_zero [AddGrpObj R] (T : C) : uncurry (0 : T ⟶ (ihom X).obj R) = 0 :=
  ((yonedaAddGrpObjIsoOfRepresentableBy _ ((tensorLeft X).op ⋙ yonedaAddGrpObj R)
    ((ihom.adjunction X).representableBy R)).hom.app (op T)).hom.map_zero

/-- Uncurrying sends the pointwise negative of `f : T ⟶ (ihom X).obj R` to `-uncurry f`. -/
@[simp]
theorem uncurry_neg [AddGrpObj R] {T : C} (f : T ⟶ (ihom X).obj R) :
    uncurry (-f) = -uncurry f :=
  eq_neg_of_add_eq_zero_left (by rw [← uncurry_add, neg_add_cancel, uncurry_zero])

/-- Uncurrying sends the pointwise difference of `f g : T ⟶ (ihom X).obj R` to
`uncurry f - uncurry g`. -/
@[simp]
theorem uncurry_sub [AddGrpObj R] {T : C} (f g : T ⟶ (ihom X).obj R) :
    uncurry (f - g) = uncurry f - uncurry g := by
  rw [sub_eq_add_neg, uncurry_add, uncurry_neg, ← sub_eq_add_neg]

end Structures

open scoped CategoryTheory.MonoidalClosed.Pointwise

section Commutative

variable [BraidedCategory C] (X : C) [Closed X] (R : C)

/-- For a commutative additive group object `R`, the pointwise addition on `(ihom X).obj R` is
commutative. -/
theorem isCommAddMonObj [AddGrpObj R] [IsCommAddMonObj R] :
    IsCommAddMonObj ((ihom X).obj R) :=
  (isCommAddMonObj_iff_isAddCommutative _).2 fun _ ↦ ⟨⟨fun f g ↦ uncurry_injective (by
    rw [uncurry_add, uncurry_add]
    exact ((isCommAddMonObj_iff_isAddCommutative R).1 inferInstance _).is_comm.comm _ _)⟩⟩

/-- For a commutative monoid object `R`, the pointwise multiplication on `(ihom X).obj R` is
commutative. -/
theorem isCommMonObj [MonObj R] [IsCommMonObj R] : IsCommMonObj ((ihom X).obj R) :=
  (isCommMonObj_iff_isMulCommutative _).2 fun _ ↦ ⟨⟨fun f g ↦ uncurry_injective (by
    rw [uncurry_mul, uncurry_mul]
    exact ((isCommMonObj_iff_isMulCommutative R).1 inferInstance _).is_comm.comm _ _)⟩⟩

scoped[CategoryTheory.MonoidalClosed.Pointwise] attribute [instance] isCommAddMonObj isCommMonObj

/-- For a ring object `R`, the pointwise ring object structure on `(ihom X).obj R`, whose additive
group is `addGrpObj X R` and whose monoid is `monObj X R`. It is a scoped instance of
`CategoryTheory.MonoidalClosed.Pointwise`. -/
@[instance_reducible]
def ringObj [RingObj R] : RingObj ((ihom X).obj R) where
  mul_add := (mul_add_iff _).2 fun _ a b c ↦ uncurry_injective (by
    simp only [uncurry_mul, uncurry_add, mul_add])
  add_mul := (add_mul_iff _).2 fun _ a b c ↦ uncurry_injective (by
    simp only [uncurry_mul, uncurry_add, add_mul])

scoped[CategoryTheory.MonoidalClosed.Pointwise] attribute [instance] ringObj

/-- For a commutative ring object `R`, the pointwise ring object `(ihom X).obj R` is
commutative. It is a scoped instance of `CategoryTheory.MonoidalClosed.Pointwise`. -/
@[instance_reducible]
def commRingObj [CommRingObj R] : CommRingObj ((ihom X).obj R) where

scoped[CategoryTheory.MonoidalClosed.Pointwise] attribute [instance] commRingObj

end Commutative

section Transported

variable (X : C) [Closed X] (R : C)

/-- The pointwise monoid `monObj X R` on `(ihom X).obj R` is Mathlib's transported monoid
`Functor.monObjObj` for the finite-product monoidal structure
`Functor.Monoidal.ofChosenFiniteProducts (ihom X)` of the right adjoint `ihom X`. -/
theorem monObjObj_eq_monObj [MonObj R] :
    letI : (ihom X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts (ihom X)
    (Functor.monObjObj (F := ihom X) (X := R) : MonObj ((ihom X).obj R)) = monObj X R := by
  let : (ihom X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts (ihom X)
  have hμ : uncurry (Functor.LaxMonoidal.μ (ihom X) R R) =
      lift (uncurry (fst ((ihom X).obj R) ((ihom X).obj R)))
        (uncurry (snd ((ihom X).obj R) ((ihom X).obj R))) := by
    ext
    · rw [lift_fst, ← uncurry_natural_right, Functor.Monoidal.μ_fst]
    · rw [lift_snd, ← uncurry_natural_right, Functor.Monoidal.μ_snd]
  have hmul : (MonObj.mul : (ihom X).obj R ⊗ (ihom X).obj R ⟶ (ihom X).obj R) =
      fst ((ihom X).obj R) ((ihom X).obj R) * snd ((ihom X).obj R) ((ihom X).obj R) := by
    rw [Hom.mul_def, lift_fst_snd, Category.id_comp]
  ext
  apply uncurry_injective
  rw [hmul, uncurry_mul, Hom.mul_def]
  change uncurry (Functor.LaxMonoidal.μ (ihom X) R R ≫ (ihom X).map MonObj.mul) = _
  rw [uncurry_natural_right, hμ]

end Transported

/-- A morphism `f : M ⟶ N` of ring objects is a ring morphism as soon as composition with `f`
preserves `1`, `0`, products and sums of generalized elements: `1 ≫ f = 1`, `0 ≫ f = 0`,
`(a * b) ≫ f = (a ≫ f) * (b ≫ f)` and `(a + b) ≫ f = (a ≫ f) + (b ≫ f)` for all
`a b : T ⟶ M`. -/
theorem _root_.CategoryTheory.IsRingHom.of_comp [BraidedCategory C] {M N : C} [RingObj M]
    [RingObj N] (f : M ⟶ N) (h1 : ∀ T : C, (1 : T ⟶ M) ≫ f = 1)
    (h0 : ∀ T : C, (0 : T ⟶ M) ≫ f = 0)
    (hmul : ∀ {T : C} (a b : T ⟶ M), (a * b) ≫ f = (a ≫ f) * (b ≫ f))
    (hadd : ∀ {T : C} (a b : T ⟶ M), (a + b) ≫ f = (a ≫ f) + (b ≫ f)) : IsRingHom f where
  one_hom := by simpa only [Hom.one_def, toUnit_unit, Category.id_comp] using h1 (𝟙_ C)
  mul_hom := by
    have h := hmul (fst M M) (snd M M)
    rw [Hom.mul_def, lift_fst_snd, Category.id_comp] at h
    rw [h, Hom.mul_def, lift_fst_comp_snd_comp]
  zero_hom := by simpa only [Hom.zero_def, toUnit_unit, Category.id_comp] using h0 (𝟙_ C)
  add_hom := by
    have h := hadd (fst M M) (snd M M)
    rw [Hom.add_def, lift_fst_snd, Category.id_comp] at h
    rw [h, Hom.add_def, lift_fst_comp_snd_comp]

section Constants

variable (X : C) [Closed X] (R : C)

/-- The constant-function morphism `R ⟶ (ihom X).obj R`: the transpose `curry (snd X R)` of the
projection `X ⊗ R ⟶ R`, which sends `r` to the function `x ↦ r`. -/
def const : R ⟶ (ihom X).obj R :=
  curry (snd X R)

variable {X R} in
/-- A generalized element `r : T ⟶ R` gives the function `x ↦ r` with parameters `T`:
`uncurry (r ≫ const X R) = snd X T ≫ r`. -/
@[simp]
theorem uncurry_comp_const {T : C} (r : T ⟶ R) : uncurry (r ≫ const X R) = snd X T ≫ r := by
  rw [const, uncurry_natural_left, uncurry_curry, whiskerLeft_snd]

end Constants

section Evaluation

variable {X : C} [Closed X]

/-- Evaluation `(ihom X).obj R ⟶ R` at a global element `p : 𝟙_ C ⟶ X`: the composite
`lift (toUnit _ ≫ p) (𝟙 _) ≫ (ihom.ev X).app R`, which sends `f` to `f p`. -/
def evalAt (p : 𝟙_ C ⟶ X) (R : C) : (ihom X).obj R ⟶ R :=
  lift (toUnit _ ≫ p) (𝟙 _) ≫ (ihom.ev X).app R

/-- Evaluating a generalized element `f : T ⟶ (ihom X).obj R` at the global element `p` is
`lift (toUnit T ≫ p) (𝟙 T) ≫ uncurry f`, the value of `uncurry f` at `p` with parameters `T`. -/
theorem comp_evalAt (p : 𝟙_ C ⟶ X) {R T : C} (f : T ⟶ (ihom X).obj R) :
    f ≫ evalAt p R = lift (toUnit T ≫ p) (𝟙 T) ≫ uncurry f := by
  rw [evalAt, uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp, ← Category.assoc, comp_lift,
    Category.comp_id, ← Category.assoc, toUnit_unique (f ≫ toUnit _) (toUnit T)]

end Evaluation

section Morphisms

variable [BraidedCategory C] (X : C) [Closed X] (R : C) [RingObj R]

/-- The ring isomorphism `uncurry : (T ⟶ (ihom X).obj R) ≃+* (X ⊗ T ⟶ R)` from the pointwise
ring of a ring object `R`, with inverse `curry`. -/
@[simps]
def uncurryRingEquiv (T : C) : (T ⟶ (ihom X).obj R) ≃+* (X ⊗ T ⟶ R) where
  toFun := uncurry
  invFun := curry
  left_inv := curry_uncurry
  right_inv := uncurry_curry
  map_mul' := uncurry_mul
  map_add' := uncurry_add

/-- The constant functions form a ring morphism `R ⟶ (ihom X).obj R`. -/
instance : IsRingHom (const X R) :=
  IsRingHom.of_comp _ (fun _ ↦ uncurry_injective (by simp))
    (fun _ ↦ uncurry_injective (by simp)) (fun _ _ ↦ uncurry_injective (by simp [MonObj.comp_mul]))
    (fun _ _ ↦ uncurry_injective (by simp [AddMonObj.comp_add]))

/-- Precomposition `(pre h).app R : (ihom X).obj R ⟶ (ihom Y).obj R` along `h : Y ⟶ X`, which
sends `f` to `f ∘ h`, is a ring morphism. -/
instance {Y : C} [Closed Y] (h : Y ⟶ X) : IsRingHom ((pre h).app R) :=
  IsRingHom.of_comp _ (fun _ ↦ uncurry_injective (by simp [uncurry_pre_app, MonObj.comp_one]))
    (fun _ ↦ uncurry_injective (by simp [uncurry_pre_app, AddMonObj.comp_zero]))
    (fun _ _ ↦ uncurry_injective (by simp [uncurry_pre_app, MonObj.comp_mul]))
    (fun _ _ ↦ uncurry_injective (by simp [uncurry_pre_app, AddMonObj.comp_add]))

/-- Postcomposition `(ihom X).map φ` with a ring morphism `φ : R ⟶ S`, which sends `f` to
`φ ∘ f`, is a ring morphism. -/
instance {S : C} [RingObj S] (φ : R ⟶ S) [IsRingHom φ] : IsRingHom ((ihom X).map φ) :=
  IsRingHom.of_comp _ (fun _ ↦ uncurry_injective (by simp [uncurry_natural_right]))
    (fun _ ↦ uncurry_injective (by simp [uncurry_natural_right]))
    (fun _ _ ↦ uncurry_injective (by simp [uncurry_natural_right, MonObj.mul_comp]))
    (fun _ _ ↦ uncurry_injective (by simp [uncurry_natural_right, AddMonObj.add_comp]))

/-- Evaluation at a global element `p : 𝟙_ C ⟶ X` is a ring morphism `(ihom X).obj R ⟶ R`. -/
instance (p : 𝟙_ C ⟶ X) : IsRingHom (evalAt p R) :=
  IsRingHom.of_comp _ (fun _ ↦ by rw [comp_evalAt, uncurry_one, MonObj.comp_one])
    (fun _ ↦ by rw [comp_evalAt, uncurry_zero, AddMonObj.comp_zero])
    (fun _ _ ↦ by rw [comp_evalAt, comp_evalAt, comp_evalAt, uncurry_mul, MonObj.comp_mul])
    (fun _ _ ↦ by rw [comp_evalAt, comp_evalAt, comp_evalAt, uncurry_add, AddMonObj.comp_add])

end Morphisms

end CategoryTheory.MonoidalClosed
