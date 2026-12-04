/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.CategoryTheory.Monoidal.Cartesian.CommMon_

/-!
# Representable presheaves of rings

For a ring-valued presheaf with an actual `RepresentableBy R` datum, addition, zero and negation
are those of the native represented additive group; multiplication and unit are those of the
native represented monoid. Distributivity is transported through the representation. Scalar
commutativity is not required. The value universe of the represented presheaf is independent of the
category's object and morphism universes; for presheaves valued in the morphism universe, the
ring-valued Yoneda comparison uses the original representation in both directions.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open scoped AddMonObj MonObj RingObj CommRingObj

namespace CategoryTheory

universe w v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

namespace RingObj

/-- A ring-valued presheaf `F` represented by `R` in a braided Cartesian category gives `R` its
native internal ring. Addition is `α⁻¹(α(fst)+α(snd))`, multiplication is
`α⁻¹(α(fst)*α(snd))`, zero and unit are the represented zero and unit, and negation is the
represented negation. These satisfy the additive-group, commutativity, monoid and two
distributivity laws. The presheaf value universe is independent of the category universes. -/
@[reducible]
def ofRepresentableBy (R : C) (F : Cᵒᵖ ⥤ RingCat.{w})
    (α : (F ⋙ forget _).RepresentableBy R) : RingObj R := by
  letI : AddGrpObj R := AddGrpObj.ofRepresentableBy R
    (F ⋙ forget₂ RingCat AddCommGrpCat ⋙ forget₂ AddCommGrpCat AddGrpCat) α
  have hadd : σ[R] = α.homEquiv'.symm
      (α.homEquiv' (fst R R) + α.homEquiv' (snd R R)) := rfl
  letI : IsCommAddMonObj R := by
    constructor
    simp_rw [hadd, ← α.homEquiv'.apply_eq_iff_eq, α.homEquiv'_comp,
      Equiv.apply_symm_apply, map_add, ← α.homEquiv'_comp, op_tensorObj,
      braiding_hom_fst, braiding_hom_snd, _root_.add_comm]
  letI : MonObj R := MonObj.ofRepresentableBy R
    (F ⋙ forget₂ RingCat SemiRingCat ⋙ forget₂ SemiRingCat MonCat) α
  have hmul : μ[R] = α.homEquiv'.symm
      (α.homEquiv' (fst R R) * α.homEquiv' (snd R R)) := rfl
  have hαadd {X : C} (a b : X ⟶ R) :
      α.homEquiv' (a + b) = α.homEquiv' a + α.homEquiv' b := by
    change α.homEquiv' (lift a b ≫ σ[R]) = _
    rw [hadd, α.homEquiv'_comp, Equiv.apply_symm_apply, map_add,
      ← α.homEquiv'_comp, lift_fst, ← α.homEquiv'_comp, lift_snd]
  have hαmul {X : C} (a b : X ⟶ R) :
      α.homEquiv' (a * b) = α.homEquiv' a * α.homEquiv' b := by
    change α.homEquiv' (lift a b ≫ μ[R]) = _
    rw [hmul, α.homEquiv'_comp, Equiv.apply_symm_apply, map_mul,
      ← α.homEquiv'_comp, lift_fst, ← α.homEquiv'_comp, lift_snd]
  exact
    { toAddGrpObj := inferInstance
      toIsCommAddMonObj := inferInstance
      toMonObj := inferInstance
      mul_add := (mul_add_iff R).2 fun _ a b c ↦ by
        apply α.homEquiv'.injective
        simp only [hαmul, hαadd, _root_.mul_add]
      add_mul := (add_mul_iff R).2 fun _ a b c ↦ by
        apply α.homEquiv'.injective
        simp only [hαmul, hαadd, _root_.add_mul] }

/-- For a ring presheaf `F` represented by `R` in a braided Cartesian category, the representing
bijection preserves addition for the ring `ofRepresentableBy R F α`: `α(x+y)=α(x)+α(y)` at every
parameter object. -/
lemma homEquiv_add (R : C) (F : Cᵒᵖ ⥤ RingCat.{w})
    (α : (F ⋙ forget _).RepresentableBy R) {X : C} (a b : X ⟶ R) :
    letI := ofRepresentableBy R F α
    α.homEquiv' (a + b) = α.homEquiv' a + α.homEquiv' b := by
  let := ofRepresentableBy R F α
  change α.homEquiv' (lift a b ≫ σ[R]) = _
  rw [show σ[R] = α.homEquiv'.symm
      (α.homEquiv' (fst R R) + α.homEquiv' (snd R R)) from rfl,
    α.homEquiv'_comp, Equiv.apply_symm_apply, map_add,
    ← α.homEquiv'_comp, lift_fst, ← α.homEquiv'_comp, lift_snd]

/-- For a ring presheaf `F` represented by `R` in a braided Cartesian category, the representing
bijection preserves multiplication for the constructed ring: `α(x*y)=α(x)*α(y)` at every
parameter object. -/
lemma homEquiv_mul (R : C) (F : Cᵒᵖ ⥤ RingCat.{w})
    (α : (F ⋙ forget _).RepresentableBy R) {X : C} (a b : X ⟶ R) :
    letI := ofRepresentableBy R F α
    α.homEquiv' (a * b) = α.homEquiv' a * α.homEquiv' b := by
  let := ofRepresentableBy R F α
  change α.homEquiv' (lift a b ≫ μ[R]) = _
  rw [show μ[R] = α.homEquiv'.symm
      (α.homEquiv' (fst R R) * α.homEquiv' (snd R R)) from rfl,
    α.homEquiv'_comp, Equiv.apply_symm_apply, map_mul,
    ← α.homEquiv'_comp, lift_fst, ← α.homEquiv'_comp, lift_snd]

/-- For a ring presheaf `F` represented by `R` in a braided Cartesian category, the representing
bijection sends the unit `1 : X ⟶ R` of the constructed ring to `1 : F.obj (op X)`. -/
lemma homEquiv_one (R : C) (F : Cᵒᵖ ⥤ RingCat.{w})
    (α : (F ⋙ forget _).RepresentableBy R) (X : C) :
    letI := ofRepresentableBy R F α
    α.homEquiv' (1 : X ⟶ R) = 1 := by
  let := ofRepresentableBy R F α
  rw [Hom.one_def, α.homEquiv'_comp]
  change F.map (toUnit X).op (α.homEquiv' (α.homEquiv'.symm 1)) = 1
  rw [Equiv.apply_symm_apply, map_one]

/-- For a ring-valued presheaf `F` represented by `R` in a braided Cartesian category, the
bijection at `X` is a ring equivalence `(X ⟶ R) ≃+* F.obj (op X)`. It has forward map
`α.homEquiv'` and inverse `α.homEquiv'.symm`, for the constructed native ring on `R`. -/
def homRingEquiv (R : C) (F : Cᵒᵖ ⥤ RingCat.{w})
    (α : (F ⋙ forget _).RepresentableBy R) (X : C) :
    letI := ofRepresentableBy R F α
    (X ⟶ R) ≃+* F.obj (op X) := by
  letI := ofRepresentableBy R F α
  exact
    { toEquiv := α.homEquiv'
      map_add' := homEquiv_add R F α
      map_mul' := homEquiv_mul R F α }

/-- When `F` has values in the morphism universe and represents `R`, its ring-valued Yoneda
comparison has forward component `α.homEquiv'` and inverse `α.homEquiv'.symm`. Restrictions
commute with these components by the `RepresentableBy` naturality law. -/
def yonedaIso (R : C) (F : Cᵒᵖ ⥤ RingCat.{v})
    (α : (F ⋙ forget _).RepresentableBy R) :
    letI := ofRepresentableBy R F α
    yonedaRingObj R ≅ F := by
  letI := ofRepresentableBy R F α
  exact NatIso.ofComponents
    (fun X ↦ (homRingEquiv R F α X.unop).toRingCatIso)
    (fun f ↦ RingCat.hom_ext (RingHom.ext (α.homEquiv_unop_comp f)))

end RingObj

namespace CommRingObj

/-- A commutative ring-valued presheaf `F` represented by `R` in a braided Cartesian category
gives the native represented ring on `R` commutative multiplication. Its operations are those
of `RingObj.ofRepresentableBy R (F ⋙ forget₂ CommRingCat RingCat) α`. -/
@[reducible]
def ofRepresentableBy (R : C) (F : Cᵒᵖ ⥤ CommRingCat.{w})
    (α : (F ⋙ forget _).RepresentableBy R) : CommRingObj R := by
  letI := RingObj.ofRepresentableBy R (F ⋙ forget₂ CommRingCat RingCat) α
  letI : IsCommMonObj R :=
    IsCommMonObj.ofRepresentableBy R (F ⋙ forget₂ CommRingCat CommMonCat) α
  exact { toRingObj := inferInstance, toIsCommMonObj := inferInstance }

/-- For a commutative ring presheaf represented by `R` in a braided Cartesian category, with
values in the morphism universe, its commutative-ring-valued Yoneda comparison has forward
component `α.homEquiv'` and inverse `α.homEquiv'.symm`, commuting with every restriction. -/
def yonedaIso (R : C) (F : Cᵒᵖ ⥤ CommRingCat.{v})
    (α : (F ⋙ forget _).RepresentableBy R) :
    letI := ofRepresentableBy R F α
    yonedaCommRingObj R ≅ F := by
  letI := ofRepresentableBy R F α
  exact NatIso.ofComponents
    (fun X ↦ RingEquiv.toCommRingCatIso (show (X.unop ⟶ R) ≃+* F.obj X from
      RingObj.homRingEquiv R (F ⋙ forget₂ CommRingCat RingCat) α X.unop))
    (fun f ↦ CommRingCat.hom_ext (RingHom.ext (α.homEquiv_unop_comp f)))

/-- Bundle the native internal commutative ring on `R` represented by a commutative-ring
presheaf `F` in a braided Cartesian category. The carrier remains `R`; the value universe is
independent of both category universes, and its operations are those of `ofRepresentableBy`. -/
@[simps! X]
def catOfRepresentableBy (R : C) (F : Cᵒᵖ ⥤ CommRingCat.{w})
    (α : (F ⋙ forget _).RepresentableBy R) : CommRingObjCat C where
  X := R
  commRingObj := ofRepresentableBy R F α

end CommRingObj

end CategoryTheory
