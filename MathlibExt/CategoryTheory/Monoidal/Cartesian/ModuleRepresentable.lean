/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Module
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.RingRepresentable
public import Mathlib.Algebra.Category.ModuleCat.Presheaf

/-!
# Represented module presheaves

A module presheaf over a represented ring presheaf supplies an internal module on its representing
carrier. The scalar action is determined by the two representations at `R ⊗ M`, and addition is
the native represented additive group. The unit, associativity and both distributivity laws are
transported through the representing bijections. No commutativity of the scalar ring, closed
structure, sheaf condition or additional limit is required. The ring and module value universes
are independent of each other and of the category universes.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open scoped AddMonObj MonObj RingObj ModuleObj

namespace CategoryTheory.ModuleObj

universe wM wR v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R M : C) (A : Cᵒᵖ ⥤ RingCat.{wR}) (P : PresheafOfModules.{wM} A)
  (α : (A ⋙ forget RingCat).RepresentableBy R)
  (β : (P.presheaf ⋙ forget Ab).RepresentableBy M)

omit [BraidedCategory C] in
/-- For a represented ring presheaf `A` and a represented `A`-module presheaf `P`, the scalar
arrow `R ⊗ M ⟶ M` is `β⁻¹(α(fst R M) • β(snd R M))`. This requires only chosen Cartesian
products and the two actual representations, with independently sized scalar and module values. -/
def representedScalarAction : R ⊗ M ⟶ M :=
  β.homEquiv'.symm (α.homEquiv' (fst R M) • β.homEquiv' (snd R M))

omit [BraidedCategory C] in
/-- For the two representations of `A` and `P` in a Cartesian category, the represented action
has value `β(lift r x ≫ representedScalarAction) = α(r) • β(x)` at every parameter object.
Both value universes are independent. -/
lemma homEquiv_representedScalarAction {X : C} (r : X ⟶ R) (x : X ⟶ M) :
    β.homEquiv' (lift r x ≫ representedScalarAction R M A P α β) =
      α.homEquiv' r • β.homEquiv' x := by
  have hmap {Y Z : Cᵒᵖ} (f : Y ⟶ Z) (a : A.obj Y) (m : P.presheaf.obj Y) :
      P.presheaf.map f (a • m) = A.map f a • P.presheaf.map f m :=
    P.map_smul f a m
  rw [representedScalarAction, β.homEquiv'_comp, Equiv.apply_symm_apply, hmap,
    ← α.homEquiv'_comp, ← β.homEquiv'_comp, lift_fst, lift_snd]

/-- For ring and module presheaves `A,P` represented by `R,M` in a braided Cartesian category,
`M` has native internal module structure over `RingObj.ofRepresentableBy R A α`. Addition,
zero and negation are those of the represented additive group. Its scalar arrow is
`β⁻¹(α(fst R M) • β(snd R M))`, with unit and associativity and both vector and scalar
distributivity laws. Scalar and module value universes are independent; the ring need not
commute. -/
@[reducible]
def ofRepresentableBy :
    letI := RingObj.ofRepresentableBy R A α
    ModuleObj R M := by
  letI := RingObj.ofRepresentableBy R A α
  letI : AddGrpObj M := AddGrpObj.ofRepresentableBy M
    (P.presheaf ⋙ forget₂ AddCommGrpCat AddGrpCat) β
  have hadd : σ[M] = β.homEquiv'.symm
      (β.homEquiv' (fst M M) + β.homEquiv' (snd M M)) := rfl
  letI : IsCommAddMonObj M := by
    constructor
    simp_rw [hadd, ← β.homEquiv'.apply_eq_iff_eq, β.homEquiv'_comp,
      Equiv.apply_symm_apply, map_add, ← β.homEquiv'_comp, op_tensorObj,
      braiding_hom_fst, braiding_hom_snd, _root_.add_comm]
  have hβadd {X : C} (x y : X ⟶ M) :
      β.homEquiv' (x + y) = β.homEquiv' x + β.homEquiv' y := by
    change β.homEquiv' (lift x y ≫ σ[M]) = _
    rw [hadd, β.homEquiv'_comp, Equiv.apply_symm_apply, map_add,
      ← β.homEquiv'_comp, lift_fst, ← β.homEquiv'_comp, lift_snd]
  letI : ModObj R M :=
    { smul := representedScalarAction R M A P α β
      one_smul := by
        apply β.homEquiv'.injective
        change β.homEquiv' ((η[R] ▷ M) ≫ representedScalarAction R M A P α β) =
          β.homEquiv' (λ_ M).hom
        rw [← lift_comp_fst_snd (η[R] ▷ M), homEquiv_representedScalarAction,
          whiskerRight_fst, whiskerRight_snd]
        have hr : fst (𝟙_ C) M ≫ η[R] = (1 : (𝟙_ C) ⊗ M ⟶ R) := by
          rw [Hom.one_def]
          congr 1
          apply toUnit_unique
        rw [hr, RingObj.homEquiv_one, one_smul, leftUnitor_hom]
      mul_smul := by
        apply β.homEquiv'.injective
        change β.homEquiv' ((μ[R] ▷ M) ≫ representedScalarAction R M A P α β) =
          β.homEquiv' ((α_ R R M).hom ≫ (R ◁ representedScalarAction R M A P α β) ≫
            representedScalarAction R M A P α β)
        have hl := homEquiv_representedScalarAction R M A P α β
          ((μ[R] ▷ M) ≫ fst R M) ((μ[R] ▷ M) ≫ snd R M)
        rw [lift_comp_fst_snd] at hl
        let q := (α_ R R M).hom ≫ (R ◁ representedScalarAction R M A P α β)
        have hr := homEquiv_representedScalarAction R M A P α β
          (q ≫ fst R M) (q ≫ snd R M)
        rw [lift_comp_fst_snd] at hr
        have hi := homEquiv_representedScalarAction R M A P α β
          (((α_ R R M).hom ≫ snd R (R ⊗ M)) ≫ fst R M)
          (((α_ R R M).hom ≫ snd R (R ⊗ M)) ≫ snd R M)
        rw [lift_comp_fst_snd] at hi
        have hm := RingObj.homEquiv_mul R A α
          (fst (R ⊗ R) M ≫ fst R R) (fst (R ⊗ R) M ≫ snd R R)
        change α.homEquiv' (lift (fst (R ⊗ R) M ≫ fst R R)
          (fst (R ⊗ R) M ≫ snd R R) ≫ μ[R]) = _ at hm
        rw [lift_comp_fst_snd] at hm
        rw [← Category.assoc]
        change _ = β.homEquiv' (q ≫ representedScalarAction R M A P α β)
        rw [hl, hr]
        simp only [q, whiskerRight_fst, whiskerRight_snd, whiskerLeft_fst, whiskerLeft_snd,
          associator_hom_fst, associator_hom_snd_fst, associator_hom_snd_snd,
          Category.assoc] at hm hi ⊢
        rw [hm, hi]
        exact mul_smul _ _ _ }
  have hsmul {X : C} (r : X ⟶ R) (x : X ⟶ M) :
      β.homEquiv' (r • x) = α.homEquiv' r • β.homEquiv' x :=
    homEquiv_representedScalarAction R M A P α β r x
  exact
    { toAddGrpObj := inferInstance
      toIsCommAddMonObj := inferInstance
      toModObj := inferInstance
      smul_add := (smul_add_iff R M).2 fun _ r x y ↦ by
        apply β.homEquiv'.injective
        rw [hsmul, hβadd, hβadd, hsmul, hsmul, _root_.smul_add]
      add_smul := (add_smul_iff R M).2 fun _ r s x ↦ by
        apply β.homEquiv'.injective
        rw [hsmul, RingObj.homEquiv_add, hβadd, hsmul, hsmul, _root_.add_smul] }

/-- For `A,P` represented by `R,M` in a braided Cartesian category, the bundled module has
carrier `M`, represented native addition and action `β⁻¹(α(fst) • β(snd))`, over the native
represented ring on `R`. Its data retain the supplied representations and their value universes. -/
@[implicit_reducible]
def catOfRepresentableBy :
    letI := RingObj.ofRepresentableBy R A α
    ModuleObjCat R :=
  letI := RingObj.ofRepresentableBy R A α
  { X := M, moduleObj := ofRepresentableBy R M A P α β }

/-- For represented ring and module presheaves in a braided Cartesian category, the module
representing bijection preserves vector addition for `ofRepresentableBy`: `β(x+y)=β(x)+β(y)`
at every parameter object. -/
lemma homEquiv_add {X : C} (x y : X ⟶ M) :
    letI := RingObj.ofRepresentableBy R A α
    letI := ofRepresentableBy R M A P α β
    β.homEquiv' (x + y) = β.homEquiv' x + β.homEquiv' y := by
  let := RingObj.ofRepresentableBy R A α
  let := ofRepresentableBy R M A P α β
  change β.homEquiv' (lift x y ≫ σ[M]) = _
  rw [show σ[M] = β.homEquiv'.symm
      (β.homEquiv' (fst M M) + β.homEquiv' (snd M M)) from rfl,
    β.homEquiv'_comp, Equiv.apply_symm_apply, map_add,
    ← β.homEquiv'_comp, lift_fst, ← β.homEquiv'_comp, lift_snd]

/-- For represented ring and module presheaves in a braided Cartesian category, the module
representing bijection is semilinear over the scalar representing bijection:
`β(r • x) = α(r) • β(x)` at every parameter object, for the constructed internal module. -/
lemma homEquiv_smul {X : C} (r : X ⟶ R) (x : X ⟶ M) :
    letI := RingObj.ofRepresentableBy R A α
    letI := ofRepresentableBy R M A P α β
    β.homEquiv' (r • x) = α.homEquiv' r • β.homEquiv' x := by
  let := RingObj.ofRepresentableBy R A α
  let := ofRepresentableBy R M A P α β
  exact homEquiv_representedScalarAction R M A P α β r x

/-- For `A,P` represented by `R,M` in a braided Cartesian category, the bijection at `X` is a
semilinear equivalence over the ring equivalence `RingObj.homRingEquiv R A α X`, for the
constructed internal module. Its forward map is `β.homEquiv'`, inverse is `β.homEquiv'.symm`,
and inverse scalar map is the inverse ring equivalence. The value universes are independent. -/
def homSemilinearEquiv (X : C) :
    letI := RingObj.ofRepresentableBy R A α
    letI := ofRepresentableBy R M A P α β
    let eR := RingObj.homRingEquiv R A α X
    letI := RingHomInvPair.of_ringEquiv eR
    letI := RingHomInvPair.of_ringEquiv_symm eR
    LinearEquiv (σ' := (eR.symm : A.obj (op X) →+* (X ⟶ R)))
      (eR : (X ⟶ R) →+* A.obj (op X)) (X ⟶ M) (P.presheaf.obj (op X)) := by
  letI := RingObj.ofRepresentableBy R A α
  letI := ofRepresentableBy R M A P α β
  let eR := RingObj.homRingEquiv R A α X
  letI := RingHomInvPair.of_ringEquiv eR
  letI := RingHomInvPair.of_ringEquiv_symm eR
  exact
    { toFun := β.homEquiv'
      invFun := β.homEquiv'.symm
      left_inv := β.homEquiv'.left_inv
      right_inv := β.homEquiv'.right_inv
      map_add' := homEquiv_add R M A P α β
      map_smul' := homEquiv_smul R M A P α β }

end CategoryTheory.ModuleObj
