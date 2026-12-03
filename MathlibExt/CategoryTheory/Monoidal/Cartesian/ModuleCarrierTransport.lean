/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Module

/-!
# Internal modules with specified carrier operations

In a braided Cartesian category with an internal ring `R`, let `P` be an additive group object,
`M` an internal `R`-module, `e : P ≅ M.X` an isomorphism and `s : R ⊗ P ⟶ P` a scalar arrow.
The comparisons `σ[P] ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ σ[M.X]` and
`s ≫ e.hom = (R ◁ e.hom) ≫ γ[R,M.X]` give a module on the supplied group and scalar operations.
A `Grp C` input uses its product, identity and inverse as addition, zero and negation. The
comparison module isomorphism has carrier arrows `e.hom` and `e.inv` in its two directions.

Ordinary carrier transport uses Mathlib's `AddGrpObj.ofIso` and `ModObj.ofIso`. Its operations are
`zero = ζ[M.X] ≫ e.inv`, `add = (e.hom ⊗ₘ e.hom) ≫ σ[M.X] ≫ e.inv`,
`neg = e.hom ≫ AddGrpObj.neg ≫ e.inv` and
`smul = (R ◁ e.hom) ≫ γ[R,M.X] ≫ e.inv`. Isomorphism packaging satisfies
`isoOfCarrier (Iso.refl _) = Iso.refl _` and
`isoOfCarrier (e.trans f) = (isoOfCarrier e).trans (isoOfCarrier f)`.
No closedness, additional limits, or commutativity of the ring multiplication is assumed.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj MonoidalCategory RingObj ModuleObj

namespace CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

omit [BraidedCategory C] in
/-- In a Cartesian category, an arrow `f : P ⟶ N` from an additive monoid object to an additive
group object satisfying `σ[P] ≫ f = (f ⊗ₘ f) ≫ σ[N]` preserves both addition and zero:
`ζ[P] ≫ f = ζ[N]`. No commutativity or braiding is required. -/
lemma IsAddMonHom.ofAddHom {P N : C} [AddMonObj P] [AddGrpObj N] (f : P ⟶ N)
    (h : σ[P] ≫ f = (f ⊗ₘ f) ≫ σ[N]) : IsAddMonHom f where
  add_hom := h
  zero_hom := by
    let g : (𝟙_ C ⟶ P) →+ (𝟙_ C ⟶ N) := AddMonoidHom.mk' (fun x ↦ x ≫ f) (by
      intro x y
      change (lift x y ≫ σ[P]) ≫ f = lift (x ≫ f) (y ≫ f) ≫ σ[N]
      rw [Category.assoc, h, ← Category.assoc, lift_map])
    simpa only [g, AddMonoidHom.mk'_apply, Hom.zero_def, toUnit_unit, Category.id_comp]
      using g.map_zero

namespace ModuleObjCat

variable {R : C} [RingObj R]

/-- For internal `R`-modules `M,N` in a braided Cartesian category, a carrier isomorphism
`e : M.X ≅ N.X` whose forward arrow is `R`-linear gives `M ≅ N` with carriers `e.hom` and
`e.inv`. The inverse equations are `e.hom ≫ e.inv = 𝟙 M.X` and
`e.inv ≫ e.hom = 𝟙 N.X`; the inverse arrow is also `R`-linear. -/
@[simps]
def isoOfCarrier {M N : ModuleObjCat R} (e : M.X ≅ N.X) [linear : IsModuleObjHom R e.hom] :
    M ≅ N where
  hom := { hom := e.hom }
  inv := { hom := e.inv }
  hom_inv_id := Hom.ext e.hom_inv_id
  inv_hom_id := Hom.ext e.inv_hom_id

/-- For an internal `R`-module `M` in a braided Cartesian category, packaging the identity
carrier isomorphism gives the identity module isomorphism. -/
@[simp]
lemma isoOfCarrier_refl (M : ModuleObjCat R) :
    isoOfCarrier (linear := by change IsModuleObjHom R (𝟙 M.X); infer_instance)
      (Iso.refl M.X) = Iso.refl M := by
  ext
  rfl

/-- For internal `R`-modules `M,N,P` and carrier isomorphisms `e : M.X ≅ N.X`,
`f : N.X ≅ P.X` with `R`-linear forward arrows in a braided Cartesian category,
packaging `e.trans f` gives `(isoOfCarrier e).trans (isoOfCarrier f)`. -/
@[simp]
lemma isoOfCarrier_trans {M N P : ModuleObjCat R} (e : M.X ≅ N.X) (f : N.X ≅ P.X)
    [IsModuleObjHom R e.hom] [IsModuleObjHom R f.hom] :
    isoOfCarrier (linear := by change IsModuleObjHom R (e.hom ≫ f.hom); infer_instance)
      (e.trans f) = (isoOfCarrier e).trans (isoOfCarrier f) := by
  ext
  rfl

/-- For internal `R`-modules and an `R`-linear forward carrier isomorphism `e` in a braided
Cartesian category, forgetting the packaged module isomorphism recovers `e` in both directions. -/
@[simp]
lemma mapIso_isoOfCarrier {M N : ModuleObjCat R} (e : M.X ≅ N.X)
    [IsModuleObjHom R e.hom] : (forget R).mapIso (isoOfCarrier e) = e := by
  ext
  rfl

/-- In a braided Cartesian category with internal ring `R`, let `P` be an additive group object,
`M` an `R`-module, `e : P ≅ M.X` an isomorphism and `s : R ⊗ P ⟶ P` a scalar arrow.
If `σ[P] ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ σ[M.X]` and
`s ≫ e.hom = (R ◁ e.hom) ≫ γ[R,M.X]`, the supplied additive group and action `s` form an
`R`-module on `P`: addition is commutative, the action is unital and associative, and
`r • (x + y) = r • x + r • y`, `(r + t) • x = r • x + t • x` for every parameter object. -/
@[reducible]
def ofOriginalOperations (P : C) [AddGrpObj P] (M : ModuleObjCat R) (e : P ≅ M.X)
    (s : R ⊗ P ⟶ P)
    (hadd : σ[P] ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ σ[M.X])
    (hsmul : s ≫ e.hom = (R ◁ e.hom) ≫ γ[R,M.X]) : ModuleObjCat R :=
  { X := P
    moduleObj := by
      letI : IsAddMonHom e.hom := IsAddMonHom.ofAddHom e.hom hadd
      letI : IsMonHom (Iso.refl R).hom := by
        change IsMonHom (𝟙 R)
        infer_instance
      let T : ModObj R P := ModObj.ofIso (Iso.refl R) e.symm
      have hT : T.smul = s := by
        apply (cancel_mono e.hom).1
        rw [ModObj.ofIso_smul]
        simpa [MonoidalLeftAction.actionHom_def] using hsmul.symm
      let S : ModObj R P :=
        { smul := s
          one_smul := by
            let := T
            simpa only [hT] using (ModObj.one_smul (M := R) P)
          mul_smul := by
            let := T
            simpa only [hT] using (ModObj.mul_smul (M := R) P) }
      letI := S
      letI : IsModHom R e.hom := { smul_hom := hsmul }
      exact
        { toAddGrpObj := inferInstance
          toIsCommAddMonObj :=
            { add_comm := by
                apply (cancel_mono e.hom).1
                simp only [Category.assoc, hadd]
                rw [← Category.assoc, ← BraidedCategory.braiding_naturality]
                simp only [Category.assoc, IsCommAddMonObj.add_comm] }
          toModObj := S
          smul_add := by
            apply (smul_add_iff R P).mpr
            intro A r x y
            apply (cancel_mono e.hom).1
            simp only [IsModHom.map_smul, AddMonObj.add_comp]
            exact _root_.smul_add r (x ≫ e.hom) (y ≫ e.hom)
          add_smul := by
            apply (add_smul_iff R P).mpr
            intro A r t x
            apply (cancel_mono e.hom).1
            simp only [IsModHom.map_smul, AddMonObj.add_comp]
            exact _root_.add_smul r t (x ≫ e.hom) } }

/-- In a braided Cartesian category, for an additive group `P`, an internal `R`-module `M`,
an isomorphism `e : P ≅ M.X` preserving addition and a scalar arrow `s` satisfying
`s ≫ e.hom = (R ◁ e.hom) ≫ γ[R,M.X]`, the additive group data in the resulting module is
exactly the supplied `AddGrpObj P`. -/
@[simp]
lemma ofOriginalOperations_addGrpObj (P : C) [AddGrpObj P] (M : ModuleObjCat R)
    (e : P ≅ M.X) (s : R ⊗ P ⟶ P)
    (hadd : σ[P] ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ σ[M.X])
    (hsmul : s ≫ e.hom = (R ◁ e.hom) ≫ γ[R,M.X]) :
    (ofOriginalOperations P M e s hadd hsmul).moduleObj.toAddGrpObj =
      (inferInstance : AddGrpObj P) := rfl

/-- In a braided Cartesian category, for an additive group `P`, an internal `R`-module `M`,
an isomorphism `e : P ≅ M.X` preserving addition and `s : R ⊗ P ⟶ P` satisfying
`s ≫ e.hom = (R ◁ e.hom) ≫ γ[R,M.X]`, the resulting module has scalar arrow exactly `s`. -/
@[simp]
lemma ofOriginalOperations_smul (P : C) [AddGrpObj P] (M : ModuleObjCat R)
    (e : P ≅ M.X) (s : R ⊗ P ⟶ P)
    (hadd : σ[P] ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ σ[M.X])
    (hsmul : s ≫ e.hom = (R ◁ e.hom) ≫ γ[R,M.X]) :
    (ofOriginalOperations P M e s hadd hsmul).moduleObj.toModObj.smul = s := rfl

/-- In a braided Cartesian category, an additive group `P`, an internal `R`-module `M`, an
addition-preserving isomorphism `e : P ≅ M.X` and `s : R ⊗ P ⟶ P` with
`s ≫ e.hom = (R ◁ e.hom) ≫ γ[R,M.X]` give an isomorphism from the original-operation
module to `M` with carrier arrows `e.hom` and `e.inv`. Their composites are `𝟙 P` and `𝟙 M.X`. -/
@[simps!]
def ofOriginalOperationsIso (P : C) [AddGrpObj P] (M : ModuleObjCat R) (e : P ≅ M.X)
    (s : R ⊗ P ⟶ P)
    (hadd : σ[P] ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ σ[M.X])
    (hsmul : s ≫ e.hom = (R ◁ e.hom) ≫ γ[R,M.X]) :
    ofOriginalOperations P M e s hadd hsmul ≅ M := by
  let N := ofOriginalOperations P M e s hadd hsmul
  letI : ModuleObj R P := N.moduleObj
  letI : IsModuleObjHom R e.hom :=
    { toIsAddMonHom := IsAddMonHom.ofAddHom e.hom hadd
      toIsModHom := { smul_hom := hsmul } }
  exact isoOfCarrier (M := N) (N := M) e

/-- In a braided Cartesian category with internal ring `R`, transport an `R`-module `M` along
`e : P ≅ M.X`. Its zero is `ζ[M.X] ≫ e.inv`, addition is
`(e.hom ⊗ₘ e.hom) ≫ σ[M.X] ≫ e.inv`, negation is `e.hom ≫ AddGrpObj.neg ≫ e.inv`, and
scalar action is `(R ◁ e.hom) ≫ γ[R,M.X] ≫ e.inv`. No prior group or action on `P` is required. -/
@[reducible]
def ofCarrierIso (M : ModuleObjCat R) {P : C} (e : P ≅ M.X) : ModuleObjCat R :=
  letI := AddGrpObj.ofIso e.symm
  letI : IsMonHom (Iso.refl R).hom := by
    change IsMonHom (𝟙 R)
    infer_instance
  let T : ModObj R P := ModObj.ofIso (Iso.refl R) e.symm
  ofOriginalOperations P M e T.smul
    (by
      rw [AddMonObj.ofIso_add]
      simp)
    (by
      rw [ModObj.ofIso_smul]
      simp)

/-- For an internal `R`-module `M` and carrier isomorphism `e : P ≅ M.X` in a braided Cartesian
category, the transported zero is `ζ[M.X] ≫ e.inv`. -/
@[simp]
lemma ofCarrierIso_zero (M : ModuleObjCat R) {P : C} (e : P ≅ M.X) :
    (ofCarrierIso M e).moduleObj.toAddGrpObj.zero = ζ[M.X] ≫ e.inv := rfl

/-- For an internal `R`-module `M` and carrier isomorphism `e : P ≅ M.X` in a braided Cartesian
category, transported addition is `(e.hom ⊗ₘ e.hom) ≫ σ[M.X] ≫ e.inv`. -/
@[simp]
lemma ofCarrierIso_add (M : ModuleObjCat R) {P : C} (e : P ≅ M.X) :
    (ofCarrierIso M e).moduleObj.toAddGrpObj.add =
      (e.hom ⊗ₘ e.hom) ≫ σ[M.X] ≫ e.inv := rfl

/-- For an internal `R`-module `M` and carrier isomorphism `e : P ≅ M.X` in a braided Cartesian
category, transported negation is `e.hom ≫ AddGrpObj.neg ≫ e.inv`. -/
@[simp]
lemma ofCarrierIso_neg (M : ModuleObjCat R) {P : C} (e : P ≅ M.X) :
    (ofCarrierIso M e).moduleObj.toAddGrpObj.neg =
      e.hom ≫ AddGrpObj.neg (X := M.X) ≫ e.inv := rfl

/-- For an internal `R`-module `M` and carrier isomorphism `e : P ≅ M.X` in a braided Cartesian
category, transported scalar action is `(R ◁ e.hom) ≫ γ[R,M.X] ≫ e.inv`. -/
@[simp]
lemma ofCarrierIso_smul (M : ModuleObjCat R) {P : C} (e : P ≅ M.X) :
    (ofCarrierIso M e).moduleObj.toModObj.smul = (R ◁ e.hom) ≫ γ[R,M.X] ≫ e.inv := by
  unfold ofCarrierIso
  rw [ofOriginalOperations_smul, ModObj.ofIso_smul]
  simp

/-- For an internal `R`-module `M` and carrier isomorphism `e : P ≅ M.X` in a braided Cartesian
category, the transported module is isomorphic to `M` with carriers `e.hom` and `e.inv`,
satisfying both inverse laws. Forgetting this isomorphism recovers `e`. -/
@[simps!]
def ofCarrierIsoIso (M : ModuleObjCat R) {P : C} (e : P ≅ M.X) : ofCarrierIso M e ≅ M := by
  letI := (ofCarrierIso M e).moduleObj
  letI : IsModuleObjHom R e.hom :=
    { toIsAddMonHom :=
        { zero_hom := by
            change (ofCarrierIso M e).moduleObj.toAddGrpObj.zero ≫ e.hom = ζ[M.X]
            rw [ofCarrierIso_zero]
            simp
          add_hom := by
            change (ofCarrierIso M e).moduleObj.toAddGrpObj.add ≫ e.hom =
              (e.hom ⊗ₘ e.hom) ≫ σ[M.X]
            rw [ofCarrierIso_add]
            simp }
      toIsModHom :=
        { smul_hom := by
            change (ofCarrierIso M e).moduleObj.toModObj.smul ≫ e.hom =
              (R ◁ e.hom) ≫ γ[R,M.X]
            rw [ofCarrierIso_smul]
            simp } }
  exact isoOfCarrier e

/-- In a braided Cartesian category with internal ring `R`, let `P : Grp C`, `M` be an
`R`-module, `e : P.X ≅ M.X` an isomorphism and `s : R ⊗ P.X ⟶ P.X` a scalar arrow.
If `P.grp.mul ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ σ[M.X]` and
`s ≫ e.hom = (R ◁ e.hom) ≫ γ[R,M.X]`, the module on `P.X` has addition `P.grp.mul`,
zero `P.grp.one`, negation `P.grp.inv`, and scalar action `s`, with commutative addition and all
unitality, associativity and distributivity laws. -/
@[reducible]
def ofGroupOperations (P : Grp C) (M : ModuleObjCat R) (e : P.X ≅ M.X)
    (s : R ⊗ P.X ⟶ P.X)
    (hadd : P.grp.mul ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ σ[M.X])
    (hsmul : s ≫ e.hom = (R ◁ e.hom) ≫ γ[R,M.X]) : ModuleObjCat R :=
  letI : AddGrpObj P.X :=
    { zero := P.grp.one
      add := P.grp.mul
      zero_add := P.grp.one_mul
      add_zero := P.grp.mul_one
      add_assoc := P.grp.mul_assoc
      neg := P.grp.inv
      left_neg := P.grp.left_inv
      right_neg := P.grp.right_inv }
  ofOriginalOperations P.X M e s hadd hsmul

/-- For a group object `P`, internal `R`-module `M`, isomorphism `e : P.X ≅ M.X` comparing
`P.grp.mul` to module addition and scalar arrow `s` comparing to the action along `e`, in a
braided Cartesian category, the original-group module has zero exactly `P.grp.one`. -/
@[simp]
lemma ofGroupOperations_zero (P : Grp C) (M : ModuleObjCat R) (e : P.X ≅ M.X)
    (s : R ⊗ P.X ⟶ P.X)
    (hadd : P.grp.mul ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ σ[M.X])
    (hsmul : s ≫ e.hom = (R ◁ e.hom) ≫ γ[R,M.X]) :
    (ofGroupOperations P M e s hadd hsmul).moduleObj.toAddGrpObj.zero = P.grp.one := rfl

/-- For a group object `P`, internal `R`-module `M`, isomorphism `e : P.X ≅ M.X` comparing
`P.grp.mul` to module addition and scalar arrow `s` comparing to the action along `e`, in a
braided Cartesian category, the original-group module has addition exactly `P.grp.mul`. -/
@[simp]
lemma ofGroupOperations_add (P : Grp C) (M : ModuleObjCat R) (e : P.X ≅ M.X)
    (s : R ⊗ P.X ⟶ P.X)
    (hadd : P.grp.mul ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ σ[M.X])
    (hsmul : s ≫ e.hom = (R ◁ e.hom) ≫ γ[R,M.X]) :
    (ofGroupOperations P M e s hadd hsmul).moduleObj.toAddGrpObj.add = P.grp.mul := rfl

/-- For a group object `P`, internal `R`-module `M`, isomorphism `e : P.X ≅ M.X` comparing
`P.grp.mul` to module addition and scalar arrow `s` comparing to the action along `e`, in a
braided Cartesian category, the original-group module has negation exactly `P.grp.inv`. -/
@[simp]
lemma ofGroupOperations_neg (P : Grp C) (M : ModuleObjCat R) (e : P.X ≅ M.X)
    (s : R ⊗ P.X ⟶ P.X)
    (hadd : P.grp.mul ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ σ[M.X])
    (hsmul : s ≫ e.hom = (R ◁ e.hom) ≫ γ[R,M.X]) :
    (ofGroupOperations P M e s hadd hsmul).moduleObj.toAddGrpObj.neg = P.grp.inv := rfl

/-- For a group object `P`, internal `R`-module `M`, isomorphism `e : P.X ≅ M.X` comparing
`P.grp.mul` to module addition and scalar arrow `s : R ⊗ P.X ⟶ P.X` with
`s ≫ e.hom = (R ◁ e.hom) ≫ γ[R,M.X]`, in a braided Cartesian category, the original-group
module has scalar action exactly `s`. -/
@[simp]
lemma ofGroupOperations_smul (P : Grp C) (M : ModuleObjCat R) (e : P.X ≅ M.X)
    (s : R ⊗ P.X ⟶ P.X)
    (hadd : P.grp.mul ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ σ[M.X])
    (hsmul : s ≫ e.hom = (R ◁ e.hom) ≫ γ[R,M.X]) :
    (ofGroupOperations P M e s hadd hsmul).moduleObj.toModObj.smul = s := rfl

/-- In a braided Cartesian category with internal ring `R`, a group object `P`, an `R`-module
`M`, an isomorphism `e : P.X ≅ M.X` comparing group multiplication to module addition, and
`s : R ⊗ P.X ⟶ P.X` with `s ≫ e.hom = (R ◁ e.hom) ≫ γ[R,M.X]` give an isomorphism
from the original-group module to `M`. Its carriers are `e.hom` and `e.inv`, and their composites
are `𝟙 P.X` and `𝟙 M.X`, respectively. -/
@[simps!]
def ofGroupOperationsIso (P : Grp C) (M : ModuleObjCat R) (e : P.X ≅ M.X)
    (s : R ⊗ P.X ⟶ P.X)
    (hadd : P.grp.mul ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ σ[M.X])
    (hsmul : s ≫ e.hom = (R ◁ e.hom) ≫ γ[R,M.X]) :
    ofGroupOperations P M e s hadd hsmul ≅ M := by
  let N := ofGroupOperations P M e s hadd hsmul
  letI : ModuleObj R P.X := N.moduleObj
  letI : IsModuleObjHom R e.hom :=
    { toIsAddMonHom := IsAddMonHom.ofAddHom e.hom hadd
      toIsModHom := { smul_hom := hsmul } }
  exact isoOfCarrier (M := N) (N := M) e

end ModuleObjCat

end CategoryTheory
