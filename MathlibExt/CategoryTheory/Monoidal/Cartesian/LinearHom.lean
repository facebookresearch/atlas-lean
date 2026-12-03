/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Module
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian

/-!
# Internal linear Hom objects

The object of linear maps is one equalizer inside the ambient exponential. Its equations
impose preservation of addition and scalar multiplication. For a fixed source module, only
that module and the two law domains need to be closed, and only the defining equalizer is
required. The functorial package assumes Cartesian closed structure and equalizers throughout
its arbitrary module inputs. Evaluation retains every parameter family.

-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open scoped CartesianClosed MonoidalCategory CategoryTheory.Obj MonObj

namespace CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [BraidedCategory C]

namespace ModuleObjCat

variable {R : C} [RingObj R]

/-- The ambient exponential containing the object of linear maps. -/
abbrev ambientHom (M N : ModuleObjCat R)
    [Closed M.X] : C := M.X ⟹ N.X

/-- The object in which the addition-preservation equation takes values. -/
abbrev addLawObject (M N : ModuleObjCat R)
    [Closed (M.X ⊗ M.X)] : C := (M.X ⊗ M.X) ⟹ N.X

/-- The object in which the scalar-compatibility equation takes values. -/
abbrev smulLawObject (M N : ModuleObjCat R)
    [Closed (R ⊗ M.X)] : C := (R ⊗ M.X) ⟹ N.X

/-- Evaluation of an ambient map at the first of two vector arguments. -/
def evalFst (M N : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] :
    (M.X ⊗ M.X) ⊗ ambientHom M N ⟶ N.X :=
  MonoidalClosed.uncurry
    ((MonoidalClosed.pre (fst M.X M.X)).app N.X)

/-- Evaluation of an ambient map at the second of two vector arguments. -/
def evalSnd (M N : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] :
    (M.X ⊗ M.X) ⊗ ambientHom M N ⟶ N.X :=
  MonoidalClosed.uncurry
    ((MonoidalClosed.pre (snd M.X M.X)).app N.X)

/-- Evaluating a curried family at the first vector projection recovers the corresponding
uncurried evaluation map. -/
theorem whiskerLeft_curry_evalFst {W : C} (M N : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)]
    (ev : M.X ⊗ W ⟶ N.X) :
    (M.X ⊗ M.X) ◁ MonoidalClosed.curry ev ≫ evalFst M N =
      lift (fst (M.X ⊗ M.X) W ≫ fst M.X M.X)
          (snd (M.X ⊗ M.X) W) ≫ ev := by
  unfold evalFst
  rw [← MonoidalClosed.uncurry_natural_left]
  rw [MonoidalClosed.curry_pre_app, MonoidalClosed.uncurry_curry]
  apply congrArg (fun k ↦ k ≫ ev)
  apply CartesianMonoidalCategory.hom_ext <;> simp

/-- Evaluating a curried family at the second vector projection recovers the corresponding
uncurried evaluation map. -/
theorem whiskerLeft_curry_evalSnd {W : C} (M N : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)]
    (ev : M.X ⊗ W ⟶ N.X) :
    (M.X ⊗ M.X) ◁ MonoidalClosed.curry ev ≫ evalSnd M N =
      lift (fst (M.X ⊗ M.X) W ≫ snd M.X M.X)
          (snd (M.X ⊗ M.X) W) ≫ ev := by
  unfold evalSnd
  rw [← MonoidalClosed.uncurry_natural_left]
  rw [MonoidalClosed.curry_pre_app, MonoidalClosed.uncurry_curry]
  apply congrArg (fun k ↦ k ≫ ev)
  apply CartesianMonoidalCategory.hom_ext <;> simp

/-- The left side `f (x + y)` of the internal additivity equation. -/
def addLawLhs (M N : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] : ambientHom M N ⟶ addLawObject M N :=
  (MonoidalClosed.pre (AddMonObj.add (X := M.X))).app N.X

/-- The right side `f x + f y` of the internal additivity equation. -/
def addLawRhs (M N : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] : ambientHom M N ⟶ addLawObject M N :=
  MonoidalClosed.curry
    (lift (evalFst M N) (evalSnd M N) ≫ AddMonObj.add (X := N.X))

/-- Evaluation of an ambient map at the vector in a scalar-vector pair. -/
def evalScalarVector (M N : ModuleObjCat R)
    [Closed M.X] [Closed (R ⊗ M.X)] :
    (R ⊗ M.X) ⊗ ambientHom M N ⟶ N.X :=
  MonoidalClosed.uncurry
    ((MonoidalClosed.pre (snd R M.X)).app N.X)

/-- Evaluating a curried family at the vector in a scalar-vector pair recovers the corresponding
uncurried evaluation map. -/
theorem whiskerLeft_curry_evalScalarVector {W : C} (M N : ModuleObjCat R)
    [Closed M.X] [Closed (R ⊗ M.X)]
    (ev : M.X ⊗ W ⟶ N.X) :
    (R ⊗ M.X) ◁ MonoidalClosed.curry ev ≫ evalScalarVector M N =
      lift (fst (R ⊗ M.X) W ≫ snd R M.X)
          (snd (R ⊗ M.X) W) ≫ ev := by
  unfold evalScalarVector
  rw [← MonoidalClosed.uncurry_natural_left]
  rw [MonoidalClosed.curry_pre_app, MonoidalClosed.uncurry_curry]
  apply congrArg (fun k ↦ k ≫ ev)
  apply CartesianMonoidalCategory.hom_ext <;> simp

/-- The left side `f (r • x)` of the internal scalar-linearity equation. -/
def smulLawLhs (M N : ModuleObjCat R)
    [Closed M.X] [Closed (R ⊗ M.X)] : ambientHom M N ⟶ smulLawObject M N :=
  (MonoidalClosed.pre (ModObj.smul (M := R) (X := M.X))).app N.X

/-- The right side `r • f x` of the internal scalar-linearity equation. -/
def smulLawRhs (M N : ModuleObjCat R)
    [Closed M.X] [Closed (R ⊗ M.X)] : ambientHom M N ⟶ smulLawObject M N :=
  MonoidalClosed.curry
    (lift
        (fst (R ⊗ M.X) (ambientHom M N) ≫ fst R M.X)
        (evalScalarVector M N) ≫
      ModObj.smul (M := R) (X := N.X))

/-- Both linearity equations, combined so that linear maps are represented by one equalizer. -/
def lawLhs (M N : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)] :
    ambientHom M N ⟶ addLawObject M N ⊗ smulLawObject M N :=
  lift (addLawLhs M N) (smulLawLhs M N)

/-- The pointwise right sides of the two linearity equations. -/
def lawRhs (M N : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)] :
    ambientHom M N ⟶ addLawObject M N ⊗ smulLawObject M N :=
  lift (addLawRhs M N) (smulLawRhs M N)

/-- The internal object of `R`-linear maps, as one equalizer inside the ambient internal hom. -/
abbrev linearHom (M N : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
    [HasEqualizer (lawLhs M N) (lawRhs M N)] : C := equalizer (lawLhs M N) (lawRhs M N)

/-- Inclusion of the object of linear maps into the ambient internal hom. -/
abbrev linearHomι (M N : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
    [HasEqualizer (lawLhs M N) (lawRhs M N)] : linearHom M N ⟶ ambientHom M N :=
  equalizer.ι (lawLhs M N) (lawRhs M N)

@[reassoc]
theorem linearHomι_addLaw (M N : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
    [HasEqualizer (lawLhs M N) (lawRhs M N)] :
    linearHomι M N ≫ addLawLhs M N = linearHomι M N ≫ addLawRhs M N := by
  have h : linearHomι M N ≫ lawLhs M N = linearHomι M N ≫ lawRhs M N :=
    equalizer.condition (lawLhs M N) (lawRhs M N)
  simpa only [lawLhs, lawRhs, Category.assoc, lift_fst] using
    congrArg (fun k ↦ k ≫ fst (addLawObject M N) (smulLawObject M N)) h

@[reassoc]
theorem linearHomι_smulLaw (M N : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
    [HasEqualizer (lawLhs M N) (lawRhs M N)] :
    linearHomι M N ≫ smulLawLhs M N = linearHomι M N ≫ smulLawRhs M N := by
  have h : linearHomι M N ≫ lawLhs M N = linearHomι M N ≫ lawRhs M N :=
    equalizer.condition (lawLhs M N) (lawRhs M N)
  simpa only [lawLhs, lawRhs, Category.assoc, lift_snd] using
    congrArg (fun k ↦ k ≫ snd (addLawObject M N) (smulLawObject M N)) h

/-- Evaluation of an internal linear map on a vector. -/
def evaluation (M N : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
    [HasEqualizer (lawLhs M N) (lawRhs M N)] : M.X ⊗ linearHom M N ⟶ N.X :=
  (M.X ◁ linearHomι M N) ≫ (ihom.ev M.X).app N.X

/-- Evaluate a linear family and a vector family over the same parameter object. -/
def evaluationPoints (M N : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
    [HasEqualizer (lawLhs M N) (lawRhs M N)] {A : C}
    (v : A ⟶ M.X) (d : A ⟶ linearHom M N) : A ⟶ N.X :=
  lift v d ≫ evaluation M N

/-- For `q : B ⟶ A`, evaluation of complete families commutes with parameter substitution:
`q ≫ evaluationPoints M N v d = evaluationPoints M N (q ≫ v) (q ≫ d)`. -/
theorem evaluationPoints_reindex (M N : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
    [HasEqualizer (lawLhs M N) (lawRhs M N)] {A B : C}
    (q : B ⟶ A) (v : A ⟶ M.X) (d : A ⟶ linearHom M N) :
    q ≫ evaluationPoints M N v d = evaluationPoints M N (q ≫ v) (q ≫ d) := by
  simp only [evaluationPoints, ← Category.assoc, comp_lift]


theorem evalFst_precomp {M N : ModuleObjCat R} (f : M ⟶ N)
    (P : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed N.X] [Closed (N.X ⊗ N.X)] :
    (M.X ⊗ M.X) ◁ (MonoidalClosed.pre f.hom).app P.X ≫ evalFst M P =
      (f.hom ⊗ₘ f.hom) ▷ ambientHom N P ≫ evalFst N P := by
  apply MonoidalClosed.curry_injective
  rw [MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_pre_app]
  simp only [evalFst, MonoidalClosed.curry_uncurry]
  simpa only [← NatTrans.comp_app, ← MonoidalClosed.pre_map] using
    congrArg (fun k ↦ (MonoidalClosed.pre k).app P.X)
      (tensorHom_fst f.hom f.hom).symm

theorem evalFst_postcomp {M N P : ModuleObjCat R} (f : N ⟶ P)
    [Closed M.X] [Closed (M.X ⊗ M.X)] :
    (M.X ⊗ M.X) ◁ (ihom M.X).map f.hom ≫ evalFst M P =
      evalFst M N ≫ f.hom := by
  apply MonoidalClosed.curry_injective
  rw [MonoidalClosed.curry_natural_left, MonoidalClosed.curry_natural_right]
  simp only [evalFst, MonoidalClosed.curry_uncurry]
  exact (MonoidalClosed.pre_comm_ihom_map (fst M.X M.X) f.hom).symm

theorem evalSnd_precomp {M N : ModuleObjCat R} (f : M ⟶ N)
    (P : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed N.X] [Closed (N.X ⊗ N.X)] :
    (M.X ⊗ M.X) ◁ (MonoidalClosed.pre f.hom).app P.X ≫ evalSnd M P =
      (f.hom ⊗ₘ f.hom) ▷ ambientHom N P ≫ evalSnd N P := by
  apply MonoidalClosed.curry_injective
  rw [MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_pre_app]
  simp only [evalSnd, MonoidalClosed.curry_uncurry]
  simpa only [← NatTrans.comp_app, ← MonoidalClosed.pre_map] using
    congrArg (fun k ↦ (MonoidalClosed.pre k).app P.X)
      (tensorHom_snd f.hom f.hom).symm

theorem evalSnd_postcomp {M N P : ModuleObjCat R} (f : N ⟶ P)
    [Closed M.X] [Closed (M.X ⊗ M.X)] :
    (M.X ⊗ M.X) ◁ (ihom M.X).map f.hom ≫ evalSnd M P =
      evalSnd M N ≫ f.hom := by
  apply MonoidalClosed.curry_injective
  rw [MonoidalClosed.curry_natural_left, MonoidalClosed.curry_natural_right]
  simp only [evalSnd, MonoidalClosed.curry_uncurry]
  exact (MonoidalClosed.pre_comm_ihom_map (snd M.X M.X) f.hom).symm

theorem evalScalarVector_precomp {M N : ModuleObjCat R} (f : M ⟶ N)
    (P : ModuleObjCat R)
    [Closed M.X] [Closed (R ⊗ M.X)] [Closed N.X] [Closed (R ⊗ N.X)] :
    (R ⊗ M.X) ◁ (MonoidalClosed.pre f.hom).app P.X ≫ evalScalarVector M P =
      (R ◁ f.hom) ▷ ambientHom N P ≫ evalScalarVector N P := by
  apply MonoidalClosed.curry_injective
  rw [MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_pre_app]
  simp only [evalScalarVector, MonoidalClosed.curry_uncurry]
  simpa only [← NatTrans.comp_app, ← MonoidalClosed.pre_map] using
    congrArg (fun k ↦ (MonoidalClosed.pre k).app P.X)
      (whiskerLeft_snd R f.hom).symm

theorem evalScalarVector_postcomp {M N P : ModuleObjCat R} (f : N ⟶ P)
    [Closed M.X] [Closed (R ⊗ M.X)] :
    (R ⊗ M.X) ◁ (ihom M.X).map f.hom ≫ evalScalarVector M P =
      evalScalarVector M N ≫ f.hom := by
  apply MonoidalClosed.curry_injective
  rw [MonoidalClosed.curry_natural_left, MonoidalClosed.curry_natural_right]
  simp only [evalScalarVector, MonoidalClosed.curry_uncurry]
  exact (MonoidalClosed.pre_comm_ihom_map (snd R M.X) f.hom).symm

/-- In a braided Cartesian category with an internal ring `R`, assume `Closed M.X`, `Closed (M.X ⊗
M.X)`, `Closed N.X`, `Closed (N.X ⊗ N.X)`. For `f : M ⟶ N`, the addition constraint satisfies the
commuting-square equation: `(MonoidalClosed.pre f.hom).app P.X ≫ addLawLhs M P = addLawLhs N P ≫
(MonoidalClosed.pre (f.hom ⊗ₘ f.hom)).app P.X`. -/
theorem addLawLhs_precomp {M N : ModuleObjCat R} (f : M ⟶ N)
    (P : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed N.X] [Closed (N.X ⊗ N.X)] :
    (MonoidalClosed.pre f.hom).app P.X ≫ addLawLhs M P =
      addLawLhs N P ≫ (MonoidalClosed.pre (f.hom ⊗ₘ f.hom)).app P.X := by
  simpa only [addLawLhs, ← NatTrans.comp_app, ← MonoidalClosed.pre_map] using
    congrArg (fun k ↦ (MonoidalClosed.pre k).app P.X) (IsAddMonHom.add_hom f.hom)

/-- In a braided Cartesian category with an internal ring `R`, assume `Closed M.X`, `Closed (M.X ⊗
M.X)`. For `f : N ⟶ P`, the addition constraint satisfies the commuting-square equation: `(ihom
M.X).map f.hom ≫ addLawLhs M P = addLawLhs M N ≫ (ihom (M.X ⊗ M.X)).map f.hom`. -/
theorem addLawLhs_postcomp {M N P : ModuleObjCat R} (f : N ⟶ P)
    [Closed M.X] [Closed (M.X ⊗ M.X)] :
    (ihom M.X).map f.hom ≫ addLawLhs M P =
      addLawLhs M N ≫ (ihom (M.X ⊗ M.X)).map f.hom := by
  simpa only [addLawLhs] using
    (MonoidalClosed.pre_comm_ihom_map (AddMonObj.add (X := M.X)) f.hom).symm

/-- In a braided Cartesian category with an internal ring `R`, assume `Closed M.X`, `Closed (M.X ⊗
M.X)`, `Closed N.X`, `Closed (N.X ⊗ N.X)`. For `f : M ⟶ N`, the addition constraint satisfies the
commuting-square equation: `(MonoidalClosed.pre f.hom).app P.X ≫ addLawRhs M P = addLawRhs N P ≫
(MonoidalClosed.pre (f.hom ⊗ₘ f.hom)).app P.X`. -/
theorem addLawRhs_precomp {M N : ModuleObjCat R} (f : M ⟶ N)
    (P : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed N.X] [Closed (N.X ⊗ N.X)] :
    (MonoidalClosed.pre f.hom).app P.X ≫ addLawRhs M P =
      addLawRhs N P ≫ (MonoidalClosed.pre (f.hom ⊗ₘ f.hom)).app P.X := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre_app]
  simp only [addLawRhs, MonoidalClosed.uncurry_curry]
  rw [← Category.assoc, ← Category.assoc]
  apply congrArg (fun k ↦ k ≫ AddMonObj.add (X := P.X))
  rw [comp_lift, comp_lift]
  apply CartesianMonoidalCategory.hom_ext
  · simpa only [lift_fst] using evalFst_precomp f P
  · simpa only [lift_snd] using evalSnd_precomp f P

/-- In a braided Cartesian category with an internal ring `R`, assume `Closed M.X`, `Closed (M.X ⊗
M.X)`. For `f : N ⟶ P`, the addition constraint satisfies the commuting-square equation: `(ihom
M.X).map f.hom ≫ addLawRhs M P = addLawRhs M N ≫ (ihom (M.X ⊗ M.X)).map f.hom`. -/
theorem addLawRhs_postcomp {M N P : ModuleObjCat R} (f : N ⟶ P)
    [Closed M.X] [Closed (M.X ⊗ M.X)] :
    (ihom M.X).map f.hom ≫ addLawRhs M P =
      addLawRhs M N ≫ (ihom (M.X ⊗ M.X)).map f.hom := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right]
  simp only [addLawRhs, MonoidalClosed.uncurry_curry, Category.assoc]
  rw [← Category.assoc, comp_lift]
  rw [evalFst_postcomp f, evalSnd_postcomp f]
  rw [← lift_map, Category.assoc, ← (IsAddMonHom.add_hom f.hom)]

/-- In a braided Cartesian category with an internal ring `R`, assume `Closed M.X`, `Closed (R ⊗
M.X)`, `Closed N.X`, `Closed (R ⊗ N.X)`. For `f : M ⟶ N`, the scalar constraint satisfies the
commuting-square equation: `(MonoidalClosed.pre f.hom).app P.X ≫ smulLawLhs M P = smulLawLhs N P ≫
(MonoidalClosed.pre (R ◁ f.hom)).app P.X`. -/
theorem smulLawLhs_precomp {M N : ModuleObjCat R} (f : M ⟶ N)
    (P : ModuleObjCat R)
    [Closed M.X] [Closed (R ⊗ M.X)] [Closed N.X] [Closed (R ⊗ N.X)] :
    (MonoidalClosed.pre f.hom).app P.X ≫ smulLawLhs M P =
      smulLawLhs N P ≫ (MonoidalClosed.pre (R ◁ f.hom)).app P.X := by
  have h : ModObj.smul (M := R) (X := M.X) ≫ f.hom =
      (R ◁ f.hom) ≫ ModObj.smul (M := R) (X := N.X) :=
    IsModHom.smul_hom (A := R) (f := f.hom)
  simpa only [smulLawLhs, ← NatTrans.comp_app, ← MonoidalClosed.pre_map] using
    congrArg (fun k ↦ (MonoidalClosed.pre k).app P.X) h

/-- In a braided Cartesian category with an internal ring `R`, assume `Closed M.X`, `Closed (R ⊗
M.X)`. For `f : N ⟶ P`, the scalar constraint satisfies the commuting-square equation: `(ihom
M.X).map f.hom ≫ smulLawLhs M P = smulLawLhs M N ≫ (ihom (R ⊗ M.X)).map f.hom`. -/
theorem smulLawLhs_postcomp {M N P : ModuleObjCat R} (f : N ⟶ P)
    [Closed M.X] [Closed (R ⊗ M.X)] :
    (ihom M.X).map f.hom ≫ smulLawLhs M P =
      smulLawLhs M N ≫ (ihom (R ⊗ M.X)).map f.hom := by
  unfold smulLawLhs smulLawObject
  exact (MonoidalClosed.pre_comm_ihom_map
    (ModObj.smul (M := R) (X := M.X)) f.hom).symm

/-- In a braided Cartesian category with an internal ring `R`, assume `Closed M.X`, `Closed (R ⊗
M.X)`, `Closed N.X`, `Closed (R ⊗ N.X)`. For `f : M ⟶ N`, the scalar constraint satisfies the
commuting-square equation: `(MonoidalClosed.pre f.hom).app P.X ≫ smulLawRhs M P = smulLawRhs N P ≫
(MonoidalClosed.pre (R ◁ f.hom)).app P.X`. -/
theorem smulLawRhs_precomp {M N : ModuleObjCat R} (f : M ⟶ N)
    (P : ModuleObjCat R)
    [Closed M.X] [Closed (R ⊗ M.X)] [Closed N.X] [Closed (R ⊗ N.X)] :
    (MonoidalClosed.pre f.hom).app P.X ≫ smulLawRhs M P =
      smulLawRhs N P ≫ (MonoidalClosed.pre (R ◁ f.hom)).app P.X := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre_app]
  simp only [smulLawRhs, MonoidalClosed.uncurry_curry]
  rw [← Category.assoc, ← Category.assoc]
  apply congrArg (fun k ↦ k ≫ ModObj.smul (M := R) (X := P.X))
  rw [comp_lift, comp_lift]
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simpa only [lift_snd] using evalScalarVector_precomp f P

/-- In a braided Cartesian category with an internal ring `R`, assume `Closed M.X`, `Closed (R ⊗
M.X)`. For `f : N ⟶ P`, the scalar constraint satisfies the commuting-square equation: `(ihom
M.X).map f.hom ≫ smulLawRhs M P = smulLawRhs M N ≫ (ihom (R ⊗ M.X)).map f.hom`. -/
theorem smulLawRhs_postcomp {M N P : ModuleObjCat R} (f : N ⟶ P)
    [Closed M.X] [Closed (R ⊗ M.X)] :
    (ihom M.X).map f.hom ≫ smulLawRhs M P =
      smulLawRhs M N ≫ (ihom (R ⊗ M.X)).map f.hom := by
  have h : ModObj.smul (M := R) (X := N.X) ≫ f.hom =
      (R ◁ f.hom) ≫ ModObj.smul (M := R) (X := P.X) :=
    IsModHom.smul_hom (A := R) (f := f.hom)
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right]
  simp only [smulLawRhs, MonoidalClosed.uncurry_curry, Category.assoc]
  rw [← Category.assoc, comp_lift]
  rw [evalScalarVector_postcomp f]
  rw [← lift_whiskerLeft, Category.assoc, ← h]
  rw [whiskerLeft_fst_assoc]


theorem precomp_equalizes {M N : ModuleObjCat R} (f : M ⟶ N)
    (P : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)] [Closed N.X] [Closed (N.X ⊗ N.X)]
    [Closed (R ⊗ N.X)] [HasEqualizer (lawLhs N P) (lawRhs N P)] :
    (linearHomι N P ≫ (MonoidalClosed.pre f.hom).app P.X) ≫ lawLhs M P =
      (linearHomι N P ≫ (MonoidalClosed.pre f.hom).app P.X) ≫ lawRhs M P := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [lawLhs, lawRhs, Category.assoc, lift_fst]
    calc
      linearHomι N P ≫
          ((MonoidalClosed.pre f.hom).app P.X ≫ addLawLhs M P) =
        linearHomι N P ≫
          (addLawLhs N P ≫ (MonoidalClosed.pre (f.hom ⊗ₘ f.hom)).app P.X) := by
        rw [addLawLhs_precomp]
      _ = (linearHomι N P ≫ addLawLhs N P) ≫
          (MonoidalClosed.pre (f.hom ⊗ₘ f.hom)).app P.X :=
        (Category.assoc _ _ _).symm
      _ = (linearHomι N P ≫ addLawRhs N P) ≫
          (MonoidalClosed.pre (f.hom ⊗ₘ f.hom)).app P.X := by
        rw [linearHomι_addLaw]
      _ = linearHomι N P ≫
          (addLawRhs N P ≫ (MonoidalClosed.pre (f.hom ⊗ₘ f.hom)).app P.X) :=
        Category.assoc _ _ _
      _ = linearHomι N P ≫
          ((MonoidalClosed.pre f.hom).app P.X ≫ addLawRhs M P) := by
        rw [addLawRhs_precomp]
  · simp only [lawLhs, lawRhs, Category.assoc, lift_snd]
    calc
      linearHomι N P ≫
          ((MonoidalClosed.pre f.hom).app P.X ≫ smulLawLhs M P) =
        linearHomι N P ≫
          (smulLawLhs N P ≫ (MonoidalClosed.pre (R ◁ f.hom)).app P.X) := by
        rw [smulLawLhs_precomp]
      _ = (linearHomι N P ≫ smulLawLhs N P) ≫
          (MonoidalClosed.pre (R ◁ f.hom)).app P.X :=
        (Category.assoc _ _ _).symm
      _ = (linearHomι N P ≫ smulLawRhs N P) ≫
          (MonoidalClosed.pre (R ◁ f.hom)).app P.X := by
        rw [linearHomι_smulLaw]
      _ = linearHomι N P ≫
          (smulLawRhs N P ≫ (MonoidalClosed.pre (R ◁ f.hom)).app P.X) :=
        Category.assoc _ _ _
      _ = linearHomι N P ≫
          ((MonoidalClosed.pre f.hom).app P.X ≫ smulLawRhs M P) := by
        rw [smulLawRhs_precomp]

/-- In a braided Cartesian category with an internal ring `R`, assume `Closed M.X`, `Closed (M.X ⊗
M.X)`, `Closed (R ⊗ M.X)`, `Closed N.X`, `Closed (N.X ⊗ N.X)`, `Closed (R ⊗ N.X)`, `HasEqualizer
(lawLhs N P) (lawRhs N P)`, `HasEqualizer (lawLhs M P) (lawRhs M P)`. For `f : M ⟶ N`,
precomposition is the equalizer morphism characterized by `precomp f P ≫ linearHomι M P = linearHomι
N P ≫ (MonoidalClosed.pre f.hom).app P.X`. -/
def precomp {M N : ModuleObjCat R} (f : M ⟶ N) (P : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)] [Closed N.X] [Closed (N.X ⊗ N.X)]
    [Closed (R ⊗ N.X)] [HasEqualizer (lawLhs N P) (lawRhs N P)]
    [HasEqualizer (lawLhs M P) (lawRhs M P)] :
    linearHom N P ⟶ linearHom M P :=
  equalizer.lift
    (linearHomι N P ≫ (MonoidalClosed.pre f.hom).app P.X)
    (precomp_equalizes f P)

@[reassoc (attr := simp)]
theorem precomp_linearHomι {M N : ModuleObjCat R} (f : M ⟶ N)
    (P : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)] [Closed N.X] [Closed (N.X ⊗ N.X)]
    [Closed (R ⊗ N.X)] [HasEqualizer (lawLhs N P) (lawRhs N P)]
    [HasEqualizer (lawLhs M P) (lawRhs M P)] :
    precomp f P ≫ linearHomι M P =
      linearHomι N P ≫ (MonoidalClosed.pre f.hom).app P.X :=
  equalizer.lift_ι _ _

@[simp]
theorem precomp_id (M P : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
    [HasEqualizer (lawLhs M P) (lawRhs M P)] :
    precomp (𝟙 M) P = 𝟙 (linearHom M P) := by
  apply equalizer.hom_ext
  rw [precomp_linearHomι]
  simp

@[simp]
theorem precomp_comp {M N P Q : ModuleObjCat R} (f : M ⟶ N) (g : N ⟶ P)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)] [Closed N.X] [Closed (N.X ⊗ N.X)]
    [Closed (R ⊗ N.X)] [Closed P.X] [Closed (P.X ⊗ P.X)] [Closed (R ⊗ P.X)]
    [HasEqualizer (lawLhs P Q) (lawRhs P Q)] [HasEqualizer (lawLhs N Q) (lawRhs N Q)]
    [HasEqualizer (lawLhs M Q) (lawRhs M Q)] :
    precomp (f ≫ g) Q = precomp g Q ≫ precomp f Q := by
  apply equalizer.hom_ext
  rw [precomp_linearHomι, comp_hom]
  calc
    linearHomι P Q ≫ (MonoidalClosed.pre (f.hom ≫ g.hom)).app Q.X =
        linearHomι P Q ≫
          ((MonoidalClosed.pre g.hom).app Q.X ≫
            (MonoidalClosed.pre f.hom).app Q.X) := by
      rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map]
    _ = (linearHomι P Q ≫ (MonoidalClosed.pre g.hom).app Q.X) ≫
          (MonoidalClosed.pre f.hom).app Q.X := (Category.assoc _ _ _).symm
    _ = (precomp g Q ≫ linearHomι N Q) ≫
          (MonoidalClosed.pre f.hom).app Q.X := by rw [precomp_linearHomι]
    _ = precomp g Q ≫
          (linearHomι N Q ≫ (MonoidalClosed.pre f.hom).app Q.X) :=
      Category.assoc _ _ _
    _ = (precomp g Q ≫ precomp f Q) ≫ linearHomι M Q := by
      rw [Category.assoc, precomp_linearHomι]

theorem postcomp_equalizes {M N P : ModuleObjCat R} (f : N ⟶ P)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)] [HasEqualizer (lawLhs M N) (lawRhs M N)] :
    (linearHomι M N ≫ (ihom M.X).map f.hom) ≫ lawLhs M P =
      (linearHomι M N ≫ (ihom M.X).map f.hom) ≫ lawRhs M P := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [lawLhs, lawRhs, Category.assoc, lift_fst]
    calc
      linearHomι M N ≫ ((ihom M.X).map f.hom ≫ addLawLhs M P) =
          linearHomι M N ≫
            (addLawLhs M N ≫ (ihom (M.X ⊗ M.X)).map f.hom) := by
        rw [addLawLhs_postcomp]
      _ = (linearHomι M N ≫ addLawLhs M N) ≫
          (ihom (M.X ⊗ M.X)).map f.hom := (Category.assoc _ _ _).symm
      _ = (linearHomι M N ≫ addLawRhs M N) ≫
          (ihom (M.X ⊗ M.X)).map f.hom := by
        rw [linearHomι_addLaw]
      _ = linearHomι M N ≫
          (addLawRhs M N ≫ (ihom (M.X ⊗ M.X)).map f.hom) :=
        Category.assoc _ _ _
      _ = linearHomι M N ≫ ((ihom M.X).map f.hom ≫ addLawRhs M P) := by
        rw [addLawRhs_postcomp]
  · simp only [lawLhs, lawRhs, Category.assoc, lift_snd]
    calc
      linearHomι M N ≫ ((ihom M.X).map f.hom ≫ smulLawLhs M P) =
          linearHomι M N ≫
            (smulLawLhs M N ≫ (ihom (R ⊗ M.X)).map f.hom) := by
        rw [smulLawLhs_postcomp]
      _ = (linearHomι M N ≫ smulLawLhs M N) ≫
          (ihom (R ⊗ M.X)).map f.hom := (Category.assoc _ _ _).symm
      _ = (linearHomι M N ≫ smulLawRhs M N) ≫
          (ihom (R ⊗ M.X)).map f.hom := by
        rw [linearHomι_smulLaw]
      _ = linearHomι M N ≫
          (smulLawRhs M N ≫ (ihom (R ⊗ M.X)).map f.hom) :=
        Category.assoc _ _ _
      _ = linearHomι M N ≫ ((ihom M.X).map f.hom ≫ smulLawRhs M P) := by
        rw [smulLawRhs_postcomp]

/-- In a braided Cartesian category with an internal ring `R`, assume `Closed M.X`, `Closed (M.X ⊗
M.X)`, `Closed (R ⊗ M.X)`, `HasEqualizer (lawLhs M N) (lawRhs M N)`, `HasEqualizer (lawLhs M P)
(lawRhs M P)`. For `f : N ⟶ P`, postcomposition is the equalizer morphism characterized by `postcomp
f ≫ linearHomι M P = linearHomι M N ≫ (ihom M.X).map f.hom`. -/
def postcomp {M N P : ModuleObjCat R} (f : N ⟶ P)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)] [HasEqualizer (lawLhs M N) (lawRhs M N)]
    [HasEqualizer (lawLhs M P) (lawRhs M P)] :
    linearHom M N ⟶ linearHom M P :=
  equalizer.lift
    (linearHomι M N ≫ (ihom M.X).map f.hom)
    (postcomp_equalizes f)

@[reassoc (attr := simp)]
theorem postcomp_linearHomι {M N P : ModuleObjCat R} (f : N ⟶ P)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)] [HasEqualizer (lawLhs M N) (lawRhs M N)]
    [HasEqualizer (lawLhs M P) (lawRhs M P)] :
    postcomp f ≫ linearHomι M P =
      linearHomι M N ≫ (ihom M.X).map f.hom :=
  equalizer.lift_ι _ _

@[simp]
theorem postcomp_id (M N : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)] [HasEqualizer (lawLhs M N) (lawRhs M N)] :
    postcomp (𝟙 N) (M := M) = 𝟙 (linearHom M N) := by
  apply equalizer.hom_ext
  rw [postcomp_linearHomι]
  simp

@[simp]
theorem postcomp_comp {M N P Q : ModuleObjCat R} (f : M ⟶ N) (g : N ⟶ P)
    [Closed Q.X] [Closed (Q.X ⊗ Q.X)] [Closed (R ⊗ Q.X)] [HasEqualizer (lawLhs Q M) (lawRhs Q M)]
    [HasEqualizer (lawLhs Q N) (lawRhs Q N)] [HasEqualizer (lawLhs Q P) (lawRhs Q P)] :
    postcomp (f ≫ g) (M := Q) = postcomp f ≫ postcomp g := by
  apply equalizer.hom_ext
  simp only [postcomp_linearHomι, postcomp_linearHomι_assoc,
    comp_hom, Functor.map_comp, Category.assoc]

/-- In a braided Cartesian category with an internal ring `R`, assume `Closed M.X`, `Closed (M.X ⊗
M.X)`, `Closed (R ⊗ M.X)`, `Closed M'.X`, `Closed (M'.X ⊗ M'.X)`, `Closed (R ⊗ M'.X)`, `HasEqualizer
(lawLhs M N) (lawRhs M N)`, `HasEqualizer (lawLhs M' N) (lawRhs M' N)`, `HasEqualizer (lawLhs M N')
(lawRhs M N')`, `HasEqualizer (lawLhs M' N') (lawRhs M' N')`. For `f : M' ⟶ M` and `g : N ⟶ N'`,
source and target changes satisfy: `precomp f N ≫ postcomp g = postcomp g ≫ precomp f N'`. -/
theorem precomp_postcomp {M M' N N' : ModuleObjCat R}
    (f : M' ⟶ M) (g : N ⟶ N')
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)] [Closed M'.X] [Closed (M'.X ⊗ M'.X)]
    [Closed (R ⊗ M'.X)] [HasEqualizer (lawLhs M N) (lawRhs M N)]
    [HasEqualizer (lawLhs M' N) (lawRhs M' N)] [HasEqualizer (lawLhs M N') (lawRhs M N')]
    [HasEqualizer (lawLhs M' N') (lawRhs M' N')] :
    precomp f N ≫ postcomp g = postcomp g ≫ precomp f N' := by
  apply equalizer.hom_ext
  simp only [Category.assoc, postcomp_linearHomι, postcomp_linearHomι_assoc,
    precomp_linearHomι, precomp_linearHomι_assoc]
  rw [MonoidalClosed.pre_comm_ihom_map]

section Functor

variable [MonoidalClosed C] [HasEqualizers C]

/-- The internal linear-hom, contravariant in its source module and covariant in its target
module. -/
@[simps]
noncomputable def linearHomFunctor : (ModuleObjCat R)ᵒᵖ ⥤ ModuleObjCat R ⥤ C where
  obj M :=
    { obj := fun N ↦ linearHom M.unop N
      map := fun f ↦ postcomp f
      map_id := fun N ↦ postcomp_id M.unop N
      map_comp := fun f g ↦ postcomp_comp f g }
  map f :=
    { app := fun N ↦ precomp f.unop N
      naturality := by
        intro X Y g
        exact (precomp_postcomp f.unop g).symm }
  map_id M := by
    apply NatTrans.ext
    funext N
    change precomp (𝟙 M.unop) N = 𝟙 _
    exact precomp_id M.unop N
  map_comp f g := by
    apply NatTrans.ext
    funext N
    change precomp (g.unop ≫ f.unop) N =
      precomp f.unop N ≫ precomp g.unop N
    exact precomp_comp g.unop f.unop

end Functor

/-- In a braided Cartesian category with an internal ring `R`, assume `Closed M.X`, `Closed (M.X ⊗
M.X)`, `Closed (R ⊗ M.X)`, `Closed N.X`, `Closed (N.X ⊗ N.X)`, `Closed (R ⊗ N.X)`, `HasEqualizer
(lawLhs N P) (lawRhs N P)`, `HasEqualizer (lawLhs M P) (lawRhs M P)`. For `e : M ≅ N`, construct
`linearHom N P ≅ linearHom M P` with forward map `precomp e.hom P` and inverse map `precomp e.inv
P`. -/
def precompIso {M N : ModuleObjCat R} (e : M ≅ N) (P : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)] [Closed N.X] [Closed (N.X ⊗ N.X)]
    [Closed (R ⊗ N.X)] [HasEqualizer (lawLhs N P) (lawRhs N P)]
    [HasEqualizer (lawLhs M P) (lawRhs M P)] :
    linearHom N P ≅ linearHom M P where
  hom := precomp e.hom P
  inv := precomp e.inv P
  hom_inv_id := by
    have h := congrArg (fun k : N ⟶ N ↦ precomp k P) e.inv_hom_id
    change precomp (e.inv ≫ e.hom) P = precomp (𝟙 N) P at h
    simpa only [precomp_comp, precomp_id] using h
  inv_hom_id := by
    have h := congrArg (fun k : M ⟶ M ↦ precomp k P) e.hom_inv_id
    change precomp (e.hom ≫ e.inv) P = precomp (𝟙 M) P at h
    simpa only [precomp_comp, precomp_id] using h

/-- In a braided Cartesian category with an internal ring `R`, assume `Closed M.X`, `Closed (M.X ⊗
M.X)`, `Closed (R ⊗ M.X)`, `HasEqualizer (lawLhs M N) (lawRhs M N)`, `HasEqualizer (lawLhs M P)
(lawRhs M P)`. For `e : N ≅ P`, construct `linearHom M N ≅ linearHom M P` with forward map `postcomp
e.hom` and inverse map `postcomp e.inv`. -/
def postcompIso (M : ModuleObjCat R) {N P : ModuleObjCat R} (e : N ≅ P)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)] [HasEqualizer (lawLhs M N) (lawRhs M N)]
    [HasEqualizer (lawLhs M P) (lawRhs M P)] :
    linearHom M N ≅ linearHom M P where
  hom := postcomp e.hom
  inv := postcomp e.inv
  hom_inv_id := by
    have h := congrArg (fun k : N ⟶ N ↦ postcomp k (M := M)) e.hom_inv_id
    change postcomp (e.hom ≫ e.inv) = postcomp (𝟙 N) at h
    simpa only [postcomp_comp, postcomp_id] using h
  inv_hom_id := by
    have h := congrArg (fun k : P ⟶ P ↦ postcomp k (M := M)) e.inv_hom_id
    change postcomp (e.inv ≫ e.hom) = postcomp (𝟙 P) at h
    simpa only [postcomp_comp, postcomp_id] using h

/-- In a braided Cartesian category with an internal ring `R`, assume `Closed M.X`, `Closed (M.X ⊗
M.X)`, `Closed (R ⊗ M.X)`, `Closed M'.X`, `Closed (M'.X ⊗ M'.X)`, `Closed (R ⊗ M'.X)`, `HasEqualizer
(lawLhs M N) (lawRhs M N)`, `HasEqualizer (lawLhs M' N) (lawRhs M' N)`, `HasEqualizer (lawLhs M' N')
(lawRhs M' N')`. For `e : M ≅ M'` and `d : N ≅ N'`, construct `linearHom M N ≅ linearHom M' N'`. Its
forward map is `precomp e.inv N ≫ postcomp d.hom`, and its inverse map is `postcomp d.inv ≫ precomp
e.hom N`. -/
def linearHomCongrIso {M M' N N' : ModuleObjCat R}
    (e : M ≅ M') (d : N ≅ N')
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)] [Closed M'.X] [Closed (M'.X ⊗ M'.X)]
    [Closed (R ⊗ M'.X)] [HasEqualizer (lawLhs M N) (lawRhs M N)]
    [HasEqualizer (lawLhs M' N) (lawRhs M' N)] [HasEqualizer (lawLhs M' N') (lawRhs M' N')] :
    linearHom M N ≅ linearHom M' N' :=
  (precompIso e.symm N).trans (postcompIso M' d)

@[simp]
theorem linearHomCongrIso_hom {M M' N N' : ModuleObjCat R}
    (e : M ≅ M') (d : N ≅ N')
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)] [Closed M'.X] [Closed (M'.X ⊗ M'.X)]
    [Closed (R ⊗ M'.X)] [HasEqualizer (lawLhs M N) (lawRhs M N)]
    [HasEqualizer (lawLhs M' N) (lawRhs M' N)] [HasEqualizer (lawLhs M' N') (lawRhs M' N')] :
    (linearHomCongrIso e d).hom = precomp e.inv N ≫ postcomp d.hom :=
  rfl

@[simp]
theorem linearHomCongrIso_inv {M M' N N' : ModuleObjCat R}
    (e : M ≅ M') (d : N ≅ N')
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)] [Closed M'.X] [Closed (M'.X ⊗ M'.X)]
    [Closed (R ⊗ M'.X)] [HasEqualizer (lawLhs M N) (lawRhs M N)]
    [HasEqualizer (lawLhs M' N) (lawRhs M' N)] [HasEqualizer (lawLhs M' N') (lawRhs M' N')] :
    (linearHomCongrIso e d).inv = postcomp d.inv ≫ precomp e.hom N :=
  rfl

/-- In a braided Cartesian category with an internal ring `R`, assume `Closed M.X`, `Closed (M.X ⊗
M.X)`, `Closed (R ⊗ M.X)`, `Closed M'.X`, `Closed (M'.X ⊗ M'.X)`, `Closed (R ⊗ M'.X)`, `HasEqualizer
(lawLhs M N) (lawRhs M N)`, `HasEqualizer (lawLhs M' N) (lawRhs M' N)`, `HasEqualizer (lawLhs M' N')
(lawRhs M' N')`. The forward comparison for `e : M ≅ M'` and `d : N ≅ N'` satisfies the ambient
inclusion equation: `(linearHomCongrIso e d).hom ≫ linearHomι M' N' = linearHomι M N ≫
(MonoidalClosed.pre e.inv.hom).app N.X ≫ (ihom M'.X).map d.hom.hom`. -/
@[reassoc]
theorem linearHomCongrIso_hom_linearHomι {M M' N N' : ModuleObjCat R}
    (e : M ≅ M') (d : N ≅ N')
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)] [Closed M'.X] [Closed (M'.X ⊗ M'.X)]
    [Closed (R ⊗ M'.X)] [HasEqualizer (lawLhs M N) (lawRhs M N)]
    [HasEqualizer (lawLhs M' N) (lawRhs M' N)] [HasEqualizer (lawLhs M' N') (lawRhs M' N')] :
    (linearHomCongrIso e d).hom ≫ linearHomι M' N' =
      linearHomι M N ≫ (MonoidalClosed.pre e.inv.hom).app N.X ≫
        (ihom M'.X).map d.hom.hom := by
  simp only [linearHomCongrIso_hom, Category.assoc,
    postcomp_linearHomι, precomp_linearHomι_assoc]

/-- In a braided Cartesian category with an internal ring `R`, assume `Closed M.X`, `Closed (M.X ⊗
M.X)`, `Closed (R ⊗ M.X)`, `Closed M'.X`, `Closed (M'.X ⊗ M'.X)`, `Closed (R ⊗ M'.X)`, `HasEqualizer
(lawLhs M N) (lawRhs M N)`, `HasEqualizer (lawLhs M' N) (lawRhs M' N)`, `HasEqualizer (lawLhs M' N')
(lawRhs M' N')`. The inverse comparison for `e : M ≅ M'` and `d : N ≅ N'` satisfies the ambient
inclusion equation: `(linearHomCongrIso e d).inv ≫ linearHomι M N = linearHomι M' N' ≫ (ihom
M'.X).map d.inv.hom ≫ (MonoidalClosed.pre e.hom.hom).app N.X`. -/
@[reassoc]
theorem linearHomCongrIso_inv_linearHomι {M M' N N' : ModuleObjCat R}
    (e : M ≅ M') (d : N ≅ N')
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)] [Closed M'.X] [Closed (M'.X ⊗ M'.X)]
    [Closed (R ⊗ M'.X)] [HasEqualizer (lawLhs M N) (lawRhs M N)]
    [HasEqualizer (lawLhs M' N) (lawRhs M' N)] [HasEqualizer (lawLhs M' N') (lawRhs M' N')] :
    (linearHomCongrIso e d).inv ≫ linearHomι M N =
      linearHomι M' N' ≫ (ihom M'.X).map d.inv.hom ≫
        (MonoidalClosed.pre e.hom.hom).app N.X := by
  simp only [linearHomCongrIso_inv, Category.assoc,
    precomp_linearHomι, postcomp_linearHomι_assoc]

/-- In a braided Cartesian category with an internal ring `R`, assume `Closed M.X`, `Closed (M.X ⊗
M.X)`, `Closed (R ⊗ M.X)`, `Closed N.X`, `Closed (N.X ⊗ N.X)`, `Closed (R ⊗ N.X)`, `HasEqualizer
(lawLhs N P) (lawRhs N P)`, `HasEqualizer (lawLhs M P) (lawRhs M P)`. For `f : M ⟶ N`,
precomposition satisfies the actual evaluation equation: `M.X ◁ precomp f P ≫ evaluation M P = f.hom
▷ linearHom N P ≫ evaluation N P`. -/
@[reassoc]
theorem evaluation_precomp {M N : ModuleObjCat R} (f : M ⟶ N)
    (P : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)] [Closed N.X] [Closed (N.X ⊗ N.X)]
    [Closed (R ⊗ N.X)] [HasEqualizer (lawLhs N P) (lawRhs N P)]
    [HasEqualizer (lawLhs M P) (lawRhs M P)] :
    M.X ◁ precomp f P ≫ evaluation M P =
      f.hom ▷ linearHom N P ≫ evaluation N P := by
  unfold evaluation
  rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    precomp_linearHomι, MonoidalCategory.whiskerLeft_comp]
  slice_lhs 2 3 => exact MonoidalClosed.id_tensor_pre_app_comp_ev f.hom P.X
  exact MonoidalCategory.whisker_exchange_assoc f.hom (linearHomι N P)
    ((ihom.ev N.X).app P.X)

/-- In a braided Cartesian category with an internal ring `R`, assume `Closed M.X`, `Closed (M.X ⊗
M.X)`, `Closed (R ⊗ M.X)`, `HasEqualizer (lawLhs M N) (lawRhs M N)`, `HasEqualizer (lawLhs M P)
(lawRhs M P)`. For `f : N ⟶ P`, postcomposition satisfies the actual evaluation equation: `M.X ◁
postcomp f ≫ evaluation M P = evaluation M N ≫ f.hom`. -/
@[reassoc]
theorem evaluation_postcomp {M N P : ModuleObjCat R} (f : N ⟶ P)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)] [HasEqualizer (lawLhs M N) (lawRhs M N)]
    [HasEqualizer (lawLhs M P) (lawRhs M P)] :
    M.X ◁ postcomp f ≫ evaluation M P = evaluation M N ≫ f.hom := by
  unfold evaluation
  rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    postcomp_linearHomι, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  apply congrArg (fun k ↦ M.X ◁ linearHomι M N ≫ k)
  simpa only [MonoidalClosed.uncurry_eq] using
    MonoidalClosed.uncurry_ihom_map (A := M.X) f.hom

/-- In a braided Cartesian category with an internal ring `R`, assume `Closed M.X`, `Closed (M.X ⊗
M.X)`, `Closed (R ⊗ M.X)`, `Closed N.X`, `Closed (N.X ⊗ N.X)`, `Closed (R ⊗ N.X)`, `HasEqualizer
(lawLhs N P) (lawRhs N P)`, `HasEqualizer (lawLhs M P) (lawRhs M P)`. For `f : M ⟶ N`, `v : A ⟶ M.X`
and `d : A ⟶ linearHom N P`, complete-family evaluation satisfies: `evaluationPoints M P v (d ≫
precomp f P) = evaluationPoints N P (v ≫ f.hom) d`. -/
theorem evaluationPoints_precomp {M N : ModuleObjCat R} (f : M ⟶ N)
    (P : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)] [Closed N.X] [Closed (N.X ⊗ N.X)]
    [Closed (R ⊗ N.X)] [HasEqualizer (lawLhs N P) (lawRhs N P)]
    [HasEqualizer (lawLhs M P) (lawRhs M P)] {A : C}
    (v : A ⟶ M.X) (d : A ⟶ linearHom N P) :
    evaluationPoints M P v (d ≫ precomp f P) =
      evaluationPoints N P (v ≫ f.hom) d := by
  rw [evaluationPoints, ← lift_whiskerLeft, Category.assoc, evaluation_precomp,
    ← Category.assoc, lift_whiskerRight]
  rfl

/-- In a braided Cartesian category with an internal ring `R`, assume `Closed M.X`, `Closed (M.X ⊗
M.X)`, `Closed (R ⊗ M.X)`, `HasEqualizer (lawLhs M N) (lawRhs M N)`, `HasEqualizer (lawLhs M P)
(lawRhs M P)`. For `f : N ⟶ P`, `v : A ⟶ M.X` and `d : A ⟶ linearHom M N`, complete-family
evaluation satisfies: `evaluationPoints M P v (d ≫ postcomp f) = evaluationPoints M N v d ≫
f.hom`. -/
theorem evaluationPoints_postcomp {M N P : ModuleObjCat R} (f : N ⟶ P)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)] [HasEqualizer (lawLhs M N) (lawRhs M N)]
    [HasEqualizer (lawLhs M P) (lawRhs M P)]
    {A : C} (v : A ⟶ M.X) (d : A ⟶ linearHom M N) :
    evaluationPoints M P v (d ≫ postcomp f) =
      evaluationPoints M N v d ≫ f.hom := by
  rw [evaluationPoints, ← lift_whiskerLeft, Category.assoc, evaluation_postcomp]
  simp only [evaluationPoints, Category.assoc]

/-- In a braided Cartesian category with an internal ring `R`, assume `Closed M.X`, `Closed (M.X ⊗
M.X)`, `Closed (R ⊗ M.X)`, `HasEqualizer (lawLhs M N) (lawRhs M N)`, `HasEqualizer (lawLhs M P)
(lawRhs M P)`. For `a : W ⟶ linearHom M N` and `f : N ⟶ P`, evaluation after the target change
satisfies: `((𝟙 M.X) ⊗ₘ (a ≫ postcomp f)) ≫ evaluation M P = ((𝟙 M.X) ⊗ₘ a) ≫ evaluation M N ≫
f.hom`. -/
theorem evaluation_postcomp_classifier {M N P : ModuleObjCat R}
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)] [HasEqualizer (lawLhs M N) (lawRhs M N)]
    [HasEqualizer (lawLhs M P) (lawRhs M P)] {W : C}
    (a : W ⟶ linearHom M N) (f : N ⟶ P) :
    ((𝟙 M.X) ⊗ₘ (a ≫ postcomp f)) ≫ evaluation M P =
      ((𝟙 M.X) ⊗ₘ a) ≫ evaluation M N ≫ f.hom := by
  calc
    ((𝟙 M.X) ⊗ₘ (a ≫ postcomp f)) ≫ evaluation M P =
        (((𝟙 M.X) ⊗ₘ a) ≫ ((𝟙 M.X) ⊗ₘ postcomp f)) ≫
          evaluation M P := by
      exact congrArg (fun k ↦ k ≫ evaluation M P)
        (by
          simpa only [Category.id_comp] using
            (MonoidalCategory.tensorHom_comp_tensorHom
              (𝟙 M.X) a (𝟙 M.X) (postcomp f)).symm)
    _ = ((𝟙 M.X) ⊗ₘ a) ≫
        (((𝟙 M.X) ⊗ₘ postcomp f) ≫ evaluation M P) :=
      Category.assoc _ _ _
    _ = ((𝟙 M.X) ⊗ₘ a) ≫ (evaluation M N ≫ f.hom) := by
      have hpost := congrArg (fun k ↦ ((𝟙 M.X) ⊗ₘ a) ≫ k)
        (evaluation_postcomp f)
      simpa only [MonoidalCategory.id_tensorHom] using hpost
    _ = ((𝟙 M.X) ⊗ₘ a) ≫ evaluation M N ≫ f.hom :=
      rfl

/-- In a braided Cartesian category with an internal ring `R`, assume `Closed M.X`, `Closed (M.X ⊗
M.X)`, `Closed (R ⊗ M.X)`, `Closed M'.X`, `Closed (M'.X ⊗ M'.X)`, `Closed (R ⊗ M'.X)`, `HasEqualizer
(lawLhs M N) (lawRhs M N)`, `HasEqualizer (lawLhs M' N) (lawRhs M' N)`, `HasEqualizer (lawLhs M' N')
(lawRhs M' N')`. For `p : M ≅ M'` and `q : N ≅ N'`, simultaneous module comparisons satisfy the
evaluation equation: `(p.hom.hom ⊗ₘ (linearHomCongrIso p q).hom) ≫ evaluation M' N' = evaluation M N
≫ q.hom.hom`. -/
theorem linearHomCongrIso_evaluation
    {M M' N N' : ModuleObjCat R} (p : M ≅ M') (q : N ≅ N')
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)] [Closed M'.X] [Closed (M'.X ⊗ M'.X)]
    [Closed (R ⊗ M'.X)] [HasEqualizer (lawLhs M N) (lawRhs M N)]
    [HasEqualizer (lawLhs M' N) (lawRhs M' N)] [HasEqualizer (lawLhs M' N') (lawRhs M' N')] :
    (p.hom.hom ⊗ₘ (linearHomCongrIso p q).hom) ≫ evaluation M' N' =
      evaluation M N ≫ q.hom.hom := by
  rw [linearHomCongrIso_hom]
  rw [← Category.comp_id p.hom.hom]
  rw [← MonoidalCategory.tensorHom_comp_tensorHom]
  rw [MonoidalCategory.id_tensorHom]
  simp only [Category.assoc]
  rw [evaluation_postcomp]
  simp only [← Category.assoc]
  rw [MonoidalCategory.tensorHom_def]
  simp only [Category.assoc]
  rw [evaluation_precomp_assoc]
  simp only [← Category.assoc]
  rw [← MonoidalCategory.comp_whiskerRight]
  have hp : p.hom.hom ≫ p.inv.hom = 𝟙 _ :=
    congrArg Hom.hom p.hom_inv_id
  rw [hp, MonoidalCategory.id_whiskerRight, Category.id_comp]

end ModuleObjCat

end CategoryTheory
