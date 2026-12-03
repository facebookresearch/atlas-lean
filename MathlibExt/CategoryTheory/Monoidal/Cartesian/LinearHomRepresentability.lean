/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from
`SyntheticGeometry/FormalGeometry/InternalLinearHomRepresentability.lean`:
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: @toskua
-/
module

public import Mathlib.CategoryTheory.Yoneda
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.LinearHom

/-!
# Families and representability of internal linear maps

The internal linear Hom classifies families over every parameter object. The classification
is inverse to the actual uncurried evaluation and commutes with parameter substitution.
A candidate object equipped with a limiting fork for the linearity equations is canonically
isomorphic to the internal linear Hom. The forward and inverse comparisons preserve both
the ambient inclusion and evaluation. These fixed-source results need only the indicated
closed objects and the defining equalizer.

Adapted from `SyntheticGeometry/FormalGeometry/InternalLinearHomRepresentability.lean`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open scoped CartesianClosed MonoidalCategory CategoryTheory.Obj MonObj AddMonObj ModuleObj

namespace CategoryTheory.ModuleObjCat

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [BraidedCategory C]
variable {R : C} [RingObj R]

/-- A generalized family of ambient maps satisfying the additive and scalar linearity laws.
Keeping the two equations separate makes representability proofs easier to state. -/
structure LinearMapFamily (W : C) (M N : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)] where
  /-- The curried ambient family. -/
  hom : W ⟶ ambientHom M N
  /-- Each member of the family preserves addition. -/
  add_hom : hom ≫ addLawLhs M N = hom ≫ addLawRhs M N
  /-- Each member of the family preserves scalar multiplication. -/
  smul_hom : hom ≫ smulLawLhs M N = hom ≫ smulLawRhs M N

namespace LinearMapFamily

/-- A family of linear maps may be pulled back along a map of parameter objects. -/
def reindex {V W : C} {M N : ModuleObjCat R}
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)] (q : V ⟶ W)
    (f : LinearMapFamily W M N) : LinearMapFamily V M N where
  hom := q ≫ f.hom
  add_hom := by
    simp only [Category.assoc, f.add_hom]
  smul_hom := by
    simp only [Category.assoc, f.smul_hom]

@[simp]
theorem reindex_hom {V W : C} {M N : ModuleObjCat R}
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)] (q : V ⟶ W)
    (f : LinearMapFamily W M N) :
    (f.reindex q).hom = q ≫ f.hom :=
  rfl

@[ext]
theorem ext {W : C} {M N : ModuleObjCat R}
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)] {f g : LinearMapFamily W M N}
    (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  cases h
  rfl

@[simp]
theorem reindex_id {W : C} {M N : ModuleObjCat R}
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
    (f : LinearMapFamily W M N) :
    f.reindex (𝟙 W) = f := by
  ext
  simp

@[simp]
theorem reindex_comp {U V W : C} {M N : ModuleObjCat R}
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
    (q : U ⟶ V) (p : V ⟶ W) (f : LinearMapFamily W M N) :
    (f.reindex p).reindex q = f.reindex (q ≫ p) := by
  ext
  simp only [reindex_hom, Category.assoc]

/-- Two linear families agree after reindexing when their uncurried evaluation morphisms
agree. -/
theorem reindex_eq_of_uncurry {V W : C} {M N : ModuleObjCat R}
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
    (q : V ⟶ W) (a : LinearMapFamily W M N) (b : LinearMapFamily V M N)
    (h : (M.X ◁ q) ≫ MonoidalClosed.uncurry a.hom =
      MonoidalClosed.uncurry b.hom) :
    a.reindex q = b := by
  apply ext
  apply MonoidalClosed.uncurry_injective
  rw [reindex_hom, MonoidalClosed.uncurry_natural_left]
  exact h

/-- Construct a family of linear maps from an evaluation morphism that is additive and
scalar-linear in its first argument. This interface allows clients to supply an uncurried
morphism directly. -/
def ofEvaluation (W : C) (M N : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
    (ev : M.X ⊗ W ⟶ N.X)
    (hadd :
      (AddMonObj.add (X := M.X) ▷ W) ≫ ev =
        lift
            (lift
                (fst (M.X ⊗ M.X) W ≫ fst M.X M.X)
                (snd (M.X ⊗ M.X) W) ≫ ev)
            (lift
                (fst (M.X ⊗ M.X) W ≫ snd M.X M.X)
                (snd (M.X ⊗ M.X) W) ≫ ev) ≫
          AddMonObj.add (X := N.X))
    (hsmul :
      (ModObj.smul (M := R) (X := M.X) ▷ W) ≫ ev =
        lift
            (fst (R ⊗ M.X) W ≫ fst R M.X)
            (lift
                (fst (R ⊗ M.X) W ≫ snd R M.X)
                (snd (R ⊗ M.X) W) ≫ ev) ≫
          ModObj.smul (M := R) (X := N.X)) :
    LinearMapFamily W M N where
  hom := MonoidalClosed.curry ev
  add_hom := by
    apply MonoidalClosed.uncurry_injective
    unfold addLawLhs
    rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry]
    unfold addLawRhs
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    rw [hadd]
    rw [← Category.assoc]
    apply congrArg (fun k ↦ k ≫ AddMonObj.add (X := N.X))
    apply CartesianMonoidalCategory.hom_ext
    · simp only [comp_lift, lift_fst]
      exact (whiskerLeft_curry_evalFst M N ev).symm
    · simp only [comp_lift, lift_snd]
      exact (whiskerLeft_curry_evalSnd M N ev).symm
  smul_hom := by
    apply MonoidalClosed.uncurry_injective
    unfold smulLawLhs
    rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry]
    unfold smulLawRhs
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    rw [hsmul]
    rw [← Category.assoc]
    apply congrArg (fun k ↦ k ≫ ModObj.smul (M := R) (X := N.X))
    apply CartesianMonoidalCategory.hom_ext
    · simp only [comp_lift, lift_fst]
      exact (whiskerLeft_fst_assoc (R ⊗ M.X)
        (MonoidalClosed.curry ev) (fst R M.X)).symm
    · simp only [comp_lift, lift_snd]
      exact (whiskerLeft_curry_evalScalarVector M N ev).symm

/-- The uncurried map underlying a linear family preserves addition in its vector argument. -/
theorem uncurry_add_hom {W : C} {M N : ModuleObjCat R}
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
    (a : LinearMapFamily W M N) :
    (AddMonObj.add (X := M.X) ▷ W) ≫ MonoidalClosed.uncurry a.hom =
      lift
          (lift
              (fst (M.X ⊗ M.X) W ≫ fst M.X M.X)
              (snd (M.X ⊗ M.X) W) ≫ MonoidalClosed.uncurry a.hom)
          (lift
              (fst (M.X ⊗ M.X) W ≫ snd M.X M.X)
              (snd (M.X ⊗ M.X) W) ≫ MonoidalClosed.uncurry a.hom) ≫
        AddMonObj.add (X := N.X) := by
  have h := congrArg MonoidalClosed.uncurry a.add_hom
  unfold addLawLhs addLawRhs at h
  rw [MonoidalClosed.uncurry_pre_app,
    MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry] at h
  rw [← MonoidalClosed.curry_uncurry a.hom] at h
  rw [← Category.assoc] at h
  rw [comp_lift] at h
  rw [whiskerLeft_curry_evalFst, whiskerLeft_curry_evalSnd] at h
  simpa only [MonoidalClosed.curry_uncurry] using h

/-- The uncurried map underlying a linear family preserves scalar multiplication in its
vector argument. -/
theorem uncurry_smul_hom {W : C} {M N : ModuleObjCat R}
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
    (a : LinearMapFamily W M N) :
    (ModObj.smul (M := R) (X := M.X) ▷ W) ≫
        MonoidalClosed.uncurry a.hom =
      lift
          (fst (R ⊗ M.X) W ≫ fst R M.X)
          (lift
              (fst (R ⊗ M.X) W ≫ snd R M.X)
              (snd (R ⊗ M.X) W) ≫ MonoidalClosed.uncurry a.hom) ≫
        ModObj.smul (M := R) (X := N.X) := by
  have h := congrArg MonoidalClosed.uncurry a.smul_hom
  unfold smulLawLhs smulLawRhs at h
  rw [MonoidalClosed.uncurry_pre_app,
    MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry] at h
  rw [← MonoidalClosed.curry_uncurry a.hom] at h
  rw [← Category.assoc] at h
  rw [comp_lift] at h
  rw [whiskerLeft_fst_assoc,
    whiskerLeft_curry_evalScalarVector] at h
  simpa only [MonoidalClosed.curry_uncurry] using h

end LinearMapFamily

/-- The canonical limiting fork presenting the object of internal linear maps. -/
noncomputable def linearHomFork (M N : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
    [HasEqualizer (lawLhs M N) (lawRhs M N)] :
    Fork (lawLhs M N) (lawRhs M N) :=
  Fork.ofι (linearHomι M N) (equalizer.condition _ _)

/-- The canonical fork presenting the internal linear-hom is limiting. -/
noncomputable def linearHomForkIsLimit (M N : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
    [HasEqualizer (lawLhs M N) (lawRhs M N)] :
    IsLimit (linearHomFork M N) := by
  simpa only [linearHomFork, linearHomι] using
    (equalizerIsEqualizer (lawLhs M N) (lawRhs M N))

/-- For `inclusion : L ⟶ ambientHom M N`,
`hι : inclusion ≫ lawLhs M N = inclusion ≫ lawRhs M N` and
`hL : IsLimit (Fork.ofι inclusion hι)`, construct the comparison `L ≅ linearHom M N`. -/
noncomputable def linearHomIsoOfIsLimit {M N : ModuleObjCat R}
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
    [HasEqualizer (lawLhs M N) (lawRhs M N)] {L : C}
    (inclusion : L ⟶ ambientHom M N)
    (hι : inclusion ≫ lawLhs M N = inclusion ≫ lawRhs M N)
    (hL : IsLimit (Fork.ofι inclusion hι)) :
    L ≅ linearHom M N :=
  show L ≅ equalizer (lawLhs M N) (lawRhs M N) from
    hL.conePointUniqueUpToIso
      (limit.isLimit (parallelPair (lawLhs M N) (lawRhs M N)))

/-- For `hL : IsLimit (Fork.ofι inclusion hι)`, the forward comparison satisfies:
`(linearHomIsoOfIsLimit inclusion hι hL).hom ≫ linearHomι M N = inclusion`. -/
@[reassoc]
theorem linearHomIsoOfIsLimit_hom_ι {M N : ModuleObjCat R}
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
    [HasEqualizer (lawLhs M N) (lawRhs M N)] {L : C}
    (inclusion : L ⟶ ambientHom M N)
    (hι : inclusion ≫ lawLhs M N = inclusion ≫ lawRhs M N)
    (hL : IsLimit (Fork.ofι inclusion hι)) :
    (linearHomIsoOfIsLimit inclusion hι hL).hom ≫ linearHomι M N = inclusion :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero

/-- For `hL : IsLimit (Fork.ofι inclusion hι)`, the inverse comparison satisfies:
`(linearHomIsoOfIsLimit inclusion hι hL).inv ≫ inclusion = linearHomι M N`. -/
@[reassoc]
theorem linearHomIsoOfIsLimit_inv_inclusion {M N : ModuleObjCat R}
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
    [HasEqualizer (lawLhs M N) (lawRhs M N)] {L : C}
    (inclusion : L ⟶ ambientHom M N)
    (hι : inclusion ≫ lawLhs M N = inclusion ≫ lawRhs M N)
    (hL : IsLimit (Fork.ofι inclusion hι)) :
    (linearHomIsoOfIsLimit inclusion hι hL).inv ≫ inclusion = linearHomι M N :=
  IsLimit.conePointUniqueUpToIso_inv_comp _ _ WalkingParallelPair.zero

/-- Every parameterized family satisfying the addition and scalar equations is classified by
exactly one morphism to the internal linear Hom. -/
def homLinearMapFamilyEquiv (W : C) (M N : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
    [HasEqualizer (lawLhs M N) (lawRhs M N)] :
    (W ⟶ linearHom M N) ≃ LinearMapFamily W M N where
  toFun f :=
    { hom := f ≫ linearHomι M N
      add_hom := by rw [Category.assoc, linearHomι_addLaw, ← Category.assoc]
      smul_hom := by rw [Category.assoc, linearHomι_smulLaw, ← Category.assoc] }
  invFun f := equalizer.lift f.hom (by
    apply CartesianMonoidalCategory.hom_ext
    · simpa only [lawLhs, lawRhs, Category.assoc, lift_fst] using f.add_hom
    · simpa only [lawLhs, lawRhs, Category.assoc, lift_snd] using f.smul_hom)
  left_inv f := by
    apply equalizer.hom_ext
    exact equalizer.lift_ι _ _
  right_inv f := by
    apply LinearMapFamily.ext
    exact equalizer.lift_ι _ _

@[simp]
theorem homLinearMapFamilyEquiv_apply_hom (W : C) (M N : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
    [HasEqualizer (lawLhs M N) (lawRhs M N)]
    (f : W ⟶ linearHom M N) :
    (homLinearMapFamilyEquiv W M N f).hom = f ≫ linearHomι M N := rfl

/-- For `f : LinearMapFamily W M N`, the classifier satisfies the ambient inclusion equation:
`(homLinearMapFamilyEquiv W M N).symm f ≫ linearHomι M N = f.hom`. -/
@[reassoc (attr := simp)]
theorem homLinearMapFamilyEquiv_symm_comp_linearHomι (W : C)
    (M N : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
    [HasEqualizer (lawLhs M N) (lawRhs M N)] (f : LinearMapFamily W M N) :
    (homLinearMapFamilyEquiv W M N).symm f ≫ linearHomι M N = f.hom :=
  equalizer.lift_ι _ _

/-- For `f : W ⟶ linearHom M N`, the classified family satisfies the actual evaluation equation:
`MonoidalClosed.uncurry (homLinearMapFamilyEquiv W M N f).hom = (M.X ◁ f) ≫ evaluation M N`. -/
theorem homLinearMapFamilyEquiv_uncurry (W : C) (M N : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
    [HasEqualizer (lawLhs M N) (lawRhs M N)] (f : W ⟶ linearHom M N) :
    MonoidalClosed.uncurry (homLinearMapFamilyEquiv W M N f).hom =
      (M.X ◁ f) ≫ evaluation M N := by
  rw [homLinearMapFamilyEquiv_apply_hom, MonoidalClosed.uncurry_natural_left]
  rfl

/-- For `f : LinearMapFamily W M N`, classification recovers the uncurried evaluation:
`(M.X ◁ (homLinearMapFamilyEquiv W M N).symm f) ≫ evaluation M N = MonoidalClosed.uncurry
f.hom`. -/
theorem homLinearMapFamilyEquiv_symm_evaluation (W : C) (M N : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
    [HasEqualizer (lawLhs M N) (lawRhs M N)] (f : LinearMapFamily W M N) :
    (M.X ◁ (homLinearMapFamilyEquiv W M N).symm f) ≫ evaluation M N =
      MonoidalClosed.uncurry f.hom := by
  rw [← homLinearMapFamilyEquiv_uncurry, Equiv.apply_symm_apply]

/-- Internal-Hom evaluation preserves addition in its vector argument. -/
theorem evaluation_add_hom (M N : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
    [HasEqualizer (lawLhs M N) (lawRhs M N)] :
    (AddMonObj.add (X := M.X) ▷ linearHom M N) ≫ evaluation M N =
      lift
          (lift (fst (M.X ⊗ M.X) (linearHom M N) ≫ fst M.X M.X)
            (snd (M.X ⊗ M.X) (linearHom M N)) ≫ evaluation M N)
          (lift (fst (M.X ⊗ M.X) (linearHom M N) ≫ snd M.X M.X)
            (snd (M.X ⊗ M.X) (linearHom M N)) ≫ evaluation M N) ≫
        AddMonObj.add (X := N.X) := by
  simpa only [homLinearMapFamilyEquiv_apply_hom, Category.id_comp,
    MonoidalClosed.uncurry_eq, evaluation] using
    (homLinearMapFamilyEquiv (linearHom M N) M N (𝟙 _)).uncurry_add_hom

/-- Internal-Hom evaluation preserves the same variable scalar in its vector argument. -/
theorem evaluation_smul_hom (M N : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
    [HasEqualizer (lawLhs M N) (lawRhs M N)] :
    (ModObj.smul (M := R) (X := M.X) ▷ linearHom M N) ≫ evaluation M N =
      lift (fst (R ⊗ M.X) (linearHom M N) ≫ fst R M.X)
          (lift (fst (R ⊗ M.X) (linearHom M N) ≫ snd R M.X)
            (snd (R ⊗ M.X) (linearHom M N)) ≫ evaluation M N) ≫
        ModObj.smul (M := R) (X := N.X) := by
  simpa only [homLinearMapFamilyEquiv_apply_hom, Category.id_comp,
    MonoidalClosed.uncurry_eq, evaluation] using
    (homLinearMapFamilyEquiv (linearHom M N) M N (𝟙 _)).uncurry_smul_hom

/-- Addition of complete vector families is evaluated pointwise. -/
theorem evaluationPoints_add (M N : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
    [HasEqualizer (lawLhs M N) (lawRhs M N)] {A : C}
    (v w : A ⟶ M.X) (d : A ⟶ linearHom M N) :
    evaluationPoints M N (v + w) d =
      evaluationPoints M N v d + evaluationPoints M N w d := by
  have h := congrArg (fun k ↦ lift (lift v w) d ≫ k) (evaluation_add_hom M N)
  simpa only [evaluationPoints, CategoryTheory.Hom.add_def, Category.assoc,
    lift_whiskerRight_assoc, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc,
    lift_fst, lift_snd] using h

/-- For `r : A ⟶ R`, `v : A ⟶ M.X` and `d : A ⟶ linearHom M N`, evaluation commutes with scalar
multiplication of the vector family:
`evaluationPoints M N (r • v) d = r • evaluationPoints M N v d`. -/
theorem evaluationPoints_smul (M N : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
    [HasEqualizer (lawLhs M N) (lawRhs M N)] {A : C}
    (r : A ⟶ R) (v : A ⟶ M.X) (d : A ⟶ linearHom M N) :
    evaluationPoints M N (r • v) d = r • evaluationPoints M N v d := by
  have h := congrArg (fun k ↦ lift (lift r v) d ≫ k) (evaluation_smul_hom M N)
  simpa only [evaluationPoints, CategoryTheory.Hom.smul_def, Category.assoc,
    lift_whiskerRight_assoc, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc,
    lift_fst, lift_snd] using h

/-- Every internal linear family sends the zero vector family to zero. -/
theorem evaluationPoints_zero (M N : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
    [HasEqualizer (lawLhs M N) (lawRhs M N)] {A : C}
    (d : A ⟶ linearHom M N) : evaluationPoints M N 0 d = 0 := by
  have h := evaluationPoints_add M N (0 : A ⟶ M.X) 0 d
  rw [zero_add] at h
  exact (add_left_cancel (a := evaluationPoints M N 0 d)
    ((add_zero _).trans h)).symm

/-- For `q : V ⟶ W` and `f : W ⟶ linearHom M N`, classification commutes with parameter
substitution:
`homLinearMapFamilyEquiv V M N (q ≫ f) = (homLinearMapFamilyEquiv W M N f).reindex q`. -/
theorem homLinearMapFamilyEquiv_precomp {V W : C} (q : V ⟶ W)
    (M N : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
    [HasEqualizer (lawLhs M N) (lawRhs M N)] (f : W ⟶ linearHom M N) :
    homLinearMapFamilyEquiv V M N (q ≫ f) =
      (homLinearMapFamilyEquiv W M N f).reindex q := by
  ext
  simp only [homLinearMapFamilyEquiv_apply_hom,
    LinearMapFamily.reindex_hom, Category.assoc]

/-- For `q : V ⟶ W` and `a : LinearMapFamily W M N`, the inverse classifier commutes with
reindexing:
`(homLinearMapFamilyEquiv V M N).symm (a.reindex q) = q ≫ (homLinearMapFamilyEquiv W M
N).symm a`. -/
theorem homLinearMapFamilyEquiv_symm_reindex {V W : C} (q : V ⟶ W)
    (M N : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
    [HasEqualizer (lawLhs M N) (lawRhs M N)] (a : LinearMapFamily W M N) :
    (homLinearMapFamilyEquiv V M N).symm (a.reindex q) =
      q ≫ (homLinearMapFamilyEquiv W M N).symm a := by
  apply (homLinearMapFamilyEquiv V M N).injective
  rw [Equiv.apply_symm_apply, homLinearMapFamilyEquiv_precomp,
    Equiv.apply_symm_apply]

variable [MonoidalClosed C]

/-- Restrict a generalized family along a linear map of source modules. -/
noncomputable def LinearMapFamily.sourcePrecomp {W : C}
    {M M' N : ModuleObjCat R} (f : M' ⟶ M)
    (a : LinearMapFamily W M N) : LinearMapFamily W M' N :=
  { hom := a.hom ≫ (MonoidalClosed.pre f.hom).app N.X
    add_hom := by
      rw [Category.assoc, addLawLhs_precomp, ← Category.assoc, a.add_hom,
        Category.assoc, ← addLawRhs_precomp, ← Category.assoc]
    smul_hom := by
      rw [Category.assoc, smulLawLhs_precomp, ← Category.assoc, a.smul_hom,
        Category.assoc, ← smulLawRhs_precomp, ← Category.assoc] }

@[simp]
theorem LinearMapFamily.sourcePrecomp_hom {W : C}
    {M M' N : ModuleObjCat R} (f : M' ⟶ M)
    (a : LinearMapFamily W M N) :
    (a.sourcePrecomp f).hom =
      a.hom ≫ (MonoidalClosed.pre f.hom).app N.X := rfl

/-- Postcompose every member of a generalized linear family by a linear target map. -/
noncomputable def LinearMapFamily.targetPostcomp {W : C}
    {M N N' : ModuleObjCat R} (f : N ⟶ N')
    (a : LinearMapFamily W M N) : LinearMapFamily W M N' :=
  { hom := a.hom ≫ (ihom M.X).map f.hom
    add_hom := by
      rw [Category.assoc, addLawLhs_postcomp, ← Category.assoc, a.add_hom,
        Category.assoc, ← addLawRhs_postcomp, ← Category.assoc]
    smul_hom := by
      rw [Category.assoc, smulLawLhs_postcomp, ← Category.assoc, a.smul_hom,
        Category.assoc, ← smulLawRhs_postcomp, ← Category.assoc] }

@[simp]
theorem LinearMapFamily.targetPostcomp_hom {W : C}
    {M N N' : ModuleObjCat R} (f : N ⟶ N')
    (a : LinearMapFamily W M N) :
    (a.targetPostcomp f).hom = a.hom ≫ (ihom M.X).map f.hom := rfl

@[simp]
theorem LinearMapFamily.sourcePrecomp_id {W : C}
    {M N : ModuleObjCat R} (a : LinearMapFamily W M N) :
    a.sourcePrecomp (𝟙 M) = a := by
  ext
  simp only [sourcePrecomp_hom, id_hom, MonoidalClosed.pre_id,
    NatTrans.id_app, Category.comp_id]

@[simp]
theorem LinearMapFamily.sourcePrecomp_comp {W : C}
    {M M' M'' N : ModuleObjCat R} (f : M' ⟶ M) (g : M'' ⟶ M')
    (a : LinearMapFamily W M N) :
    (a.sourcePrecomp f).sourcePrecomp g = a.sourcePrecomp (g ≫ f) := by
  ext
  simp only [sourcePrecomp_hom, comp_hom, Category.assoc,
    ← NatTrans.comp_app, ← MonoidalClosed.pre_map]

@[simp]
theorem LinearMapFamily.targetPostcomp_id {W : C}
    {M N : ModuleObjCat R} (a : LinearMapFamily W M N) :
    a.targetPostcomp (𝟙 N) = a := by
  ext
  rw [targetPostcomp_hom, id_hom, (ihom M.X).map_id, Category.comp_id]

@[simp]
theorem LinearMapFamily.targetPostcomp_comp {W : C}
    {M N N' N'' : ModuleObjCat R} (f : N ⟶ N') (g : N' ⟶ N'')
    (a : LinearMapFamily W M N) :
    (a.targetPostcomp f).targetPostcomp g = a.targetPostcomp (f ≫ g) := by
  ext
  simp only [targetPostcomp_hom, comp_hom, Functor.map_comp, Category.assoc]

/-- Source and target changes of a generalized linear family commute. -/
theorem LinearMapFamily.sourcePrecomp_targetPostcomp {W : C}
    {M M' N N' : ModuleObjCat R} (f : M' ⟶ M) (g : N ⟶ N')
    (a : LinearMapFamily W M N) :
    (a.sourcePrecomp f).targetPostcomp g =
      (a.targetPostcomp g).sourcePrecomp f := by
  ext
  simp only [sourcePrecomp_hom, targetPostcomp_hom, Category.assoc]
  rw [MonoidalClosed.pre_comm_ihom_map]

/-- Reindexing the parameter object commutes with changing the source module. -/
theorem LinearMapFamily.reindex_sourcePrecomp {V W : C} (q : V ⟶ W)
    {M M' N : ModuleObjCat R} (f : M' ⟶ M)
    (a : LinearMapFamily W M N) :
    (a.sourcePrecomp f).reindex q = (a.reindex q).sourcePrecomp f := by
  ext
  simp only [reindex_hom, sourcePrecomp_hom, Category.assoc]

/-- Reindexing the parameter object commutes with changing the target module. -/
theorem LinearMapFamily.reindex_targetPostcomp {V W : C} (q : V ⟶ W)
    {M N N' : ModuleObjCat R} (f : N ⟶ N')
    (a : LinearMapFamily W M N) :
    (a.targetPostcomp f).reindex q = (a.reindex q).targetPostcomp f := by
  ext
  simp only [reindex_hom, targetPostcomp_hom, Category.assoc]

/-- For `e : M ≅ M'` and `d : N ≅ N'`, the equivalence
`LinearMapFamily W M N ≃ LinearMapFamily W M' N'` sends `a` to
`(a.sourcePrecomp e.inv).targetPostcomp d.hom`; its inverse sends `a` to
`(a.targetPostcomp d.inv).sourcePrecomp e.hom`. -/
def linearMapFamilyCongrEquiv (W : C)
    {M M' N N' : ModuleObjCat R} (e : M ≅ M') (d : N ≅ N') :
    LinearMapFamily W M N ≃ LinearMapFamily W M' N' where
  toFun a := (a.sourcePrecomp e.inv).targetPostcomp d.hom
  invFun a := (a.targetPostcomp d.inv).sourcePrecomp e.hom
  left_inv a := by
    change (((a.sourcePrecomp e.inv).targetPostcomp d.hom).targetPostcomp d.inv).sourcePrecomp
      e.hom = a
    rw [LinearMapFamily.targetPostcomp_comp, d.hom_inv_id,
      LinearMapFamily.targetPostcomp_id, LinearMapFamily.sourcePrecomp_comp,
      e.hom_inv_id, LinearMapFamily.sourcePrecomp_id]
  right_inv a := by
    change (((a.targetPostcomp d.inv).sourcePrecomp e.hom).sourcePrecomp e.inv).targetPostcomp
      d.hom = a
    rw [LinearMapFamily.sourcePrecomp_comp, e.inv_hom_id,
      LinearMapFamily.sourcePrecomp_id, LinearMapFamily.targetPostcomp_comp,
      d.inv_hom_id, LinearMapFamily.targetPostcomp_id]

@[simp]
theorem linearMapFamilyCongrEquiv_apply_hom (W : C)
    {M M' N N' : ModuleObjCat R} (e : M ≅ M') (d : N ≅ N')
    (a : LinearMapFamily W M N) :
    (linearMapFamilyCongrEquiv W e d a).hom =
      a.hom ≫ (MonoidalClosed.pre e.inv.hom).app N.X ≫
        (ihom M'.X).map d.hom.hom := by
  change ((a.sourcePrecomp e.inv).targetPostcomp d.hom).hom = _
  rw [LinearMapFamily.targetPostcomp_hom, LinearMapFamily.sourcePrecomp_hom, Category.assoc]

/-- For `e : M ≅ M'`, `d : N ≅ N'` and `a : LinearMapFamily W M N`, the coordinate-change
classifier satisfies:
`(homLinearMapFamilyEquiv W M' N').symm (linearMapFamilyCongrEquiv W e d a) =
(homLinearMapFamilyEquiv W M N).symm a ≫ (linearHomCongrIso e d).hom`. -/
theorem homLinearMapFamilyEquiv_symm_linearMapFamilyCongrEquiv (W : C)
    [HasEqualizers C] {M M' N N' : ModuleObjCat R} (e : M ≅ M') (d : N ≅ N')
    (a : LinearMapFamily W M N) :
    (homLinearMapFamilyEquiv W M' N').symm
        (linearMapFamilyCongrEquiv W e d a) =
      (homLinearMapFamilyEquiv W M N).symm a ≫
        (linearHomCongrIso e d).hom := by
  apply (cancel_mono (linearHomι M' N')).1
  rw [homLinearMapFamilyEquiv_symm_comp_linearHomι, Category.assoc,
    linearHomCongrIso_hom_linearHomι, ← Category.assoc,
    homLinearMapFamilyEquiv_symm_comp_linearHomι,
    linearMapFamilyCongrEquiv_apply_hom]

/-- For `q : V ⟶ W`, `e : M ≅ M'`, `d : N ≅ N'` and `a : LinearMapFamily W M N`, coordinate
change satisfies:
`linearMapFamilyCongrEquiv V e d (a.reindex q) = (linearMapFamilyCongrEquiv W e d a).reindex
q`. -/
theorem linearMapFamilyCongrEquiv_reindex {V W : C} (q : V ⟶ W)
    {M M' N N' : ModuleObjCat R} (e : M ≅ M') (d : N ≅ N')
    (a : LinearMapFamily W M N) :
    linearMapFamilyCongrEquiv V e d (a.reindex q) =
      (linearMapFamilyCongrEquiv W e d a).reindex q := by
  ext
  simp only [linearMapFamilyCongrEquiv_apply_hom, LinearMapFamily.reindex_hom,
    Category.assoc]

omit [MonoidalClosed C] in
/-- Families of internal linear maps form a presheaf under parameter substitution. -/
@[reducible]
def linearMapFamilyPresheaf (M N : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)] : Cᵒᵖ ⥤ Type v where
  obj W := LinearMapFamily W.unop M N
  map {X Y} q := TypeCat.ofHom
    (fun f : LinearMapFamily X.unop M N ↦ f.reindex q.unop)
  map_id W := by
    ext f
    change (f.reindex (𝟙 W).unop).hom = f.hom
    rw [unop_id]
    simpa only using congrArg LinearMapFamily.hom f.reindex_id
  map_comp q p := by
    ext f
    change (f.reindex (p.unop ≫ q.unop)).hom =
      ((f.reindex q.unop).reindex p.unop).hom
    exact congrArg LinearMapFamily.hom (f.reindex_comp p.unop q.unop).symm

/-- For `e : M ≅ M'` and `d : N ≅ N'`, construct
`linearMapFamilyPresheaf M N ≅ linearMapFamilyPresheaf M' N'`.
The component at `Opposite.op W` is `(linearMapFamilyCongrEquiv W e d).toIso`. -/
noncomputable def linearMapFamilyPresheafCongrIso
    {M M' N N' : ModuleObjCat R} (e : M ≅ M') (d : N ≅ N') :
    linearMapFamilyPresheaf M N ≅ linearMapFamilyPresheaf M' N' :=
  NatIso.ofComponents
    (fun W ↦ (linearMapFamilyCongrEquiv W.unop e d).toIso)
    (by
      intro W W' q
      ext a
      change (linearMapFamilyCongrEquiv W'.unop e d (a.reindex q.unop)).hom =
        ((linearMapFamilyCongrEquiv W.unop e d a).reindex q.unop).hom
      exact congrArg LinearMapFamily.hom
        (linearMapFamilyCongrEquiv_reindex q.unop e d a))

/-- The component of the fixed-ring presheaf comparison satisfies:
`((linearMapFamilyPresheafCongrIso e d).app (Opposite.op W)).toEquiv =
linearMapFamilyCongrEquiv W e d`. -/
@[simp]
theorem linearMapFamilyPresheafCongrIso_app_toEquiv
    (W : C) {M M' N N' : ModuleObjCat R}
    (e : M ≅ M') (d : N ≅ N') :
    ((linearMapFamilyPresheafCongrIso e d).app
        (Opposite.op W)).toEquiv =
      linearMapFamilyCongrEquiv W e d := by
  rfl

omit [MonoidalClosed C] in
/-- The internal linear Hom represents the full presheaf of families over arbitrary parameter
objects. -/
noncomputable def linearMapFamilyPresheafRepresentableBy (M N : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
    [HasEqualizer (lawLhs M N) (lawRhs M N)] :
    (linearMapFamilyPresheaf M N).RepresentableBy (linearHom M N) where
  homEquiv {W} := homLinearMapFamilyEquiv W M N
  homEquiv_comp q f := homLinearMapFamilyEquiv_precomp q M N f

omit [MonoidalClosed C] in
/-- For `e : (linearMapFamilyPresheaf M N).RepresentableBy W`, the universal evaluation
determines every parameter morphism by the following injectivity statement:
`Function.Injective (fun f : V ⟶ W ↦ ((𝟙 M.X) ⊗ₘ f) ≫ MonoidalClosed.uncurry (e.homEquiv (𝟙
W)).hom)`. -/
theorem representableByUniversalEvaluation_right_injective {V W : C}
    (M N : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
    (e : (linearMapFamilyPresheaf M N).RepresentableBy W) :
    Function.Injective (fun f : V ⟶ W ↦
      ((𝟙 M.X) ⊗ₘ f) ≫
        MonoidalClosed.uncurry (e.homEquiv (𝟙 W)).hom) := by
  intro f g h
  apply e.homEquiv.injective
  conv_lhs => rw [e.homEquiv_eq]
  conv_rhs => rw [e.homEquiv_eq]
  change (e.homEquiv (𝟙 W)).reindex f =
    (e.homEquiv (𝟙 W)).reindex g
  apply LinearMapFamily.ext
  apply MonoidalClosed.uncurry_injective
  change MonoidalClosed.uncurry (f ≫ (e.homEquiv (𝟙 W)).hom) =
    MonoidalClosed.uncurry (g ≫ (e.homEquiv (𝟙 W)).hom)
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left]
  simpa only [MonoidalCategory.id_tensorHom] using h

omit [MonoidalClosed C] in
/-- For `e : (linearMapFamilyPresheaf M N).RepresentableBy W` and
`hev : MonoidalClosed.uncurry (e.homEquiv (𝟙 W)).hom = ev`, assume
`hg : (p.hom.hom ⊗ₘ g.hom) ≫ ev = ev ≫ q.hom.hom` and
`hg' : (p.hom.hom ⊗ₘ g'.hom) ≫ ev = ev ≫ q.hom.hom`. Then:
`g = g'`. -/
theorem representableByUniversalEvaluation_iso_ext {W : C}
    (M N : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
    (e : (linearMapFamilyPresheaf M N).RepresentableBy W)
    (ev : M.X ⊗ W ⟶ N.X)
    (hev : MonoidalClosed.uncurry (e.homEquiv (𝟙 W)).hom = ev)
    (p : M ≅ M) (q : N ≅ N) (g g' : W ≅ W)
    (hg : (p.hom.hom ⊗ₘ g.hom) ≫ ev = ev ≫ q.hom.hom)
    (hg' : (p.hom.hom ⊗ₘ g'.hom) ≫ ev = ev ≫ q.hom.hom) :
    g = g' := by
  apply Iso.ext
  apply representableByUniversalEvaluation_right_injective M N e
  have hgg : (p.hom.hom ⊗ₘ g.hom) ≫ ev =
      (p.hom.hom ⊗ₘ g'.hom) ≫ ev :=
    hg.trans hg'.symm
  let pC : M.X ≅ M.X :=
    { hom := p.hom.hom
      inv := p.inv.hom
      hom_inv_id := congrArg Hom.hom p.hom_inv_id
      inv_hom_id := congrArg Hom.hom p.inv_hom_id }
  change (pC.hom ⊗ₘ g.hom) ≫ ev =
    (pC.hom ⊗ₘ g'.hom) ≫ ev at hgg
  have huv := congrArg (fun z ↦ (pC.inv ⊗ₘ (𝟙 W)) ≫ z) hgg
  have hevgg : ((𝟙 M.X) ⊗ₘ g.hom) ≫ ev =
      ((𝟙 M.X) ⊗ₘ g'.hom) ≫ ev := by
    calc
      ((𝟙 M.X) ⊗ₘ g.hom) ≫ ev =
          (pC.inv ⊗ₘ (𝟙 W)) ≫ ((pC.hom ⊗ₘ g.hom) ≫ ev) := by
        rw [← Category.assoc,
          MonoidalCategory.tensorHom_comp_tensorHom,
          pC.inv_hom_id, Category.id_comp]
      _ = (pC.inv ⊗ₘ (𝟙 W)) ≫ ((pC.hom ⊗ₘ g'.hom) ≫ ev) := huv
      _ = ((𝟙 M.X) ⊗ₘ g'.hom) ≫ ev := by
        rw [← Category.assoc,
          MonoidalCategory.tensorHom_comp_tensorHom,
          pC.inv_hom_id, Category.id_comp]
  simpa only [hev] using hevgg

omit [MonoidalClosed C] in
/-- For `e : (linearMapFamilyPresheaf M N).RepresentableBy W`, the forward comparison classifies
the universal family:
`homLinearMapFamilyEquiv W M N (e.uniqueUpToIso (linearMapFamilyPresheafRepresentableBy M
N)).hom = e.homEquiv (𝟙 W)`. -/
theorem representableByUniqueUpToLinearHom_family {W : C} (M N : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
    [HasEqualizer (lawLhs M N) (lawRhs M N)]
    (e : (linearMapFamilyPresheaf M N).RepresentableBy W) :
    homLinearMapFamilyEquiv W M N
        (e.uniqueUpToIso (linearMapFamilyPresheafRepresentableBy M N)).hom =
      e.homEquiv (𝟙 W) := by
  let e' := linearMapFamilyPresheafRepresentableBy M N
  change e'.homEquiv (e'.homEquiv.symm (e.homEquiv (𝟙 W))) = _
  exact e'.homEquiv.apply_symm_apply _

omit [MonoidalClosed C] in
/-- For `e : (linearMapFamilyPresheaf M N).RepresentableBy W`, the forward comparison satisfies
the ambient inclusion equation:
`(e.uniqueUpToIso (linearMapFamilyPresheafRepresentableBy M N)).hom ≫ linearHomι M N =
(e.homEquiv (𝟙 W)).hom`. -/
@[reassoc]
theorem representableByUniqueUpToLinearHom_hom_linearHomι {W : C}
    (M N : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
    [HasEqualizer (lawLhs M N) (lawRhs M N)]
    (e : (linearMapFamilyPresheaf M N).RepresentableBy W) :
    (e.uniqueUpToIso (linearMapFamilyPresheafRepresentableBy M N)).hom ≫
        linearHomι M N =
      (e.homEquiv (𝟙 W)).hom :=
  congrArg LinearMapFamily.hom
    (representableByUniqueUpToLinearHom_family M N e)

omit [MonoidalClosed C] in
/-- For `e : (linearMapFamilyPresheaf M N).RepresentableBy W`, the forward comparison satisfies
the evaluation equation:
`((𝟙 M.X) ⊗ₘ (e.uniqueUpToIso (linearMapFamilyPresheafRepresentableBy M N)).hom) ≫
evaluation M N = MonoidalClosed.uncurry (e.homEquiv (𝟙 W)).hom`. -/
theorem representableByUniqueUpToLinearHom_evaluation {W : C}
    (M N : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
    [HasEqualizer (lawLhs M N) (lawRhs M N)]
    (e : (linearMapFamilyPresheaf M N).RepresentableBy W) :
    ((𝟙 M.X) ⊗ₘ
        (e.uniqueUpToIso (linearMapFamilyPresheafRepresentableBy M N)).hom) ≫
      evaluation M N =
    MonoidalClosed.uncurry (e.homEquiv (𝟙 W)).hom := by
  rw [MonoidalCategory.id_tensorHom]
  change (M.X ◁
      (e.uniqueUpToIso (linearMapFamilyPresheafRepresentableBy M N)).hom) ≫
        MonoidalClosed.uncurry (linearHomι M N) = _
  rw [← MonoidalClosed.uncurry_natural_left,
    representableByUniqueUpToLinearHom_hom_linearHomι]

omit [MonoidalClosed C] in
/-- For `e : (linearMapFamilyPresheaf M N).RepresentableBy W`, the inverse comparison satisfies
the evaluation equation:
`(M.X ◁ (e.uniqueUpToIso (linearMapFamilyPresheafRepresentableBy M N)).inv) ≫
MonoidalClosed.uncurry (e.homEquiv (𝟙 W)).hom = evaluation M N`. -/
theorem representableByUniqueUpToLinearHom_inv_evaluation {W : C}
    (M N : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
    [HasEqualizer (lawLhs M N) (lawRhs M N)]
    (e : (linearMapFamilyPresheaf M N).RepresentableBy W) :
    (M.X ◁ (e.uniqueUpToIso (linearMapFamilyPresheafRepresentableBy M N)).inv) ≫
      MonoidalClosed.uncurry (e.homEquiv (𝟙 W)).hom = evaluation M N := by
  rw [← representableByUniqueUpToLinearHom_evaluation M N e,
    MonoidalCategory.id_tensorHom, ← Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

end CategoryTheory.ModuleObjCat
