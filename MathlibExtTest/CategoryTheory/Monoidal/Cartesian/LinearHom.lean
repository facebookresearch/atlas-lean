/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleDual
public import Mathlib.CategoryTheory.Monoidal.Closed.Types
public import Mathlib.CategoryTheory.Limits.Types.Equalizers

/-!
Consumer tests for internal linear Hom. The first section uses only the three specific closed
objects and the single defining equalizer. The concrete tests classify a family of right
multiplications over an arbitrary, possibly noncommutative, ordinary ring.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj RingObj ModuleObj

universe v u

namespace LinearHomTest

section MinimalAssumptions

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [RingObj R] (M N : ModuleObjCat R)
  [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
  [HasEqualizer (ModuleObjCat.lawLhs M N) (ModuleObjCat.lawRhs M N)]

open ModuleObjCat

example {W : C} (f : W ⟶ linearHom M N) :
    (homLinearMapFamilyEquiv W M N).symm (homLinearMapFamilyEquiv W M N f) = f :=
  Equiv.symm_apply_apply _ _

example {W : C} (a : LinearMapFamily W M N) :
    (M.X ◁ (homLinearMapFamilyEquiv W M N).symm a) ≫ evaluation M N =
      MonoidalClosed.uncurry a.hom :=
  homLinearMapFamilyEquiv_symm_evaluation W M N a

example {V W : C} (q : V ⟶ W) (a : LinearMapFamily W M N) :
    (homLinearMapFamilyEquiv V M N).symm (a.reindex q) =
      q ≫ (homLinearMapFamilyEquiv W M N).symm a :=
  homLinearMapFamilyEquiv_symm_reindex q M N a

example {A B : C} (q : B ⟶ A) (r : A ⟶ R) (v : A ⟶ M.X)
    (d : A ⟶ linearHom M N) :
    q ≫ evaluationPoints M N (r • v) d =
      (q ≫ r) • evaluationPoints M N (q ≫ v) (q ≫ d) := by
  rw [evaluationPoints_smul, ModObj.comp_smul, evaluationPoints_reindex]

example {A : C} (v w : A ⟶ M.X) (d : A ⟶ linearHom M N) :
    evaluationPoints M N (v + w) d =
      evaluationPoints M N v d + evaluationPoints M N w d :=
  evaluationPoints_add M N v w d

example {A : C} (d : A ⟶ linearHom M N) : evaluationPoints M N 0 d = 0 :=
  evaluationPoints_zero M N d

example {L : C} (i : L ⟶ ambientHom M N)
    (hi : i ≫ lawLhs M N = i ≫ lawRhs M N)
    (hL : IsLimit (Fork.ofι i hi)) :
    (linearHomIsoOfIsLimit i hi hL).inv ≫ i = linearHomι M N :=
  linearHomIsoOfIsLimit_inv_inclusion i hi hL

example {W : C} (e : (linearMapFamilyPresheaf M N).RepresentableBy W) :
    (M.X ◁ (e.uniqueUpToIso (linearMapFamilyPresheafRepresentableBy M N)).inv) ≫
      MonoidalClosed.uncurry (e.homEquiv (𝟙 W)).hom = evaluation M N :=
  representableByUniqueUpToLinearHom_inv_evaluation M N e

end MinimalAssumptions

section Functoriality

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  [MonoidalClosed C] [HasEqualizers C] {R : C} [RingObj R]
  {M N P : ModuleObjCat R}

open ModuleObjCat

example (e : M ≅ N) (d : N ≅ P) :
    precompIso (e.trans d) (regular R) =
      (precompIso d (regular R)).trans (precompIso e (regular R)) := by
  apply Iso.ext
  exact precomp_comp e.hom d.hom

example (e : M ≅ N) {A : C} (v : A ⟶ M.X) (d : A ⟶ dual R M) :
    evaluationPoints N (regular R) (v ≫ e.hom.hom) (d ≫ (dualIso e).inv) =
      evaluationPoints M (regular R) v d :=
  evaluationPoints_inverse_dualIso e v d

example (h : M ⟶ N) {A W : C} (a : W ⟶ dual R N) (d : A ⟶ W)
    (v : A ⟶ M.X) :
    evaluationPoints M (regular R) v
      (d ≫ (a ≫ (dualFunctor R).map h.op)) =
        evaluationPoints N (regular R) (v ≫ h.hom) (d ≫ a) :=
  dualCompositeEvaluation_points h a _ rfl v d

example (e : M ≅ N) : dualIso e = (dualFunctor R).mapIso e.op := rfl

end Functoriality

section FixedPostcomposition

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [RingObj R] (M : ModuleObjCat R) {N P : ModuleObjCat R}
  [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
  [HasEqualizer (ModuleObjCat.lawLhs M N) (ModuleObjCat.lawRhs M N)]
  [HasEqualizer (ModuleObjCat.lawLhs M P) (ModuleObjCat.lawRhs M P)]

open ModuleObjCat

/-- Target change retains the exact native inclusions without any closedness for its targets. -/
example (f : N ⟶ P) : postcomp f ≫ linearHomι M P =
    linearHomι M N ≫ (ihom M.X).map f.hom := postcomp_linearHomι f

example (f : N ⟶ P) {A : C} (x : A ⟶ M.X) (φ : A ⟶ linearHom M N) :
    evaluationPoints M P x (φ ≫ postcomp f) = evaluationPoints M N x φ ≫ f.hom :=
  evaluationPoints_postcomp f x φ

example (e : N ≅ P) : (postcompIso M e).inv = postcomp e.inv := rfl

end FixedPostcomposition

section FixedPrecomposition

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [RingObj R] {M N : ModuleObjCat R} (P : ModuleObjCat R)
  [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
  [Closed N.X] [Closed (N.X ⊗ N.X)] [Closed (R ⊗ N.X)]
  [HasEqualizer (ModuleObjCat.lawLhs N P) (ModuleObjCat.lawRhs N P)]
  [HasEqualizer (ModuleObjCat.lawLhs M P) (ModuleObjCat.lawRhs M P)]

open ModuleObjCat

example (f : M ⟶ N) : precomp f P ≫ linearHomι M P =
    linearHomι N P ≫ (MonoidalClosed.pre f.hom).app P.X := precomp_linearHomι f P

example (f : M ⟶ N) {A : C} (x : A ⟶ M.X) (φ : A ⟶ linearHom N P) :
    evaluationPoints M P x (φ ≫ precomp f P) = evaluationPoints N P (x ≫ f.hom) φ :=
  evaluationPoints_precomp f P x φ

example (e : M ≅ N) : (precompIso e P).inv = precomp e.inv P := rfl

end FixedPrecomposition

section FixedNaturality

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [RingObj R] {M M' N N' : ModuleObjCat R}
  [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
  [Closed M'.X] [Closed (M'.X ⊗ M'.X)] [Closed (R ⊗ M'.X)]
  [HasEqualizer (ModuleObjCat.lawLhs M N) (ModuleObjCat.lawRhs M N)]
  [HasEqualizer (ModuleObjCat.lawLhs M' N) (ModuleObjCat.lawRhs M' N)]
  [HasEqualizer (ModuleObjCat.lawLhs M N') (ModuleObjCat.lawRhs M N')]
  [HasEqualizer (ModuleObjCat.lawLhs M' N') (ModuleObjCat.lawRhs M' N')]

open ModuleObjCat

/-- Interchange uses only the four selected Hom equalizers, not all equalizers in the category. -/
example (f : M' ⟶ M) (g : N ⟶ N') :
    precomp f N ≫ postcomp g = postcomp g ≫ precomp f N' := precomp_postcomp f g

end FixedNaturality

section FixedDual

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [RingObj R] {M N : ModuleObjCat R}
  [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
  [Closed N.X] [Closed (N.X ⊗ N.X)] [Closed (R ⊗ N.X)]
  [HasEqualizer (ModuleObjCat.lawLhs M (ModuleObjCat.regular R))
    (ModuleObjCat.lawRhs M (ModuleObjCat.regular R))]
  [HasEqualizer (ModuleObjCat.lawLhs N (ModuleObjCat.regular R))
    (ModuleObjCat.lawRhs N (ModuleObjCat.regular R))]

open ModuleObjCat

example (e : M ≅ N) {A : C} (x : A ⟶ M.X) (φ : A ⟶ dual R M) :
    evaluationPoints N (regular R) (x ≫ e.hom.hom) (φ ≫ (dualIso e).inv) =
      evaluationPoints M (regular R) x φ := evaluationPoints_inverse_dualIso e x φ

example (f : M ⟶ N) {A : C} (φ : A ⟶ dual R N) :
    (M.X ◁ (φ ≫ precomp f (regular R))) ≫ evaluation M (regular R) =
      (f.hom ⊗ₘ φ) ≫ evaluation N (regular R) := dualEvaluation_precomp f φ

end FixedDual

noncomputable section Types

@[instance_reducible]
private def typeRingObj (S : Type u) [Ring S] : RingObj (C := Type u) S where
  zero := ↾fun _ ↦ 0
  add := ↾fun p ↦ p.1 + p.2
  neg := ↾fun x ↦ -x
  one := ↾fun _ ↦ 1
  mul := ↾fun p ↦ p.1 * p.2
  zero_add := by ext p; exact _root_.zero_add p.2
  add_zero := by ext p; exact _root_.add_zero p.1
  add_assoc := by ext p; exact _root_.add_assoc p.1.1 p.1.2 p.2
  left_neg := by ext x; exact neg_add_cancel x
  right_neg := by ext x; exact add_neg_cancel x
  add_comm := by ext p; exact _root_.add_comm p.2 p.1
  one_mul := by ext p; exact _root_.one_mul p.2
  mul_one := by ext p; exact _root_.mul_one p.1
  mul_assoc := by ext p; exact _root_.mul_assoc p.1.1 p.1.2 p.2
  mul_add := by ext p; exact _root_.mul_add p.1 p.2.1 p.2.2
  add_mul := by ext p; exact _root_.add_mul p.1.1 p.1.2 p.2

local instance (S : Type u) [Ring S] : RingObj (C := Type u) S := typeRingObj S

open ModuleObjCat

private def rightMultiplyFamily (S : Type u) [Ring S] :
    LinearMapFamily S (regular S) (regular S) :=
  LinearMapFamily.ofEvaluation S (regular S) (regular S)
    (show S ⊗ S ⟶ S from ↾fun p : S × S ↦ p.1 * p.2)
    (by
      ext p
      change (S × S) × S at p
      change (p.1.1 + p.1.2) * p.2 = p.1.1 * p.2 + p.1.2 * p.2
      exact _root_.add_mul _ _ _)
    (by
      ext p
      change (S × S) × S at p
      change (p.1.1 * p.1.2) * p.2 = p.1.1 * (p.1.2 * p.2)
      exact _root_.mul_assoc _ _ _)

private def rightMultiplyClassifier (S : Type u) [Ring S] : S ⟶ dual S (regular S) :=
  (homLinearMapFamilyEquiv S (regular S) (regular S)).symm (rightMultiplyFamily S)

private theorem rightMultiply_evaluation (S : Type u) [Ring S] (x a : S) :
    ModuleObjCat.evaluation (regular S) (regular S) (x, rightMultiplyClassifier S a) =
      x * a := by
  have hc := homLinearMapFamilyEquiv_symm_evaluation S (regular S) (regular S)
    (rightMultiplyFamily S)
  change ((regular S).X ◁ rightMultiplyClassifier S) ≫
      ModuleObjCat.evaluation (regular S) (regular S) =
    MonoidalClosed.uncurry (MonoidalClosed.curry
      (show S ⊗ S ⟶ S from ↾fun p : S × S ↦ p.1 * p.2)) at hc
  rw [MonoidalClosed.uncurry_curry] at hc
  have h := congrArg (fun f : (regular S).X ⊗ S ⟶ (regular S).X ↦ f (x, a)) hc
  change ModuleObjCat.evaluation (regular S) (regular S)
    (x, rightMultiplyClassifier S a) = x * a at h
  exact h

example (S : Type u) [Ring S] (a : S) :
    ModuleObjCat.evaluation (regular S) (regular S) ((0 : S), rightMultiplyClassifier S a) =
      (0 : S) := by
  rw [rightMultiply_evaluation]
  exact MulZeroClass.zero_mul a

example (S : Type u) [Ring S] [Nontrivial S] :
    rightMultiplyClassifier S (1 : S) ≠ rightMultiplyClassifier S 0 := by
  intro h
  have he := congrArg (fun d ↦ ModuleObjCat.evaluation (regular S) (regular S) ((1 : S), d)) h
  rw [rightMultiply_evaluation, rightMultiply_evaluation,
    _root_.one_mul, _root_.one_mul] at he
  have hs : (1 : S) = (0 : S) := he
  exact one_ne_zero hs

end Types

end LinearHomTest
