/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrumPushout
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.ZMod.Basic

/-!
The common polynomial generator goes to `X₀` on the left and `X₀ + 1` on the right.
Compatible evaluations have shared value `5` and distinct private values `7` and `11`.
A second right evaluation gives shared value `6` and cannot extend.
-/

noncomputable section

open CategoryTheory Limits Opposite MonoidalCategory WeilSpectrum
open scoped RingObj CommRingObj

namespace WeilSpectrumPushoutTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev K := ZMod 17
private abbrev E := CommAlgCat.of K (Polynomial K)
private abbrev A := CommAlgCat.of K (MvPolynomial (Fin 2) K)

private def left : E ⟶ A := CommAlgCat.ofHom (Polynomial.aeval (MvPolynomial.X 0))
private def right : E ⟶ A := CommAlgCat.ofHom (Polynomial.aeval (MvPolynomial.X 0 + 1))

private theorem left_X : left.hom Polynomial.X = MvPolynomial.X 0 := Polynomial.aeval_X _
private theorem right_X : right.hom Polynomial.X = MvPolynomial.X 0 + 1 := Polynomial.aeval_X _

private abbrev c := PushoutCocone.mk (pushout.inl left right) (pushout.inr left right)
  (pushout.condition (f := left) (g := right))

private abbrev hc : IsColimit c := pushoutIsPushout left right

private def scalars : K →+* (𝟙_ (Type) ⟶ K) where
  toFun n := ↾fun _ ↦ n
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def point (values : Fin 2 → K) (T : Type) : PointHom scalars (A : Type) T :=
  let := PolynomialLocus.scalarAlgebra K scalars T
  MvPolynomial.aeval (fun j ↦ ↾fun _ ↦ values j)

private theorem point_X (values : Fin 2 → K) (T : Type) (j : Fin 2) :
    point values T (MvPolynomial.X j) = (↾fun _ : T ↦ values j) := by
  let := PolynomialLocus.scalarAlgebra K scalars T
  exact MvPolynomial.aeval_X _ _

private abbrev leftValues : Fin 2 → K := ![5, 7]
private abbrev rightValues : Fin 2 → K := ![4, 11]
private abbrev badValues : Fin 2 → K := ![5, 11]
private abbrev unitStage := (𝟙_ (Type))

private theorem compatible (T : Type) :
    let := PolynomialLocus.scalarAlgebra K scalars T
    (point leftValues T).comp left.hom = (point rightValues T).comp right.hom := by
  let := PolynomialLocus.scalarAlgebra K scalars T
  apply Polynomial.algHom_ext
  rw [AlgHom.comp_apply, AlgHom.comp_apply, left_X, right_X, map_add, map_one, point_X, point_X]
  apply ConcreteCategory.hom_ext
  intro x
  change (5 : K) = 4 + 1
  decide

private abbrev constPoint := (Functor.const (Type)ᵒᵖ).obj (PUnit : Type)

private def family (values : Fin 2 → K) : constPoint ⟶ presheaf scalars (A : Type) where
  app T := ↾fun _ ↦ point values T.unop
  naturality {X Y} f := by
    apply ConcreteCategory.hom_ext
    intro t
    let := PolynomialLocus.scalarAlgebra K scalars Y.unop
    apply MvPolynomial.algHom_ext
    intro j
    change point values Y.unop (MvPolynomial.X j) =
      (((presheaf scalars (A : Type)).map f (point values X.unop)) :
        PointHom scalars (A : Type) Y.unop) (MvPolynomial.X j)
    rw [presheaf_map_apply, point_X, point_X]
    rfl

private def sample : PullbackCone
    ((presheafFunctor scalars).map left.op) ((presheafFunctor scalars).map right.op) :=
  PullbackCone.mk (family leftValues) (family rightValues) (by
    apply NatTrans.ext
    funext T
    apply ConcreteCategory.hom_ext
    intro x
    exact compatible T.unop)

private abbrev lifted : PointHom scalars (c.pt : Type) unitStage :=
  ((pushoutPresheafIsLimit scalars hc).lift sample).app (op unitStage) PUnit.unit

-- Evaluate the actual lift on both private generators in the native algebra pushout.
example : lifted (c.inl.hom (MvPolynomial.X (1 : Fin 2))) PUnit.unit = (7 : K) ∧
    lifted (c.inr.hom (MvPolynomial.X (1 : Fin 2))) PUnit.unit = (11 : K) := by
  constructor
  · have h := congrArg (fun p : constPoint ⟶ presheaf scalars (A : Type) ↦
      p.app (op unitStage) PUnit.unit (MvPolynomial.X (1 : Fin 2)) PUnit.unit)
      ((pushoutPresheafIsLimit scalars hc).fac sample WalkingCospan.left)
    change lifted (c.inl.hom (MvPolynomial.X (1 : Fin 2))) PUnit.unit = _ at h
    exact h.trans (ConcreteCategory.congr_hom (point_X leftValues unitStage 1) PUnit.unit)
  · have h := congrArg (fun p : constPoint ⟶ presheaf scalars (A : Type) ↦
      p.app (op unitStage) PUnit.unit (MvPolynomial.X (1 : Fin 2)) PUnit.unit)
      ((pushoutPresheafIsLimit scalars hc).fac sample WalkingCospan.right)
    change lifted (c.inr.hom (MvPolynomial.X (1 : Fin 2))) PUnit.unit = _ at h
    exact h.trans (ConcreteCategory.congr_hom (point_X rightValues unitStage 1) PUnit.unit)

private abbrev cone := pushoutPresheafCone scalars c

private def nativePoint : PointHom scalars (c.pt : Type) unitStage :=
  let := PolynomialLocus.scalarAlgebra K scalars unitStage
  (pushout.desc (CommAlgCat.ofHom (point leftValues unitStage))
    (CommAlgCat.ofHom (point rightValues unitStage))
    (CommAlgCat.hom_ext (compatible unitStage))).hom

-- Read the spectrum projections on a point supplied directly by the native algebra pushout.
example : cone.fst.app (op unitStage) nativePoint = point leftValues unitStage ∧
    cone.snd.app (op unitStage) nativePoint = point rightValues unitStage := by
  let := PolynomialLocus.scalarAlgebra K scalars unitStage
  let l := CommAlgCat.ofHom (point leftValues unitStage)
  let r := CommAlgCat.ofHom (point rightValues unitStage)
  have w : left ≫ l = right ≫ r := CommAlgCat.hom_ext (compatible unitStage)
  exact ⟨congrArg CommAlgCat.Hom.hom (pushout.inl_desc l r w),
    congrArg CommAlgCat.Hom.hom (pushout.inr_desc l r w)⟩

-- The two actual spectrum projections recover separately supplied algebra points.
example : cone.fst.app (op unitStage) lifted = point leftValues unitStage ∧
    cone.snd.app (op unitStage) lifted = point rightValues unitStage :=
  ⟨congrArg (fun p : constPoint ⟶ presheaf scalars (A : Type) ↦ p.app (op unitStage) PUnit.unit)
      ((pushoutPresheafIsLimit scalars hc).fac sample WalkingCospan.left),
    congrArg (fun p : constPoint ⟶ presheaf scalars (A : Type) ↦ p.app (op unitStage) PUnit.unit)
      ((pushoutPresheafIsLimit scalars hc).fac sample WalkingCospan.right)⟩

-- The pullback lift evaluates to pushout descent, not a separate polynomial assembly.
example : lifted = pushoutPoint scalars hc (point leftValues unitStage)
    (point rightValues unitStage) (compatible unitStage) :=
  pushoutPresheafIsLimit_lift_app scalars hc sample (op unitStage) PUnit.unit

example : left ≠ right := by
  intro h
  have atX := congrArg (fun q : E ⟶ A ↦
    point leftValues unitStage (q.hom Polynomial.X) PUnit.unit) h
  rw [left_X, right_X, map_add, map_one, point_X] at atX
  exact (by decide : (5 : K) ≠ 5 + 1) atX

private theorem incompatible :
    letI := PolynomialLocus.scalarAlgebra K scalars unitStage
    (point leftValues unitStage).comp left.hom ≠ (point badValues unitStage).comp right.hom := by
  let := PolynomialLocus.scalarAlgebra K scalars unitStage
  intro h
  have atX := congrArg (fun p : PointHom scalars (E : Type) unitStage ↦
    p Polynomial.X PUnit.unit) h
  change point leftValues unitStage (left.hom Polynomial.X) PUnit.unit =
    point badValues unitStage (right.hom Polynomial.X) PUnit.unit at atX
  rw [left_X, right_X, map_add, map_one, point_X, point_X] at atX
  exact (by decide : (5 : K) ≠ 5 + 1) atX

-- The incompatible pair cannot be the two legs of any actual algebra point.
example : ¬ ∃ p : PointHom scalars (c.pt : Type) unitStage,
    cone.fst.app (op unitStage) p = point leftValues unitStage ∧
    cone.snd.app (op unitStage) p = point badValues unitStage := by
  rintro ⟨p, hleft, hright⟩
  apply incompatible
  have h := conePointCondition scalars cone (op unitStage) p
  simpa only [hleft, hright] using h

/-! The relative spectrum of an algebra in the category of types is represented by its
ordinary algebra point type: a map into that type is a family of algebra points. -/
private def evaluateAt {T : Type} (t : T) :
    letI := PolynomialLocus.scalarAlgebra K scalars T
    (T ⟶ K) →ₐ[K] K :=
  let := PolynomialLocus.scalarAlgebra K scalars T
  { toFun := fun f ↦ f t
    map_zero' := rfl
    map_one' := rfl
    map_add' _ _ := rfl
    map_mul' _ _ := rfl
    commutes' _ := rfl }

private def representation (V : CommAlgCat K) :
    (presheaf scalars (V : Type)).RepresentableBy ((V : Type) →ₐ[K] K) where
  homEquiv {T} := by
    let := PolynomialLocus.scalarAlgebra K scalars T
    refine
      { toFun := fun f ↦
          { toFun := fun a ↦ ↾fun t ↦ f t a
            map_zero' := ConcreteCategory.hom_ext _ _ fun t ↦ map_zero (f t)
            map_one' := ConcreteCategory.hom_ext _ _ fun t ↦ map_one (f t)
            map_add' a b := ConcreteCategory.hom_ext _ _ fun t ↦ map_add (f t) a b
            map_mul' a b := ConcreteCategory.hom_ext _ _ fun t ↦ map_mul (f t) a b
            commutes' a := ConcreteCategory.hom_ext _ _ fun t ↦ (f t).commutes a }
        invFun := fun p ↦ ↾fun t ↦ (evaluateAt t).comp p
        left_inv := ?_
        right_inv := ?_ }
    · intro f
      apply ConcreteCategory.hom_ext
      intro t
      apply AlgHom.ext
      intro a
      rfl
    · intro p
      apply AlgHom.ext
      intro a
      apply ConcreteCategory.hom_ext
      intro t
      rfl
  homEquiv_comp _ _ := by
    rfl

private abbrev eE := representation E
private abbrev eA := representation A
private abbrev eP := representation c.pt

private def representedSample : PullbackCone (map eA eE left.hom) (map eA eE right.hom) :=
  PullbackCone.mk (↾fun _ : PUnit ↦ MvPolynomial.aeval leftValues)
    (↾fun _ : PUnit ↦ MvPolynomial.aeval rightValues) (by
      apply ConcreteCategory.hom_ext
      intro _
      apply Polynomial.algHom_ext
      change MvPolynomial.aeval leftValues (left.hom Polynomial.X) =
        MvPolynomial.aeval rightValues (right.hom Polynomial.X)
      rw [left_X, right_X, map_add, map_one, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      decide)

private abbrev representedLimit := pushoutRepresentingIsLimit scalars eE eA eA eP hc
private abbrev representedLift := representedLimit.lift representedSample PUnit.unit

-- The represented pullback has the two existing spectrum maps as its actual legs.
example : (map eP eA c.inl.hom) representedLift (MvPolynomial.X (1 : Fin 2)) = (7 : K) ∧
    (map eP eA c.inr.hom) representedLift (MvPolynomial.X (1 : Fin 2)) = (11 : K) := by
  constructor
  · have h := ConcreteCategory.congr_hom (representedLimit.fac representedSample
      WalkingCospan.left) PUnit.unit
    exact (congrArg (fun p : (A : Type) →ₐ[K] K ↦ p (MvPolynomial.X (1 : Fin 2))) h).trans
      (MvPolynomial.aeval_X leftValues 1)
  · have h := ConcreteCategory.congr_hom (representedLimit.fac representedSample
      WalkingCospan.right) PUnit.unit
    exact (congrArg (fun p : (A : Type) →ₐ[K] K ↦ p (MvPolynomial.X (1 : Fin 2))) h).trans
      (MvPolynomial.aeval_X rightValues 1)

-- Unfold the presheaf lift to the native algebra descender before computing either leg.
example : lifted (c.inl.hom (MvPolynomial.X (1 : Fin 2))) PUnit.unit = (7 : K) ∧
    lifted (c.inr.hom (MvPolynomial.X (1 : Fin 2))) PUnit.unit = (11 : K) := by
  let := PolynomialLocus.scalarAlgebra K scalars unitStage
  let l := CommAlgCat.ofHom (point leftValues unitStage)
  let r := CommAlgCat.ofHom (point rightValues unitStage)
  have w : left ≫ l = right ≫ r := CommAlgCat.hom_ext (compatible unitStage)
  let m := pushout.desc l r w
  let generator : A := MvPolynomial.X (1 : Fin 2)
  change m.hom (c.inl.hom generator) PUnit.unit = (7 : K) ∧
    m.hom (c.inr.hom generator) PUnit.unit = (11 : K)
  let read (p : A ⟶ CommAlgCat.of K (unitStage ⟶ K)) := p.hom generator PUnit.unit
  exact ⟨(congrArg read (pushout.inl_desc l r w)).trans
      (ConcreteCategory.congr_hom (point_X leftValues unitStage 1) PUnit.unit),
    (congrArg read (pushout.inr_desc l r w)).trans
      (ConcreteCategory.congr_hom (point_X rightValues unitStage 1) PUnit.unit)⟩

private abbrev representedLiftPoint : (c.pt : Type) →ₐ[K] K := representedLift

-- Unfold the represented lift to native algebra descent followed by evaluation of its family.
example : representedLiftPoint (c.inl.hom (MvPolynomial.X (1 : Fin 2))) = (7 : K) ∧
    representedLiftPoint (c.inr.hom (MvPolynomial.X (1 : Fin 2))) = (11 : K) := by
  let := PolynomialLocus.scalarAlgebra K scalars representedSample.pt
  let l := CommAlgCat.ofHom (eA.homEquiv representedSample.fst)
  let r := CommAlgCat.ofHom (eA.homEquiv representedSample.snd)
  have w : left ≫ l = right ≫ r := by
    apply CommAlgCat.hom_ext
    apply Polynomial.algHom_ext
    apply ConcreteCategory.hom_ext
    intro t
    change MvPolynomial.aeval leftValues (left.hom Polynomial.X) =
      MvPolynomial.aeval rightValues (right.hom Polynomial.X)
    rw [left_X, right_X, map_add, map_one, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    decide
  let m := pushout.desc l r w
  let generator : A := MvPolynomial.X (1 : Fin 2)
  let ev := evaluateAt (T := representedSample.pt) PUnit.unit
  change (ev.comp m.hom) (c.inl.hom generator) = (7 : K) ∧
    (ev.comp m.hom) (c.inr.hom generator) = (11 : K)
  let read (p : A ⟶ CommAlgCat.of K (representedSample.pt ⟶ K)) := ev (p.hom generator)
  exact ⟨(congrArg read (pushout.inl_desc l r w)).trans (MvPolynomial.aeval_X leftValues 1),
    (congrArg read (pushout.inr_desc l r w)).trans (MvPolynomial.aeval_X rightValues 1)⟩

end WeilSpectrumPushoutTest
