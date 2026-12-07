/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrumTargetPullback
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.Category.Ring.Constructions

/-!
Two polynomial points into `ℤ × ℤ` have values `(2,5)` and `(7,2)` on the generator.
They agree after the first and second projections, respectively. The native pullback lift
recovers both values. A third point with generator `(7,3)` has a different common value.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open scoped CommRingObj RingObj

namespace WeilSpectrumTargetPullbackTests

open WeilSpectrum

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev factor := CommRingObjCat.mk (ℤ × ℤ)
private abbrev base := CommRingObjCat.mk ℤ

private def typeMap {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    CommRingObjCat.mk A ⟶ CommRingObjCat.mk B where
  hom := ↾fun a ↦ f a
  isRingHom :=
    { zero_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ f.map_zero)
      add_hom := ConcreteCategory.hom_ext _ _ (fun ab ↦ f.map_add ab.1 ab.2)
      one_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ f.map_one)
      mul_hom := ConcreteCategory.hom_ext _ _ (fun ab ↦ f.map_mul ab.1 ab.2) }

private abbrev first := RingHom.fst ℤ ℤ
private abbrev second := RingHom.snd ℤ ℤ
private abbrev f : factor ⟶ base := typeMap first
private abbrev g : factor ⟶ base := typeMap second
private abbrev ringCone :=
  CommRingCat.pullbackCone (CommRingCat.ofHom first) (CommRingCat.ofHom second)
private abbrev carrier := CommRingObjCat.mk (ringCone.pt : Type)
private abbrev p : carrier ⟶ factor := typeMap ringCone.fst.hom
private abbrev q : carrier ⟶ factor := typeMap ringCone.snd.hom

private theorem carrierPullback : IsPullback p.hom q.hom f.hom g.hom := by
  have h : p.hom ≫ f.hom = q.hom ≫ g.hom := ConcreteCategory.hom_ext _ _ (fun x ↦ x.property)
  exact IsPullback.of_isLimit' ⟨h⟩ (Types.pullbackLimitCone f.hom g.hom).isLimit

private abbrev T := 𝟙_ (Type 0)
private abbrev W := MvPolynomial Unit ℤ
private abbrev scalar (A : CommRingObjCat (Type 0)) := Int.castRingHom (T ⟶ A.X)

private theorem scalarCondition {A B : CommRingObjCat (Type 0)} (m : A ⟶ B) (a : ℤ) :
    scalar A a ≫ m.hom = scalar B a :=
  map_intCast ((yonedaCommRing.map m).app (op T)).hom a

private abbrev leftLeg := targetMap W (scalar carrier) (scalar factor) p (scalarCondition p)
private abbrev rightLeg := targetMap W (scalar carrier) (scalar factor) q (scalarCondition q)
private abbrev firstLeg := targetMap W (scalar factor) (scalar base) f (scalarCondition f)
private abbrev secondLeg := targetMap W (scalar factor) (scalar base) g (scalarCondition g)

private theorem spectrumPullback : IsPullback leftLeg rightLeg firstLeg secondLeg :=
  targetIsPullback W (scalar carrier) (scalar factor) (scalar factor) (scalar base)
    (scalarCondition p) (scalarCondition q) (scalarCondition f) (scalarCondition g) carrierPullback

private def point (value : ℤ × ℤ) : PointHom (scalar factor) W T := by
  letI := PolynomialLocus.scalarAlgebra factor.X (scalar factor) T
  exact MvPolynomial.aeval (fun _ : Unit ↦ (↾fun _ ↦ value : T ⟶ factor.X))

private abbrev x : W := MvPolynomial.X ()
private abbrev leftPoint := point (2, 5)
private abbrev rightPoint := point (7, 2)
private abbrev badPoint := point (7, 3)

private theorem point_X (value : ℤ × ℤ) : point value x = (↾fun _ ↦ value) := by
  let := PolynomialLocus.scalarAlgebra factor.X (scalar factor) T
  exact MvPolynomial.aeval_X _ _

private theorem compatible : firstLeg.app (op T) leftPoint = secondLeg.app (op T) rightPoint := by
  let := PolynomialLocus.scalarAlgebra base.X (scalar base) T
  apply MvPolynomial.algHom_ext
  intro u
  cases u
  change leftPoint x ≫ f.hom = rightPoint x ≫ g.hom
  rw [point_X, point_X]
  rfl

/-- Evaluate the actual presheaf pullback, lift the pair, and read both original ring
projections on the polynomial generator. -/
example : ∃ z : PointHom (scalar carrier) W T,
    (p.hom (z x PUnit.unit) : ℤ × ℤ) = (2, 5) ∧
    (q.hom (z x PUnit.unit) : ℤ × ℤ) = (7, 2) := by
  let h := spectrumPullback.app (op T)
  let a : Unit ⟶ PointHom (scalar factor) W T := ↾fun _ ↦ leftPoint
  let b : Unit ⟶ PointHom (scalar factor) W T := ↾fun _ ↦ rightPoint
  have hab : a ≫ firstLeg.app (op T) = b ≫ secondLeg.app (op T) :=
    ConcreteCategory.hom_ext _ _ (fun _ ↦ compatible)
  let z := h.lift a b hab
  have hl := congrArg (fun m : Unit ⟶ PointHom (scalar factor) W T ↦ m () x PUnit.unit)
    (h.lift_fst a b hab)
  have hr := congrArg (fun m : Unit ⟶ PointHom (scalar factor) W T ↦ m () x PUnit.unit)
    (h.lift_snd a b hab)
  exact ⟨z (), hl.trans (congrArg (fun v : T ⟶ factor.X ↦ v PUnit.unit) (point_X (2, 5))),
    hr.trans (congrArg (fun v : T ⟶ factor.X ↦ v PUnit.unit) (point_X (7, 2)))⟩

/-- Agreement fails for the other right point: the common generator values are `2` and `3`. -/
example : firstLeg.app (op T) leftPoint ≠ secondLeg.app (op T) badPoint := by
  intro h
  have hv := congrArg (fun a : PointHom (scalar base) W T ↦ a x PUnit.unit) h
  change (leftPoint x ≫ f.hom) PUnit.unit = (badPoint x ≫ g.hom) PUnit.unit at hv
  rw [point_X, point_X] at hv
  exact (by decide : (2 : ℤ) ≠ 3) hv

private theorem carrierPointCondition (a : W) : leftPoint a ≫ f.hom = rightPoint a ≫ g.hom := by
  let := PolynomialLocus.scalarAlgebra factor.X (scalar factor) T
  let l : W →+* (T ⟶ base.X) := ((yonedaCommRing.map f).app (op T)).hom.comp
    leftPoint.toRingHom
  let r : W →+* (T ⟶ base.X) := ((yonedaCommRing.map g).app (op T)).hom.comp
    rightPoint.toRingHom
  have h : l = r := by
    apply MvPolynomial.ringHom_ext' (Subsingleton.elim _ _)
    intro i
    cases i
    change leftPoint x ≫ f.hom = rightPoint x ≫ g.hom
    rw [point_X, point_X]
    rfl
  exact DFunLike.congr_fun h a

private abbrev carrierPoint : PointHom (scalar carrier) W T :=
  pairedPoint W (scalar carrier) (scalar factor) (scalar factor) (scalarCondition p)
    (scalarCondition q) carrierPullback leftPoint rightPoint carrierPointCondition

/-- The constructed algebra point itself reads the specified pair through the carrier pullback.
Both computations occur on the original carrier projections of the polynomial generator. -/
example : (p.hom (carrierPoint x PUnit.unit) : ℤ × ℤ) = (2, 5) ∧
    (q.hom (carrierPoint x PUnit.unit) : ℤ × ℤ) = (7, 2) := by
  let := PolynomialLocus.scalarAlgebra factor.X (scalar factor) T
  have hl : carrierPoint x ≫ p.hom = leftPoint x := by
    change carrierPullback.lift (leftPoint x) (rightPoint x) (carrierPointCondition x) ≫
      p.hom = leftPoint x
    exact carrierPullback.lift_fst _ _ _
  have hr : carrierPoint x ≫ q.hom = rightPoint x := by
    change carrierPullback.lift (leftPoint x) (rightPoint x) (carrierPointCondition x) ≫
      q.hom = rightPoint x
    exact carrierPullback.lift_snd _ _ _
  have ha : leftPoint x = (↾fun _ ↦ ((2, 5) : ℤ × ℤ)) := MvPolynomial.aeval_X _ _
  have hb : rightPoint x = (↾fun _ ↦ ((7, 2) : ℤ × ℤ)) := MvPolynomial.aeval_X _ _
  exact ⟨congrArg (fun u : T ⟶ factor.X ↦ u PUnit.unit) (hl.trans ha),
    congrArg (fun u : T ⟶ factor.X ↦ u PUnit.unit) (hr.trans hb)⟩

end WeilSpectrumTargetPullbackTests
