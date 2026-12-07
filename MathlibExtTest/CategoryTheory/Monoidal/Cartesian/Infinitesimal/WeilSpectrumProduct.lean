/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrumProduct
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Data.ZMod.Basic

/-! At a Boolean stage the two complementary factors select different coordinates. -/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Limits
open CategoryTheory.WeilSpectrum
open scoped AddMonObj MonObj RingObj CommRingObj

namespace WeilSpectrumProductTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev F := ZMod 2
private abbrev A := F × F
private abbrev Stage := Bool ⟶ F
private def scalars : ℤ →+* (𝟙_ (Type 0) ⟶ F) where
  toFun n := ↾fun _ ↦ (n : F)
  map_zero' := by apply ConcreteCategory.hom_ext; intro _; exact Int.cast_zero
  map_one' := by apply ConcreteCategory.hom_ext; intro _; exact Int.cast_one
  map_add' m n := by apply ConcreteCategory.hom_ext; intro _; exact Int.cast_add m n
  map_mul' m n := by apply ConcreteCategory.hom_ext; intro _; exact Int.cast_mul m n
private local instance (priority := high) : Algebra ℤ Stage :=
  PolynomialLocus.scalarAlgebra F scalars Bool

private def select : PointHom scalars (A × A) Bool where
  toFun x := ↾fun b ↦ if b then x.1.1 else x.2.2
  map_one' := by apply ConcreteCategory.hom_ext; intro b; cases b <;> rfl
  map_zero' := by apply ConcreteCategory.hom_ext; intro b; cases b <;> rfl
  map_add' _ _ := by apply ConcreteCategory.hom_ext; intro b; cases b <;> rfl
  map_mul' _ _ := by apply ConcreteCategory.hom_ext; intro b; cases b <;> rfl
  commutes' n := by
    rw [PolynomialLocus.scalarAlgebra_algebraMap]
    apply ConcreteCategory.hom_ext
    intro b
    cases b <;> rfl

private def evaluate (b : Bool) : Stage →ₐ[ℤ] F where
  toFun f := f b
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' n := by rw [PolynomialLocus.scalarAlgebra_algebraMap]; rfl

private def readFactor (b : Bool) (m : Stage) (h : evaluate b m = 0) :
    (Stage ⧸ Ideal.span ({m} : Set Stage)) →ₐ[ℤ] F :=
  Ideal.Quotient.liftₐ _ (evaluate b) (by
    have hm : Ideal.span ({m} : Set Stage) ≤ RingHom.ker (evaluate b).toRingHom := by
      rw [Ideal.span_le]
      intro x hx
      obtain rfl := Set.mem_singleton_iff.mp hx
      exact h
    exact fun x hx ↦ hm hx)

private def idempotent : {z : Stage // IsIdempotentElem z} := ⟨↾fun b ↦ if b then 1 else 0, by
  apply ConcreteCategory.hom_ext
  intro b
  cases b <;> rfl⟩

example : idempotent.val ≠ 0 ∧ (1 - idempotent.val : Stage) ≠ 0 := by
  constructor
  · intro h
    exact (by decide : (1 : F) ≠ 0) (congrArg (evaluate true) h)
  · intro h
    exact (by decide : (1 : F) ≠ 0) (congrArg (evaluate false) h)

private abbrev actual := productPointEquiv scalars A A Bool select
private abbrev coordinate : A := (1, 0)

-- Compute the idempotent and the two unequal factor evaluations from the native forward maps.
example : evaluate true actual.1.val = 1 ∧ evaluate false actual.1.val = 0 := by
  constructor <;> rfl

private theorem leftMarkerZero : evaluate true (1 - (marker select).val) = 0 := by rfl
private theorem rightMarkerZero : evaluate false (marker select).val = 0 := by rfl

example : readFactor true (1 - actual.1.val) leftMarkerZero (actual.2.1 coordinate) = 1 := by
  let q := Ideal.Quotient.mkₐ ℤ (Ideal.span ({1 - (marker select).val} : Set Stage))
  have h : leftFactor (marker select) ⟨select, rfl⟩ coordinate = q (select (coordinate, 0)) := by
    unfold leftFactor
    exact AlgHom.liftOfSurjective_apply (AlgHom.fst ℤ A A) _ _ _ (coordinate, 0)
  exact (congrArg (readFactor true (1 - (marker select).val) leftMarkerZero) h).trans (by rfl)

example : readFactor false actual.1.val rightMarkerZero (actual.2.2 coordinate) = 0 := by
  let q := Ideal.Quotient.mkₐ ℤ (Ideal.span ({(marker select).val} : Set Stage))
  have h : rightFactor (marker select) ⟨select, rfl⟩ coordinate = q (select (0, coordinate)) := by
    unfold rightFactor
    exact AlgHom.liftOfSurjective_apply (AlgHom.snd ℤ A A) _ _ _ (0, coordinate)
  exact (congrArg (readFactor false (marker select).val rightMarkerZero) h).trans (by rfl)

private def constant : F →ₐ[ℤ] Stage where
  toFun r := ↾fun _ ↦ r
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' n := by rw [PolynomialLocus.scalarAlgebra_algebraMap]; rfl

private def supplied : ProductPointData scalars A A Bool :=
  ⟨idempotent,
    ((Ideal.Quotient.mkₐ ℤ (Ideal.span ({1 - idempotent.val} : Set Stage))).comp constant).comp
      (AlgHom.fst ℤ F F),
    ((Ideal.Quotient.mkₐ ℤ (Ideal.span ({idempotent.val} : Set Stage))).comp constant).comp
      (AlgHom.snd ℤ F F)⟩

-- Evaluate reconstruction with independently supplied factor points by applying the native split.
example :
    let f := (productPointEquiv scalars A A Bool).symm supplied
    evaluate true (f (coordinate, coordinate)) = 1 ∧
      evaluate false (f (coordinate, coordinate)) = 0 := by
  let f := (productPointEquiv scalars A A Bool).symm supplied
  let x := (coordinate, coordinate)
  have he := (splitIdempotentFactors (k := ℤ) idempotent).apply_symm_apply
    (supplied.2.1 x.1, supplied.2.2 x.2)
  change splitIdempotentFactors (k := ℤ) idempotent (f x) = _ at he
  constructor
  · exact congrArg (fun p ↦ readFactor true (1 - idempotent.val) (by rfl) p.1) he
  · exact congrArg (fun p ↦ readFactor false idempotent.val (by rfl) p.2) he

private abbrev flip : Bool ⟶ Bool := ↾Bool.not
private abbrev restricted := (presheaf scalars (A × A)).map flip.op select

-- Restricting by the nonidentity stage map interchanges the idempotent's two values.
example : evaluate true ((productPointEquiv scalars A A Bool) restricted).1.val = 0 ∧
    evaluate false ((productPointEquiv scalars A A Bool) restricted).1.val = 1 := by
  constructor <;> rfl

example : evaluate true (restricted (coordinate, coordinate)) = 0 ∧
    evaluate false (restricted (coordinate, coordinate)) = 1 := by
  constructor <;> rfl

private abbrev restriction := PolynomialLocus.scalarRestriction F scalars flip
private abbrev transported := mapProductAlgPointData restriction actual
private theorem flippedLeftZero : evaluate false (1 - transported.1.val) = 0 := by rfl
private theorem flippedRightZero : evaluate true transported.1.val = 0 := by rfl

-- Read both induced factor maps in their new quotient rings after the flip.
example : readFactor false (1 - transported.1.val) flippedLeftZero
        (transported.2.1 coordinate) = 1 ∧
    readFactor true transported.1.val flippedRightZero (transported.2.2 coordinate) = 0 := by
  constructor
  · let q := Ideal.Quotient.mkₐ ℤ (Ideal.span ({1 - (marker select).val} : Set Stage))
    have h : leftFactor (marker select) ⟨select, rfl⟩ coordinate =
        q (select (coordinate, 0)) := by
      unfold leftFactor
      exact AlgHom.liftOfSurjective_apply (AlgHom.fst ℤ A A) _ _ _ (coordinate, 0)
    let induced := factorQuotientMap restriction (1 - (marker select).val)
      (1 - transported.1.val) (by
        change restriction (1 - (marker select).val) = 1 - restriction (marker select).val
        rw [map_sub, map_one])
    let read := readFactor false (1 - transported.1.val) flippedLeftZero
    change read (induced (leftFactor (marker select) ⟨select, rfl⟩ coordinate)) = 1
    exact (congrArg (fun x ↦ read (induced x)) h).trans (by rfl)
  · let q := Ideal.Quotient.mkₐ ℤ (Ideal.span ({(marker select).val} : Set Stage))
    have h : rightFactor (marker select) ⟨select, rfl⟩ coordinate =
        q (select (0, coordinate)) := by
      unfold rightFactor
      exact AlgHom.liftOfSurjective_apply (AlgHom.snd ℤ A A) _ _ _ (0, coordinate)
    let induced := factorQuotientMap restriction (marker select).val transported.1.val rfl
    let read := readFactor true transported.1.val flippedRightZero
    change read (induced (rightFactor (marker select) ⟨select, rfl⟩ coordinate)) = 0
    exact (congrArg (fun x ↦ read (induced x)) h).trans (by rfl)

example : productPointEquiv scalars A A Bool restricted =
    mapProductAlgPointData (PolynomialLocus.scalarRestriction F scalars flip) actual :=
  productPointEquiv_restrict scalars A A flip select

end WeilSpectrumProductTest
