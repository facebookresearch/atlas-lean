/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrumQuotientKernel
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing

/-! # Two-stage tests of a relative spectrum quotient locus -/

namespace WeilSpectrumQuotientKernelTests

open CategoryTheory WeilSpectrum MonoidalCategory Opposite
open scoped RingObj CommRingObj

noncomputable section

attribute [local instance] PointwiseRingTest.typeCommRingObj

private def scalars : ℚ →+* (𝟙_ (Type 0) ⟶ ℚ) where
  toFun a := ↾fun _ ↦ a
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private abbrev A := MvPolynomial Bool ℚ
private def x : A := MvPolynomial.X false
private def y : A := MvPolynomial.X true
private def I : Ideal A := Ideal.span {x}

private theorem x_mem : x ∈ I := Ideal.subset_span (Set.mem_singleton x)

private def goodValues (i : Bool) : Bool ⟶ ℚ :=
  ↾fun b ↦ if i then (if b then 3 else 2) else 0

private def good : PointHom scalars A Bool :=
  letI := PolynomialLocus.scalarAlgebra ℚ scalars Bool
  MvPolynomial.aeval goodValues

private theorem good_kills (a : A) (ha : a ∈ I) : good a = 0 := by
  let := PolynomialLocus.scalarAlgebra ℚ scalars Bool
  have h : I ≤ RingHom.ker good.toRingHom := by
    apply Ideal.span_le.2
    intro p hp
    have he : p = x := hp
    subst p
    change good x = 0
    exact MvPolynomial.aeval_X goodValues false
  exact h ha

private def quotientPoint : PointHom scalars (A ⧸ I) Bool :=
  letI := PolynomialLocus.scalarAlgebra ℚ scalars Bool
  Ideal.Quotient.liftₐ I good good_kills

private theorem good_y : good y = goodValues true := by
  let := PolynomialLocus.scalarAlgebra ℚ scalars Bool
  exact MvPolynomial.aeval_X goodValues true

-- Compute the quotient map at the two points using the original polynomial evaluation.
example :
    let p := (quotientPresheafMap scalars I).app (op Bool) quotientPoint
    p y false = 2 ∧ p y true = 3 := by
  dsimp only
  let := PolynomialLocus.scalarAlgebra ℚ scalars Bool
  have h := AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp I good good_kills) y
  change ((quotientPresheafMap scalars I).app (op Bool) quotientPoint) y = good y at h
  rw [h, good_y]
  exact ⟨rfl, rfl⟩

-- The inverse, fed the independently constructed kernel point, reads both quotient coordinates.
example :
    let q := (quotientKernelIso scalars I).inv.app (op Bool) ⟨good, good_kills⟩
    q (Ideal.Quotient.mkₐ ℚ I y) false = 2 ∧ q (Ideal.Quotient.mkₐ ℚ I y) true = 3 := by
  dsimp only
  let := PolynomialLocus.scalarAlgebra ℚ scalars Bool
  rw [quotientKernelIso_inv_app]
  have h := AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp I good good_kills) y
  change Ideal.Quotient.liftₐ I good good_kills (Ideal.Quotient.mkₐ ℚ I y) = good y at h
  rw [h, good_y]
  exact ⟨rfl, rfl⟩

-- The forward comparison followed by the literal inclusion has the same two readbacks.
example :
    let p := (quotientKernel scalars I).ι.app (op Bool)
      ((quotientKernelIso scalars I).hom.app (op Bool) quotientPoint)
    p y false = 2 ∧ p y true = 3 := by
  dsimp only
  let := PolynomialLocus.scalarAlgebra ℚ scalars Bool
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (quotientKernelIso_hom_ι scalars I) (op Bool)) quotientPoint
  have hq := AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp I good good_kills) y
  have hy := (congrArg (fun p : PointHom scalars A Bool ↦ p y) h).trans (hq.trans good_y)
  exact ⟨ConcreteCategory.congr_hom hy false, ConcreteCategory.congr_hom hy true⟩

private def badValues (i : Bool) : Bool ⟶ ℚ :=
  ↾fun b ↦ if i then (if b then 3 else 2) else (if b then 1 else 0)

private def bad : PointHom scalars A Bool :=
  letI := PolynomialLocus.scalarAlgebra ℚ scalars Bool
  MvPolynomial.aeval badValues

private theorem bad_x : bad x = badValues false := by
  let := PolynomialLocus.scalarAlgebra ℚ scalars Bool
  exact MvPolynomial.aeval_X badValues false

-- The point fails to factor at the full stage: the second coordinate of X is one.
example : bad ∉ (Subfunctor.range (quotientPresheafMap scalars I)).obj (op Bool) := by
  rw [range_quotientPresheafMap]
  intro h
  have hz : bad x = 0 := h x x_mem
  have he := ConcreteCategory.congr_hom (bad_x.symm.trans hz) true
  exact (one_ne_zero : (1 : ℚ) ≠ 0) he

private def first : PUnit ⟶ Bool := ↾fun _ ↦ false

-- Restrict first, then factor: the first coordinate of X is zero even for the bad point.
example : (presheaf scalars A).map first.op bad ∈
    (Subfunctor.range (quotientPresheafMap scalars I)).obj (op PUnit) := by
  rw [range_quotientPresheafMap]
  let := PolynomialLocus.scalarAlgebra ℚ scalars PUnit
  let restricted : PointHom scalars A PUnit := (presheaf scalars A).map first.op bad
  change ∀ a ∈ I, restricted a = 0
  have h : I ≤ RingHom.ker restricted.toRingHom := by
    apply Ideal.span_le.2
    intro p hp
    have he : p = x := hp
    subst p
    change restricted x = 0
    rw [presheaf_map_apply, bad_x]
    rfl
  exact fun a ha ↦ h ha

-- The inverse comparison commutes with restriction to the selected first point.
example :
    let s := (quotientKernel scalars I).toFunctor.map first.op
      (⟨good, good_kills⟩ : (quotientKernel scalars I).toFunctor.obj (op Bool))
    let q := (quotientKernelIso scalars I).inv.app (op PUnit) s
    q (Ideal.Quotient.mkₐ ℚ I y) PUnit.unit = 2 := by
  dsimp only
  let := PolynomialLocus.scalarAlgebra ℚ scalars Bool
  let p : (quotientKernel scalars I).toFunctor.obj (op Bool) := ⟨good, good_kills⟩
  have h := NatTrans.naturality_apply (quotientKernelIso scalars I).inv first.op p
  have hq : (quotientKernelIso scalars I).inv.app (op Bool) p = quotientPoint :=
    quotientKernelIso_inv_app scalars I p
  rw [h, hq, presheaf_map_apply]
  have hy := AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp I good good_kills) y
  change quotientPoint (Ideal.Quotient.mkₐ ℚ I y) = good y at hy
  rw [hy, good_y]
  rfl

end

end WeilSpectrumQuotientKernelTests
