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

-- Transport between equal subfunctors does not change the section in the ambient presheaf.
private theorem transport_inclusion {P : (Type 0)ᵒᵖ ⥤ Type}
    {G H : Subfunctor P} (e : G = H) :
    (eqToIso (congrArg Subfunctor.toFunctor e)).hom ≫ H.ι = G.ι := by
  subst H
  exact Category.id_comp _

private theorem nativeRange_eq :
    Subfunctor.range (quotientPresheafMap scalars I) = quotientKernel scalars I := by
  ext T p
  let := PolynomialLocus.scalarAlgebra ℚ scalars T.unop
  change (∃ q : PointHom scalars (A ⧸ I) T.unop,
    q.comp (Ideal.Quotient.mkₐ ℚ I) = p) ↔ ∀ a ∈ I, p a = 0
  constructor
  · rintro ⟨q, rfl⟩ a ha
    have hz : Ideal.Quotient.mkₐ ℚ I a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
    rw [AlgHom.comp_apply, hz, map_zero]
  · intro hp
    exact ⟨Ideal.Quotient.liftₐ I p hp, Ideal.Quotient.liftₐ_comp I p hp⟩

-- Unfold the actual comparison: transport preserves the section, and the native range
-- isomorphism reads back the supplied quotient point by precomposition.
private theorem forward_value {T : Type} (q : PointHom scalars (A ⧸ I) T) :
    ((quotientKernelIso scalars I).hom.app (op T) q).val =
      (quotientPresheafMap scalars I).app (op T) q := by
  have h : (quotientKernelIso scalars I).hom ≫ (quotientKernel scalars I).ι =
      quotientPresheafMap scalars I := by
    unfold quotientKernelIso
    simp only [Iso.trans_hom, Category.assoc, asIso_hom,
      transport_inclusion nativeRange_eq, Subfunctor.toRange_ι]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op T)) q

private theorem inverse_of_supplied_lift {T : Type}
    (p : (quotientKernel scalars I).toFunctor.obj (op T))
    (q : PointHom scalars (A ⧸ I) T)
    (hq : (quotientPresheafMap scalars I).app (op T) q = p.val) :
    (quotientKernelIso scalars I).inv.app (op T) p = q := by
  let e := quotientKernelIso scalars I
  have h : e.hom.app (op T) q = p := Subtype.ext ((forward_value q).trans hq)
  have hcancel := ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op T)) q
  change e.inv.app (op T) (e.hom.app (op T) q) = q at hcancel
  exact (congrArg (e.inv.app (op T)) h.symm).trans hcancel

private theorem quotientPoint_comp :
    (quotientPresheafMap scalars I).app (op Bool) quotientPoint = good := by
  let := PolynomialLocus.scalarAlgebra ℚ scalars Bool
  exact Ideal.Quotient.liftₐ_comp I good good_kills

private theorem quotientPoint_y : quotientPoint (Ideal.Quotient.mkₐ ℚ I y) = goodValues true :=
  (congrArg (fun p : PointHom scalars A Bool ↦ p y) quotientPoint_comp).trans good_y

example :
    let p := (quotientKernelIso scalars I).hom.app (op Bool) quotientPoint
    p.val y false = 2 ∧ p.val y true = 3 := by
  dsimp only
  have hp := (forward_value quotientPoint).trans quotientPoint_comp
  have hy := (congrArg (fun p : PointHom scalars A Bool ↦ p y) hp).trans good_y
  exact ⟨ConcreteCategory.congr_hom hy false, ConcreteCategory.congr_hom hy true⟩

example :
    let q := (quotientKernelIso scalars I).inv.app (op Bool) ⟨good, good_kills⟩
    q (Ideal.Quotient.mkₐ ℚ I y) false = 2 ∧ q (Ideal.Quotient.mkₐ ℚ I y) true = 3 := by
  dsimp only
  rw [inverse_of_supplied_lift _ _ quotientPoint_comp, quotientPoint_y]
  exact ⟨rfl, rfl⟩

-- Compare with a native quotient lift supplied directly at the restricted stage.
example :
    let p := (quotientKernel scalars I).toFunctor.map first.op
      (⟨good, good_kills⟩ : (quotientKernel scalars I).toFunctor.obj (op Bool))
    ((quotientKernelIso scalars I).inv.app (op PUnit) p)
      (Ideal.Quotient.mkₐ ℚ I y) PUnit.unit = 2 := by
  dsimp only
  let := PolynomialLocus.scalarAlgebra ℚ scalars PUnit
  let p := (quotientKernel scalars I).toFunctor.map first.op
    (⟨good, good_kills⟩ : (quotientKernel scalars I).toFunctor.obj (op Bool))
  let q : PointHom scalars (A ⧸ I) PUnit := Ideal.Quotient.liftₐ I p.val p.property
  have hq := Ideal.Quotient.liftₐ_comp I p.val p.property
  have hi := inverse_of_supplied_lift p q hq
  have hy := AlgHom.congr_fun hq y
  change q (Ideal.Quotient.mkₐ ℚ I y) = (presheaf scalars A).map first.op good y at hy
  change ((quotientKernelIso scalars I).inv.app (op PUnit) p)
    (Ideal.Quotient.mkₐ ℚ I y) PUnit.unit = 2
  rw [hi, hy, presheaf_map_apply, good_y]
  rfl

-- A range witness would vanish on the generator at both points, which this point does not.
example : bad ∉ (Subfunctor.range (quotientPresheafMap scalars I)).obj (op Bool) := by
  rintro ⟨q, hq⟩
  let := PolynomialLocus.scalarAlgebra ℚ scalars Bool
  have killed : Ideal.Quotient.mkₐ ℚ I x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr x_mem
  have hx := congrArg (fun p : PointHom scalars A Bool ↦ p x) hq
  change q (Ideal.Quotient.mkₐ ℚ I x) = bad x at hx
  rw [killed, map_zero, bad_x] at hx
  exact (one_ne_zero : (1 : ℚ) ≠ 0) (ConcreteCategory.congr_hom hx true).symm

private def restrictedBad : PointHom scalars A PUnit := (presheaf scalars A).map first.op bad

private theorem restrictedBad_kills (a : A) (ha : a ∈ I) : restrictedBad a = 0 := by
  let := PolynomialLocus.scalarAlgebra ℚ scalars PUnit
  have h : I ≤ RingHom.ker restrictedBad.toRingHom := by
    apply Ideal.span_le.2
    intro p hp
    have he : p = x := hp
    subst p
    change ((presheaf scalars A).map first.op bad : PointHom scalars A PUnit) x = 0
    rw [presheaf_map_apply, bad_x]
    rfl
  exact h ha

-- Supply an actual restricted quotient lift and consume it by evaluating its quotient coordinate.
example : ∃ q : PointHom scalars (A ⧸ I) PUnit,
    (quotientPresheafMap scalars I).app (op PUnit) q =
      (presheaf scalars A).map first.op bad ∧ q (Ideal.Quotient.mkₐ ℚ I y) PUnit.unit = 2 := by
  let := PolynomialLocus.scalarAlgebra ℚ scalars PUnit
  let q := Ideal.Quotient.liftₐ I restrictedBad restrictedBad_kills
  have hq := Ideal.Quotient.liftₐ_comp I restrictedBad restrictedBad_kills
  refine ⟨q, hq, ?_⟩
  have h := AlgHom.congr_fun hq y
  change q (Ideal.Quotient.mkₐ ℚ I y) = (presheaf scalars A).map first.op bad y at h
  have hy : bad y = badValues true := by
    let := PolynomialLocus.scalarAlgebra ℚ scalars Bool
    exact MvPolynomial.aeval_X badValues true
  rw [h, presheaf_map_apply, hy]
  rfl

example : (presheaf scalars A).map first.op bad ∈
    (Subfunctor.range (quotientPresheafMap scalars I)).obj (op PUnit) := by
  let := PolynomialLocus.scalarAlgebra ℚ scalars PUnit
  exact ⟨Ideal.Quotient.liftₐ I restrictedBad restrictedBad_kills,
    Ideal.Quotient.liftₐ_comp I restrictedBad restrictedBad_kills⟩

end

end WeilSpectrumQuotientKernelTests
