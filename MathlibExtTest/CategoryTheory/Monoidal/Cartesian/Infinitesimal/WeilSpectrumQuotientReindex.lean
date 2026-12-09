/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrumQuotientKernel
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
meta import Mathlib.Tactic.FinCases

/-!
Pull a varying quotient point back along a stage map that repeats one Boolean label.
Both routes evaluate the killed generator and the surviving generator at every label.
-/

open CategoryTheory WeilSpectrum MonoidalCategory Opposite
open scoped RingObj CommRingObj

namespace MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrumQuotientReindex

noncomputable section

attribute [local instance] PointwiseRingTest.typeCommRingObj

private def scalars : ℚ →+* (𝟙_ (Type 0) ⟶ ℚ) where
  toFun a := ↾fun _ ↦ a
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private abbrev A := MvPolynomial Bool ℚ
private abbrev x : A := MvPolynomial.X false
private abbrev y : A := MvPolynomial.X true
private def I : Ideal A := Ideal.span {x}
private abbrev Q := A ⧸ I
private abbrev mk := Ideal.Quotient.mkₐ ℚ I

private def values (i : Bool) : Bool ⟶ ℚ :=
  ↾fun b ↦ if i then (if b then -5 else 2) else 0

private def polynomialPoint : PointHom scalars A Bool :=
  letI := PolynomialLocus.scalarAlgebra ℚ scalars Bool
  MvPolynomial.aeval values

private theorem generator (i : Bool) : polynomialPoint (MvPolynomial.X i) = values i := by
  let := PolynomialLocus.scalarAlgebra ℚ scalars Bool
  exact MvPolynomial.aeval_X values i

private theorem kills (a : A) (ha : a ∈ I) : polynomialPoint a = 0 := by
  let := PolynomialLocus.scalarAlgebra ℚ scalars Bool
  have h : I ≤ RingHom.ker polynomialPoint.toRingHom := by
    apply Ideal.span_le.2
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact generator false
  exact h ha

private def quotientPoint : PointHom scalars Q Bool :=
  letI := PolynomialLocus.scalarAlgebra ℚ scalars Bool
  Ideal.Quotient.liftₐ I polynomialPoint kills

private theorem lift_read (a : A) : quotientPoint (mk a) = polynomialPoint a := by
  let := PolynomialLocus.scalarAlgebra ℚ scalars Bool
  exact AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp I polynomialPoint kills) a

private def labels : Fin 3 ⟶ Bool := ↾fun i ↦ i ≠ 1
private def expected : Fin 3 → ℚ := ![-5, 2, -5]

/-- The actual stage map repeats the first label at the last input and also visits the other. -/
example : labels 0 = true ∧ labels 1 = false ∧ labels 2 = true ∧
    ¬ Function.Injective labels := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro h
  exact (by decide : (0 : Fin 3) ≠ 2) (h rfl)

private abbrev quotientThenRestrict : PointHom scalars A (Fin 3) :=
  (presheaf scalars A).map labels.op ((quotientPresheafMap scalars I).app (op Bool) quotientPoint)

private abbrev restrictedQuotient : PointHom scalars Q (Fin 3) :=
  (presheaf scalars Q).map labels.op quotientPoint

private abbrev restrictThenQuotient : PointHom scalars A (Fin 3) :=
  (quotientPresheafMap scalars I).app (op (Fin 3)) restrictedQuotient

private theorem quotientThenRestrict_at (a : A) (i : Fin 3) :
    quotientThenRestrict a i = polynomialPoint a (labels i) := by
  have h := ConcreteCategory.congr_hom
    (presheaf_map_apply scalars labels ((quotientPresheafMap scalars I).app (op Bool) quotientPoint)
      a) i
  change quotientThenRestrict a i = quotientPoint (mk a) (labels i) at h
  exact h.trans (ConcreteCategory.congr_hom (lift_read a) (labels i))

private theorem restrictThenQuotient_at (a : A) (i : Fin 3) :
    restrictThenQuotient a i = polynomialPoint a (labels i) := by
  change restrictedQuotient (mk a) i = _
  have h := ConcreteCategory.congr_hom (presheaf_map_apply scalars labels quotientPoint (mk a)) i
  exact h.trans (ConcreteCategory.congr_hom (lift_read a) (labels i))

/-- First forget the quotient presentation, then restrict the resulting point. -/
example (i : Fin 3) : quotientThenRestrict x i = 0 ∧ quotientThenRestrict y i = expected i := by
  constructor
  · rw [quotientThenRestrict_at, generator false]
    rfl
  · rw [quotientThenRestrict_at, generator true]
    fin_cases i <;> rfl

/-- First restrict the quotient point, then apply the original quotient transformation. -/
example (i : Fin 3) : restrictThenQuotient x i = 0 ∧ restrictThenQuotient y i = expected i := by
  constructor
  · rw [restrictThenQuotient_at, generator false]
    rfl
  · rw [restrictThenQuotient_at, generator true]
    fin_cases i <;> rfl

end

end MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrumQuotientReindex
