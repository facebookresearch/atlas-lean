/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplex.SourceClassComparisonMaps

/-!
# Native quotient comparisons of original source coefficient classes

The supplied retract of homotopy source arrows and actual coefficient squares
preserve the kernels of original class restriction. Native mapQ therefore
induces an \(A^{\mathrm{op}}\)-linear comparison on their actual quotients.

The original class quotient charts identify it with the smaller class
comparison. Epimorphy of that actual smaller homotopy source arrow consequently
reflects equality of quotient classes in every integer degree.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Limits.WeightedKernel

namespace CochainComplex.HomComplex

universe uC vC uA uB

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  (K P L : CochainComplex C ℤ) (n : ℤ)
  (r : Retract ((HomotopyCategory.quotient C (.up ℤ)).obj K)
    ((HomotopyCategory.quotient C (.up ℤ)).obj P))
  {A : Type uA} [Ring A]
  (ρ : A →+* Subring.centralizer ({retractEndProjector r} :
    Set (End ((HomotopyCategory.quotient C (.up ℤ)).obj P))))

/-- **The native original class quotient retains arbitrary restricted coefficients.**
For actual \(\rho\), the quotient by the reindexed class restriction kernel
identifies with the original smaller class group over \(A^{\mathrm{op}}\).
The original extension supplies surjectivity.

Source: derived here.
-/
def classCoefficientsQuotientEquiv :
    letI := smallerClassCoefficients K P L n r ρ
    letI := largerClassCoefficients K P L n r ρ
    (CohomologyClass P L n ⧸ (restrictClassCoefficients K P L n r ρ).ker) ≃ₗ[Aᵐᵒᵖ]
      CohomologyClass K L n := by
  letI := smallerClassCoefficients K P L n r ρ
  letI := largerClassCoefficients K P L n r ρ
  apply (restrictClassCoefficients K P L n r ρ).quotKerEquivOfSurjective
  intro x
  exact ⟨extendClassCoefficients K P L n r ρ x,
    restrictClassCoefficients_extend K P L n r ρ x⟩

variable (K' P' : CochainComplex C ℤ)
  {u : (HomotopyCategory.quotient C (.up ℤ)).obj K ⟶
    (HomotopyCategory.quotient C (.up ℤ)).obj K'}
  {v : (HomotopyCategory.quotient C (.up ℤ)).obj P ⟶
    (HomotopyCategory.quotient C (.up ℤ)).obj P'}
  (h : RetractArrow u v)
  {B : Type uB} [Ring B]
  (ρ' : A →+* Subring.centralizer ({retractEndProjector h.left} :
    Set (End ((HomotopyCategory.quotient C (.up ℤ)).obj P))))
  (σ : B →+* Subring.centralizer ({retractEndProjector h.right} :
    Set (End ((HomotopyCategory.quotient C (.up ℤ)).obj P'))))
  (χ : A →+* B)
  (hv : ∀ a : A, (ρ' a).val.asHom ≫ v = v ≫ (σ (χ a)).val.asHom)

/-- **The actual larger source class comparison preserves original restriction kernels.**
For the supplied source-retract and coefficient diagrams, \(v^*\) sends
the original larger restriction kernel into the original smaller one.

Source: derived here.
-/
theorem classComparison_preserves_restriction_kernel :
    letI := smallerClassCoefficients K P L n h.left ρ'
    letI := largerClassCoefficients K P L n h.left ρ'
    letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
    letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
    (restrictClassCoefficients K' P' L n h.right (σ.comp χ)).ker ≤
      (restrictClassCoefficients K P L n h.left ρ').ker.comap
        (largerClassComparison K P K' P' L n h ρ' σ χ hv) := by
  letI := smallerClassCoefficients K P L n h.left ρ'
  letI := largerClassCoefficients K P L n h.left ρ'
  letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
  letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
  intro x hx
  change restrictClassCoefficients K P L n h.left ρ'
    (largerClassComparison K P K' P' L n h ρ' σ χ hv x) = 0
  have hn := congrArg (fun t => t x)
    (restrictClassCoefficients_comparison K P K' P' L n h ρ' σ χ hv)
  change restrictClassCoefficients K P L n h.left ρ'
      (largerClassComparison K P K' P' L n h ρ' σ χ hv x) =
    smallerClassComparison K P K' P' L n h ρ' σ χ hv
      (restrictClassCoefficients K' P' L n h.right (σ.comp χ) x) at hn
  rw [LinearMap.mem_ker.mp hx, map_zero] at hn
  exact hn

/-- **The actual original class comparison descends through native mapQ.**
The coefficient-linear map on the original class quotients uses the
proved kernel compatibility, with no supplied quotient comparison.

Source: derived here.
-/
def classQuotientComparison :
    letI := smallerClassCoefficients K P L n h.left ρ'
    letI := largerClassCoefficients K P L n h.left ρ'
    letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
    letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
    (CohomologyClass P' L n ⧸
        (restrictClassCoefficients K' P' L n h.right (σ.comp χ)).ker) →ₗ[Aᵐᵒᵖ]
      (CohomologyClass P L n ⧸ (restrictClassCoefficients K P L n h.left ρ').ker) := by
  letI := smallerClassCoefficients K P L n h.left ρ'
  letI := largerClassCoefficients K P L n h.left ρ'
  letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
  letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
  exact (restrictClassCoefficients K' P' L n h.right (σ.comp χ)).ker.mapQ
    (restrictClassCoefficients K P L n h.left ρ').ker
    (largerClassComparison K P K' P' L n h ρ' σ χ hv)
    (classComparison_preserves_restriction_kernel K P L n K' P' h ρ' σ χ hv)

/-- **The native class quotient charts identify the actual smaller comparison.**
For an original quotient class, chart after comparison is the original
smaller class comparison after chart.

Source: derived here.
-/
theorem classQuotientComparison_chart :
    letI := smallerClassCoefficients K P L n h.left ρ'
    letI := largerClassCoefficients K P L n h.left ρ'
    letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
    letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
    ∀ x : CohomologyClass P' L n ⧸
      (restrictClassCoefficients K' P' L n h.right (σ.comp χ)).ker,
      classCoefficientsQuotientEquiv K P L n h.left ρ'
          (classQuotientComparison K P L n K' P' h ρ' σ χ hv x) =
        smallerClassComparison K P K' P' L n h ρ' σ χ hv
          (classCoefficientsQuotientEquiv K' P' L n h.right (σ.comp χ) x) := by
  letI := smallerClassCoefficients K P L n h.left ρ'
  letI := largerClassCoefficients K P L n h.left ρ'
  letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
  letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
  rintro ⟨x⟩
  change restrictClassCoefficients K P L n h.left ρ'
      (largerClassComparison K P K' P' L n h ρ' σ χ hv x) =
    smallerClassComparison K P K' P' L n h ρ' σ χ hv
      (restrictClassCoefficients K' P' L n h.right (σ.comp χ) x)
  exact congrArg (fun t => t x)
    (restrictClassCoefficients_comparison K P K' P' L n h ρ' σ χ hv)

/-- **Epic smaller homotopy source arrows reflect original quotient class equality.**
If \(u\) is epic, the actual class quotient comparison is injective.
Its native quotient charts reduce the assertion to original source cancellation.

Source: derived here.
-/
theorem classQuotientComparison_injective [Epi u] :
    letI := smallerClassCoefficients K P L n h.left ρ'
    letI := largerClassCoefficients K P L n h.left ρ'
    letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
    letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
    Function.Injective (classQuotientComparison K P L n K' P' h ρ' σ χ hv) := by
  letI := smallerClassCoefficients K P L n h.left ρ'
  letI := largerClassCoefficients K P L n h.left ρ'
  letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
  letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
  intro x y he
  apply (classCoefficientsQuotientEquiv K' P' L n h.right (σ.comp χ)).injective
  apply smallerClassComparison_injective K P K' P' L n h ρ' σ χ hv
  have hc := congrArg (classCoefficientsQuotientEquiv K P L n h.left ρ') he
  rw [classQuotientComparison_chart, classQuotientComparison_chart] at hc
  exact hc

/-- **The actual larger class comparison intertwines the original source projectors.**
For the supplied homotopy source-retract and coefficient diagrams,
\(ER(v^*\xi)=v^*(E'R'\xi)\) holds on the original integer-degree classes.

Source: derived here.
-/
theorem classComparison_projector (x : CohomologyClass P' L n) :
    letI := smallerClassCoefficients K P L n h.left ρ'
    letI := largerClassCoefficients K P L n h.left ρ'
    letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
    letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
    extendClassCoefficients K P L n h.left ρ'
        (restrictClassCoefficients K P L n h.left ρ'
          (largerClassComparison K P K' P' L n h ρ' σ χ hv x)) =
      largerClassComparison K P K' P' L n h ρ' σ χ hv
        (extendClassCoefficients K' P' L n h.right (σ.comp χ)
          (restrictClassCoefficients K' P' L n h.right (σ.comp χ) x)) := by
  letI := smallerClassCoefficients K P L n h.left ρ'
  letI := largerClassCoefficients K P L n h.left ρ'
  letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
  letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
  have hr := congrArg (fun t => t x)
    (restrictClassCoefficients_comparison K P K' P' L n h ρ' σ χ hv)
  have he := congrArg
    (fun t => t (restrictClassCoefficients K' P' L n h.right (σ.comp χ) x))
    (extendClassCoefficients_comparison K P K' P' L n h ρ' σ χ hv)
  exact (congrArg (extendClassCoefficients K P L n h.left ρ') hr).trans he

/-- **Epic smaller homotopy source maps cancel larger projector-fixed original classes.**
For actual \(u\) epic, larger original classes fixed by \(E'R'\) are equal
when their source comparisons agree. The scalar restriction need not be faithful.

Source: derived here.
-/
theorem largerClassComparison_cancel_fixed [Epi u] (x y : CohomologyClass P' L n) :
    letI := smallerClassCoefficients K P L n h.left ρ'
    letI := largerClassCoefficients K P L n h.left ρ'
    letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
    letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
    extendClassCoefficients K' P' L n h.right (σ.comp χ)
        (restrictClassCoefficients K' P' L n h.right (σ.comp χ) x) = x →
      extendClassCoefficients K' P' L n h.right (σ.comp χ)
        (restrictClassCoefficients K' P' L n h.right (σ.comp χ) y) = y →
      largerClassComparison K P K' P' L n h ρ' σ χ hv x =
        largerClassComparison K P K' P' L n h ρ' σ χ hv y → x = y := by
  letI := smallerClassCoefficients K P L n h.left ρ'
  letI := largerClassCoefficients K P L n h.left ρ'
  letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
  letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
  intro hx hy heq
  have hn := congrArg (restrictClassCoefficients K P L n h.left ρ') heq
  have hnx := congrArg (fun t => t x)
    (restrictClassCoefficients_comparison K P K' P' L n h ρ' σ χ hv)
  have hny := congrArg (fun t => t y)
    (restrictClassCoefficients_comparison K P K' P' L n h ρ' σ χ hv)
  have hs := smallerClassComparison_injective K P K' P' L n h ρ' σ χ hv
    (hnx.symm.trans (hn.trans hny))
  exact hx.symm.trans
    ((congrArg (extendClassCoefficients K' P' L n h.right (σ.comp χ)) hs).trans hy)

end CochainComplex.HomComplex
