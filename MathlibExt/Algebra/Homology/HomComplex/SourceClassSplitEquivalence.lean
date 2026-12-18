/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplex.SourceClassKernelComponents
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.LinearAlgebra.Prod

/-!
# Actual smaller-plus-kernel coordinates of original Hom-complex classes

For a supplied homotopy source retract, the original class group has coordinates
\(\xi\mapsto(R\xi,\xi-E(R\xi))\). The native inverse recombines a smaller class
and an actual restriction-kernel class by addition after original extension.

These original coordinates are natural in the supplied coefficient and source
comparison diagrams, in every integer degree. No class decomposition is supplied
as an input.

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

/-- **The original class group has an actual smaller-plus-kernel linear equivalence.**
The forward map is \(\xi\mapsto(R\xi,K\xi)\) and the inverse is
\((x,k)\mapsto E(x)+k\), with the original coefficient and class structures.

Source: derived here.
-/
def sourceClassSplitEquiv :
    letI := smallerClassCoefficients K P L n r ρ
    letI := largerClassCoefficients K P L n r ρ
    CohomologyClass P L n ≃ₗ[Aᵐᵒᵖ]
      (CohomologyClass K L n × (restrictClassCoefficients K P L n r ρ).ker) := by
  letI := smallerClassCoefficients K P L n r ρ
  letI := largerClassCoefficients K P L n r ρ
  let f := (restrictClassCoefficients K P L n r ρ).prod (classKernelPart K P L n r ρ)
  let g := (extendClassCoefficients K P L n r ρ).coprod
    (restrictClassCoefficients K P L n r ρ).ker.subtype
  exact LinearEquiv.ofLinearMap f g
    (by
      apply LinearMap.ext
      intro x
      apply Prod.ext
      · change restrictClassCoefficients K P L n r ρ
          (extendClassCoefficients K P L n r ρ x.1 + x.2.val) = x.1
        rw [map_add, restrictClassCoefficients_extend,
          LinearMap.mem_ker.mp x.2.property, add_zero]
      · apply Subtype.ext
        change (extendClassCoefficients K P L n r ρ x.1 + x.2.val) -
          extendClassCoefficients K P L n r ρ
            (restrictClassCoefficients K P L n r ρ
              (extendClassCoefficients K P L n r ρ x.1 + x.2.val)) = x.2.val
        rw [map_add, restrictClassCoefficients_extend,
          LinearMap.mem_ker.mp x.2.property, add_zero]
        exact add_sub_cancel_left _ _)
    (by
      apply LinearMap.ext
      intro x
      change extendClassCoefficients K P L n r ρ (restrictClassCoefficients K P L n r ρ x) +
        (classKernelPart K P L n r ρ x).val = x
      exact (classKernelPart_decomposition K P L n r ρ x).symm)

/-- **The original class split coordinates retain their exact class values.**
For \(\xi\), the coordinates are its original source restriction and actual kernel part.

Source: derived here.
-/
theorem sourceClassSplitEquiv_apply (x : CohomologyClass P L n) :
    letI := smallerClassCoefficients K P L n r ρ
    letI := largerClassCoefficients K P L n r ρ
    sourceClassSplitEquiv K P L n r ρ x =
      (restrictClassCoefficients K P L n r ρ x, classKernelPart K P L n r ρ x) := rfl

/-- **The actual inverse recombines original smaller and kernel classes.**
For \((x,k)\), its original larger class is \(E(x)+k\).

Source: derived here.
-/
theorem sourceClassSplitEquiv_symm_apply :
    letI := smallerClassCoefficients K P L n r ρ
    letI := largerClassCoefficients K P L n r ρ
    ∀ x : CohomologyClass K L n × (restrictClassCoefficients K P L n r ρ).ker,
      (sourceClassSplitEquiv K P L n r ρ).symm x =
        extendClassCoefficients K P L n r ρ x.1 + x.2.val := fun _ => rfl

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

/-- **The actual original class comparison is diagonal in the native split coordinates.**
The original larger class map sends \((R\xi,K\xi)\) to the smaller class
comparison and the actual kernel class comparison, respectively.

Source: derived here.
-/
theorem sourceClassSplitEquiv_comparison (x : CohomologyClass P' L n) :
    letI := smallerClassCoefficients K P L n h.left ρ'
    letI := largerClassCoefficients K P L n h.left ρ'
    letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
    letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
    sourceClassSplitEquiv K P L n h.left ρ'
        (largerClassComparison K P K' P' L n h ρ' σ χ hv x) =
      (smallerClassComparison K P K' P' L n h ρ' σ χ hv
          (sourceClassSplitEquiv K' P' L n h.right (σ.comp χ) x).1,
        classKernelComparison K P L n K' P' h ρ' σ χ hv
          (sourceClassSplitEquiv K' P' L n h.right (σ.comp χ) x).2) := by
  letI := smallerClassCoefficients K P L n h.left ρ'
  letI := largerClassCoefficients K P L n h.left ρ'
  letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
  letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
  rw [sourceClassSplitEquiv_apply, sourceClassSplitEquiv_apply]
  apply Prod.ext
  · exact congrArg (fun t => t x)
      (restrictClassCoefficients_comparison K P K' P' L n h ρ' σ χ hv)
  · exact classKernelComparison_part K P L n K' P' h ρ' σ χ hv x

end CochainComplex.HomComplex
