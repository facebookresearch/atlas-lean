/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Preadditive.SourceRetractKernelComponents
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.LinearAlgebra.Prod

/-!
# The actual source Hom group splits into smaller and kernel components

For an actual retract \(X\triangleleft Y\) and coefficient map \(\rho\),
the original hom group has the linear coordinates \(f\mapsto(Rf,f-E(Rf))\).
The native inverse sends \((x,k)\) to \(E(x)+k\).

These coordinates give an actual linear equivalence over the opposite
coefficient ring. For a supplied comparison of source retracts, its original
larger hom map has the smaller comparison and kernel comparison as its two blocks.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.WeightedKernel

universe uC vC uA uB

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {X Y : C} (r : Retract X Y) (Z : C) {A : Type uA} [Ring A]
  (ρ : A →+* Subring.centralizer ({retractEndProjector r} : Set (End Y)))

/-- **The original larger hom group has actual smaller-plus-kernel coordinates.**
The native linear equivalence is \(f\mapsto(Rf,Kf)\), with inverse
\((x,k)\mapsto E(x)+k\). Its inverse laws are earned from the original retract.

Source: derived here.
-/
def sourceHomSplitEquiv :
    letI := largerSourceCoefficients r Z ρ
    letI := smallerSourceCoefficients r Z ρ
    (Y ⟶ Z) ≃ₗ[Aᵐᵒᵖ] ((X ⟶ Z) × (restrictSourceCoefficients r Z ρ).ker) := by
  letI := largerSourceCoefficients r Z ρ
  letI := smallerSourceCoefficients r Z ρ
  let f := (restrictSourceCoefficients r Z ρ).prod (sourceKernelPart r Z ρ)
  let g := (extendSourceCoefficients r Z ρ).coprod
    (restrictSourceCoefficients r Z ρ).ker.subtype
  exact LinearEquiv.ofLinearMap f g
    (by
      apply LinearMap.ext
      intro x
      apply Prod.ext
      · change restrictSourceCoefficients r Z ρ
          (extendSourceCoefficients r Z ρ x.1 + x.2.val) = x.1
        rw [map_add, restrictSourceCoefficients_extend,
          LinearMap.mem_ker.mp x.2.property, add_zero]
      · apply Subtype.ext
        change (extendSourceCoefficients r Z ρ x.1 + x.2.val) -
          extendSourceCoefficients r Z ρ
            (restrictSourceCoefficients r Z ρ
              (extendSourceCoefficients r Z ρ x.1 + x.2.val)) = x.2.val
        rw [map_add, restrictSourceCoefficients_extend,
          LinearMap.mem_ker.mp x.2.property, add_zero]
        exact add_sub_cancel_left _ _)
    (by
      apply LinearMap.ext
      intro x
      change extendSourceCoefficients r Z ρ (restrictSourceCoefficients r Z ρ x) +
        (sourceKernelPart r Z ρ x).val = x
      exact (sourceKernelPart_decomposition r Z ρ x).symm)

/-- **The split hom coordinates retain the original restriction and kernel reader.**
For \(f:Y\to Z\), the two coordinates are exactly \(Rf\) and \(Kf\).

Source: derived here.
-/
theorem sourceHomSplitEquiv_apply (f : Y ⟶ Z) :
    letI := largerSourceCoefficients r Z ρ
    letI := smallerSourceCoefficients r Z ρ
    sourceHomSplitEquiv r Z ρ f =
      (restrictSourceCoefficients r Z ρ f, sourceKernelPart r Z ρ f) := rfl

/-- **The actual inverse recombines the original smaller and kernel arrows.**
For \(x:X\to Z\) and \(k\in\ker R\), the original hom arrow is \(E(x)+k\).

Source: derived here.
-/
theorem sourceHomSplitEquiv_symm_apply :
    letI := largerSourceCoefficients r Z ρ
    letI := smallerSourceCoefficients r Z ρ
    ∀ x : (X ⟶ Z) × (restrictSourceCoefficients r Z ρ).ker,
      (sourceHomSplitEquiv r Z ρ).symm x = extendSourceCoefficients r Z ρ x.1 + x.2.val :=
  fun _ => rfl

/-- **The original extension is the smaller coordinate inclusion.**
For \(f:X\to Z\), its actual extension has coordinates \((f,0)\).

Source: derived here.
-/
theorem sourceHomSplitEquiv_extend (f : X ⟶ Z) :
    letI := largerSourceCoefficients r Z ρ
    letI := smallerSourceCoefficients r Z ρ
    sourceHomSplitEquiv r Z ρ (extendSourceCoefficients r Z ρ f) = (f, 0) := by
  letI := largerSourceCoefficients r Z ρ
  letI := smallerSourceCoefficients r Z ρ
  rw [sourceHomSplitEquiv_apply, restrictSourceCoefficients_extend, sourceKernelPart_extend]

/-- **The native kernel inclusion is the kernel coordinate inclusion.**
For an original kernel arrow \(k\), the split coordinates of its inclusion are \((0,k)\).

Source: derived here.
-/
theorem sourceHomSplitEquiv_kernel :
    letI := largerSourceCoefficients r Z ρ
    letI := smallerSourceCoefficients r Z ρ
    ∀ k : (restrictSourceCoefficients r Z ρ).ker, sourceHomSplitEquiv r Z ρ k.val = (0, k) := by
  letI := largerSourceCoefficients r Z ρ
  letI := smallerSourceCoefficients r Z ρ
  intro k
  rw [sourceHomSplitEquiv_apply, LinearMap.mem_ker.mp k.property, sourceKernelPart_kernel]

variable {X' Y' : C} {u : X ⟶ X'} {v : Y ⟶ Y'} (h : RetractArrow u v)
  {B : Type uB} [Ring B]
  (ρ' : A →+* Subring.centralizer ({retractEndProjector h.left} : Set (End Y)))
  (σ : B →+* Subring.centralizer ({retractEndProjector h.right} : Set (End Y')))
  (χ : A →+* B)
  (hv : ∀ a : A, (ρ' a).val.asHom ≫ v = v ≫ (σ (χ a)).val.asHom)

/-- **The actual hom comparison is diagonal in the original split coordinates.**
For a supplied retract comparison, \(v^*\) sends \((Rf,Kf)\) to
\((u^*Rf,v^*_{\ker}Kf)\). Both component maps are the original earned comparisons.

Source: derived here.
-/
theorem sourceHomSplitEquiv_comparison (f : Y' ⟶ Z) :
    letI := largerSourceCoefficients h.left Z ρ'
    letI := smallerSourceCoefficients h.left Z ρ'
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    sourceHomSplitEquiv h.left Z ρ' (largerSourceComparison h ρ' σ χ hv Z f) =
      (smallerSourceComparison h ρ' σ χ hv Z
          (sourceHomSplitEquiv h.right Z (σ.comp χ) f).1,
        sourceKernelComparison Z h ρ' σ χ hv
          (sourceHomSplitEquiv h.right Z (σ.comp χ) f).2) := by
  letI := largerSourceCoefficients h.left Z ρ'
  letI := smallerSourceCoefficients h.left Z ρ'
  letI := largerSourceCoefficients h.right Z (σ.comp χ)
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  rw [sourceHomSplitEquiv_apply, sourceHomSplitEquiv_apply]
  apply Prod.ext
  · exact congrArg (fun t => t f) (restrictSourceCoefficients_comparison h ρ' σ χ hv Z)
  · exact sourceKernelComparison_part Z h ρ' σ χ hv f

end CategoryTheory.Limits.WeightedKernel
