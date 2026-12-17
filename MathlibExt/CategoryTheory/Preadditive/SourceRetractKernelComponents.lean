/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Preadditive.SourceRetractQuotientComparison
public import Mathlib.Algebra.Module.Submodule.LinearMap

/-!
# Actual kernel components of source-retract comparisons

For the supplied source retract \(X\triangleleft Y\) and coefficient map
\(\rho:A\to\operatorname{Cent}(i\circ r)\), the original restriction \(R\)
and extension \(E\) give a canonical kernel component \(x-E(Rx)\in\ker R\).
It is an actual coefficient-linear map into the native kernel.

A supplied retract of source arrows induces a map of these kernels. Its
inclusion and complementary-projection squares commute with the original
larger source comparison. No kernel map or decomposition is assumed.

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

/-- **The original complementary source component lands in the actual kernel.**
For the original coefficient-linear \(R,E\), use \(x\mapsto x-E(Rx)\).
The identity \(RE=1\) proves membership in the native restriction kernel.

Source: derived here.
-/
def sourceKernelPart :
    letI := largerSourceCoefficients r Z ρ
    letI := smallerSourceCoefficients r Z ρ
    (Y ⟶ Z) →ₗ[Aᵐᵒᵖ] (restrictSourceCoefficients r Z ρ).ker := by
  letI := largerSourceCoefficients r Z ρ
  letI := smallerSourceCoefficients r Z ρ
  exact (LinearMap.id - (extendSourceCoefficients r Z ρ).comp
    (restrictSourceCoefficients r Z ρ)).codRestrict
      (restrictSourceCoefficients r Z ρ).ker (fun f => by
        change restrictSourceCoefficients r Z ρ
          (f - extendSourceCoefficients r Z ρ (restrictSourceCoefficients r Z ρ f)) = 0
        rw [map_sub, restrictSourceCoefficients_extend, sub_self])

/-- **The native kernel component has its original complementary-arrow reader.**
For \(f:Y\to Z\), its underlying value is exactly \(f-E(Rf)\).

Source: derived here.
-/
theorem sourceKernelPart_val (f : Y ⟶ Z) :
    letI := largerSourceCoefficients r Z ρ
    letI := smallerSourceCoefficients r Z ρ
    (sourceKernelPart r Z ρ f).val =
      f - extendSourceCoefficients r Z ρ (restrictSourceCoefficients r Z ρ f) := rfl

/-- **The original complementary component is identity on the native kernel.**
For \(x\in\ker R\), the actual kernel projection of its inclusion is \(x\).

Source: derived here.
-/
theorem sourceKernelPart_kernel :
    letI := largerSourceCoefficients r Z ρ
    letI := smallerSourceCoefficients r Z ρ
    ∀ x : (restrictSourceCoefficients r Z ρ).ker, sourceKernelPart r Z ρ x.val = x := by
  letI := largerSourceCoefficients r Z ρ
  letI := smallerSourceCoefficients r Z ρ
  intro x
  apply Subtype.ext
  change x.val - extendSourceCoefficients r Z ρ (restrictSourceCoefficients r Z ρ x.val) =
    x.val
  rw [LinearMap.mem_ker.mp x.property, map_zero, sub_zero]

/-- **The kernel component vanishes on the original source extension.**
For \(f:X\to Z\), the identity \(RE=1\) gives \(K(Ef)=0\).

Source: derived here.
-/
theorem sourceKernelPart_extend (f : X ⟶ Z) :
    letI := largerSourceCoefficients r Z ρ
    letI := smallerSourceCoefficients r Z ρ
    sourceKernelPart r Z ρ (extendSourceCoefficients r Z ρ f) = 0 := by
  letI := largerSourceCoefficients r Z ρ
  letI := smallerSourceCoefficients r Z ρ
  apply Subtype.ext
  change extendSourceCoefficients r Z ρ f -
      extendSourceCoefficients r Z ρ
        (restrictSourceCoefficients r Z ρ (extendSourceCoefficients r Z ρ f)) = 0
  rw [restrictSourceCoefficients_extend, sub_self]

/-- **The original larger arrow splits into its extended restriction and kernel part.**
For \(f:Y\to Z\), \(f=E(Rf)+Kf\), with the actual native kernel element included.

Source: derived here.
-/
theorem sourceKernelPart_decomposition (f : Y ⟶ Z) :
    letI := largerSourceCoefficients r Z ρ
    letI := smallerSourceCoefficients r Z ρ
    f = extendSourceCoefficients r Z ρ (restrictSourceCoefficients r Z ρ f) +
      (sourceKernelPart r Z ρ f).val := by
  letI := largerSourceCoefficients r Z ρ
  letI := smallerSourceCoefficients r Z ρ
  change f = extendSourceCoefficients r Z ρ (restrictSourceCoefficients r Z ρ f) +
    (f - extendSourceCoefficients r Z ρ (restrictSourceCoefficients r Z ρ f))
  exact (sub_add_cancel _ _).symm.trans (add_comm _ _)

variable {X' Y' : C} {u : X ⟶ X'} {v : Y ⟶ Y'} (h : RetractArrow u v)
  {B : Type uB} [Ring B]
  (ρ' : A →+* Subring.centralizer ({retractEndProjector h.left} : Set (End Y)))
  (σ : B →+* Subring.centralizer ({retractEndProjector h.right} : Set (End Y')))
  (χ : A →+* B)
  (hv : ∀ a : A, (ρ' a).val.asHom ≫ v = v ≫ (σ (χ a)).val.asHom)

/-- **The actual larger source comparison restricts to a native kernel map.**
Use native linear-map restriction with the original restriction-kernel
compatibility already proved for the supplied source and coefficient diagrams.

Source: derived here.
-/
def sourceKernelComparison :
    letI := largerSourceCoefficients h.left Z ρ'
    letI := smallerSourceCoefficients h.left Z ρ'
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    (restrictSourceCoefficients h.right Z (σ.comp χ)).ker →ₗ[Aᵐᵒᵖ]
      (restrictSourceCoefficients h.left Z ρ').ker := by
  letI := largerSourceCoefficients h.left Z ρ'
  letI := smallerSourceCoefficients h.left Z ρ'
  letI := largerSourceCoefficients h.right Z (σ.comp χ)
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  exact (largerSourceComparison h ρ' σ χ hv Z).restrict
    (fun f hf => sourceComparison_preserves_restriction_kernel h ρ' σ χ hv Z hf)

/-- **The native kernel comparison retains the original larger source reader.**
For \(x\in\ker R'\), its underlying value is \(v^*x\).

Source: derived here.
-/
theorem sourceKernelComparison_val :
    letI := largerSourceCoefficients h.left Z ρ'
    letI := smallerSourceCoefficients h.left Z ρ'
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    ∀ x : (restrictSourceCoefficients h.right Z (σ.comp χ)).ker,
      (sourceKernelComparison Z h ρ' σ χ hv x).val = largerSourceComparison h ρ' σ χ hv Z x.val :=
  fun _ => rfl

/-- **The actual source comparison commutes with native complementary kernel projection.**
For the supplied source diagram, \(K(v^*f)=v^*_{\ker}(K'f)\), as actual
native kernel elements with their original coefficient structures.

Source: derived here.
-/
theorem sourceKernelComparison_part (f : Y' ⟶ Z) :
    letI := largerSourceCoefficients h.left Z ρ'
    letI := smallerSourceCoefficients h.left Z ρ'
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    sourceKernelPart h.left Z ρ' (largerSourceComparison h ρ' σ χ hv Z f) =
      sourceKernelComparison Z h ρ' σ χ hv
        (sourceKernelPart h.right Z (σ.comp χ) f) := by
  letI := largerSourceCoefficients h.left Z ρ'
  letI := smallerSourceCoefficients h.left Z ρ'
  letI := largerSourceCoefficients h.right Z (σ.comp χ)
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  apply Subtype.ext
  change largerSourceComparison h ρ' σ χ hv Z f -
      extendSourceCoefficients h.left Z ρ'
        (restrictSourceCoefficients h.left Z ρ' (largerSourceComparison h ρ' σ χ hv Z f)) =
    largerSourceComparison h ρ' σ χ hv Z
      (f - extendSourceCoefficients h.right Z (σ.comp χ)
        (restrictSourceCoefficients h.right Z (σ.comp χ) f))
  rw [map_sub, sourceComparison_projector]

end CategoryTheory.Limits.WeightedKernel
