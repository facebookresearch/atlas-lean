/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Preadditive.SourceRetractComparisonMaps
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Quotient-Hom comparisons for supplied source retracts

For an actual retract of arrows \(u:X\to X'\), \(v:Y\to Y'\), and compatible
coefficient-ring maps, source precomposition carries the original restriction
kernel into the original restriction kernel. Native quotient maps therefore
give a comparison of the two actual quotient-Hom modules.

The quotient charts identify this map with precomposition by \(u\). If \(u\)
is epic, the quotient comparison is injective. If \(u\) is an actual isomorphism,
its original inverse earns a bijective quotient comparison and a native linear
equivalence. The larger comparison and the scalar map need not be invertible.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.WeightedKernel

universe uC vC uA uB

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {X Y X' Y' : C} {u : X ⟶ X'} {v : Y ⟶ Y'} (h : RetractArrow u v)
  {A : Type uA} [Ring A] {B : Type uB} [Ring B]
  (ρ : A →+* Subring.centralizer ({retractEndProjector h.left} : Set (End Y)))
  (σ : B →+* Subring.centralizer ({retractEndProjector h.right} : Set (End Y')))
  (χ : A →+* B)
  (hv : ∀ a : A, (ρ a).val.asHom ≫ v = v ≫ (σ (χ a)).val.asHom)
  (Z : C)

/-- **The original larger comparison preserves the actual restriction kernels.**
For the supplied source retracts and coefficient squares, \(v^*\) carries
\(\ker R'\) into \(\ker R\), by the earned naturality of original restriction.

Source: derived here.
-/
theorem sourceComparison_preserves_restriction_kernel :
    letI := largerSourceCoefficients h.left Z ρ
    letI := smallerSourceCoefficients h.left Z ρ
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    (restrictSourceCoefficients h.right Z (σ.comp χ)).ker ≤
      (restrictSourceCoefficients h.left Z ρ).ker.comap
        (largerSourceComparison h ρ σ χ hv Z) := by
  letI := largerSourceCoefficients h.left Z ρ
  letI := smallerSourceCoefficients h.left Z ρ
  letI := largerSourceCoefficients h.right Z (σ.comp χ)
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  intro f hf
  change restrictSourceCoefficients h.left Z ρ
    (largerSourceComparison h ρ σ χ hv Z f) = 0
  have hn := congrArg (fun t => t f)
    (restrictSourceCoefficients_comparison h ρ σ χ hv Z)
  change restrictSourceCoefficients h.left Z ρ
      (largerSourceComparison h ρ σ χ hv Z f) =
    smallerSourceComparison h ρ σ χ hv Z
      (restrictSourceCoefficients h.right Z (σ.comp χ) f) at hn
  rw [LinearMap.mem_ker.mp hf, map_zero] at hn
  exact hn

/-- **The actual larger source comparison induces the native quotient map.**
Use native mapQ on the original restriction kernels, with its compatibility
proved from the actual source-retraction square.

Source: derived here.
-/
def sourceQuotientComparison :
    letI := largerSourceCoefficients h.left Z ρ
    letI := smallerSourceCoefficients h.left Z ρ
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    ((Y' ⟶ Z) ⧸ (restrictSourceCoefficients h.right Z (σ.comp χ)).ker) →ₗ[Aᵐᵒᵖ]
      ((Y ⟶ Z) ⧸ (restrictSourceCoefficients h.left Z ρ).ker) := by
  letI := largerSourceCoefficients h.left Z ρ
  letI := smallerSourceCoefficients h.left Z ρ
  letI := largerSourceCoefficients h.right Z (σ.comp χ)
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  exact (restrictSourceCoefficients h.right Z (σ.comp χ)).ker.mapQ
    (restrictSourceCoefficients h.left Z ρ).ker (largerSourceComparison h ρ σ χ hv Z)
    (sourceComparison_preserves_restriction_kernel h ρ σ χ hv Z)

/-- **The quotient comparison retains the actual larger source reader.**
The original quotient class of \(f:Y'\to Z\) maps to the original quotient
class of \(f\circ v:Y\to Z\).

Source: derived here.
-/
theorem sourceQuotientComparison_mk (f : Y' ⟶ Z) :
    letI := largerSourceCoefficients h.left Z ρ
    letI := smallerSourceCoefficients h.left Z ρ
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    sourceQuotientComparison h ρ σ χ hv Z (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (v ≫ f) := rfl

/-- **The original quotient charts are natural in the smaller source map.**
For a quotient class \(\xi\), its smaller chart after comparison equals
precomposition by \(u\) of its original smaller chart.

Source: derived here.
-/
theorem sourceQuotientComparison_chart :
    letI := largerSourceCoefficients h.left Z ρ
    letI := smallerSourceCoefficients h.left Z ρ
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    ∀ x : (Y' ⟶ Z) ⧸ (restrictSourceCoefficients h.right Z (σ.comp χ)).ker,
      sourceCoefficientsQuotientEquiv h.left Z ρ (sourceQuotientComparison h ρ σ χ hv Z x) =
        smallerSourceComparison h ρ σ χ hv Z
          (sourceCoefficientsQuotientEquiv h.right Z (σ.comp χ) x) := by
  letI := largerSourceCoefficients h.left Z ρ
  letI := smallerSourceCoefficients h.left Z ρ
  letI := largerSourceCoefficients h.right Z (σ.comp χ)
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  rintro ⟨f⟩
  change h.i.left ≫ (v ≫ f) = u ≫ (h.i.right ≫ f)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun g => g ≫ f) h.i_w).trans (Category.assoc _ _ _))

/-- **An actual epic smaller source map gives injective precomposition.**
For \(u\) epic, the original smaller coefficient-linear comparison is injective.
This uses categorical cancellation of the actual source arrow.

Source: derived here.
-/
theorem smallerSourceComparison_injective [Epi u] :
    letI := smallerSourceCoefficients h.left Z ρ
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    Function.Injective (smallerSourceComparison h ρ σ χ hv Z) := by
  letI := smallerSourceCoefficients h.left Z ρ
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  intro f g he
  change u ≫ f = u ≫ g at he
  exact (cancel_epi u).1 he

/-- **Epic smaller source maps reflect equality of the original quotient classes.**
If \(u\) is epic, the actual quotient-Hom comparison is injective.
The proof uses its native quotient charts and original source cancellation.

Source: derived here.
-/
theorem sourceQuotientComparison_injective [Epi u] :
    letI := largerSourceCoefficients h.left Z ρ
    letI := smallerSourceCoefficients h.left Z ρ
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    Function.Injective (sourceQuotientComparison h ρ σ χ hv Z) := by
  letI := largerSourceCoefficients h.left Z ρ
  letI := smallerSourceCoefficients h.left Z ρ
  letI := largerSourceCoefficients h.right Z (σ.comp χ)
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  intro x y he
  apply (sourceCoefficientsQuotientEquiv h.right Z (σ.comp χ)).injective
  apply smallerSourceComparison_injective h ρ σ χ hv Z
  have hc := congrArg (sourceCoefficientsQuotientEquiv h.left Z ρ) he
  rw [sourceQuotientComparison_chart, sourceQuotientComparison_chart] at hc
  exact hc

/-- **An actual isomorphic smaller source map gives surjective precomposition.**
For \(u\) invertible, its native inverse provides every smaller hom-group
preimage, with the existing coefficient structures retained.

Source: derived here.
-/
theorem smallerSourceComparison_surjective [IsIso u] :
    letI := smallerSourceCoefficients h.left Z ρ
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    Function.Surjective (smallerSourceComparison h ρ σ χ hv Z) := by
  letI := smallerSourceCoefficients h.left Z ρ
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  intro f
  refine ⟨(asIso u).inv ≫ f, ?_⟩
  change u ≫ ((asIso u).inv ≫ f) = f
  rw [← Category.assoc, (asIso u).hom_inv_id, Category.id_comp]

/-- **An actual smaller source isomorphism gives a surjective quotient comparison.**
Transport the preimage from the actual inverse of \(u\) through the native
original quotient-Hom charts.

Source: derived here.
-/
theorem sourceQuotientComparison_surjective [IsIso u] :
    letI := largerSourceCoefficients h.left Z ρ
    letI := smallerSourceCoefficients h.left Z ρ
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    Function.Surjective (sourceQuotientComparison h ρ σ χ hv Z) := by
  letI := largerSourceCoefficients h.left Z ρ
  letI := smallerSourceCoefficients h.left Z ρ
  letI := largerSourceCoefficients h.right Z (σ.comp χ)
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  intro y
  obtain ⟨f, hf⟩ := smallerSourceComparison_surjective h ρ σ χ hv Z
    (sourceCoefficientsQuotientEquiv h.left Z ρ y)
  refine ⟨(sourceCoefficientsQuotientEquiv h.right Z (σ.comp χ)).symm f, ?_⟩
  apply (sourceCoefficientsQuotientEquiv h.left Z ρ).injective
  rw [sourceQuotientComparison_chart, LinearEquiv.apply_symm_apply, hf]

/-- **The actual smaller source isomorphism earns the native quotient equivalence.**
For \(u\) invertible, the original quotient comparison is a linear equivalence
over \(A^{\mathrm{op}}\), built from its proved injectivity and surjectivity.

Source: derived here.
-/
def sourceQuotientComparisonEquiv [IsIso u] :
    letI := largerSourceCoefficients h.left Z ρ
    letI := smallerSourceCoefficients h.left Z ρ
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    ((Y' ⟶ Z) ⧸ (restrictSourceCoefficients h.right Z (σ.comp χ)).ker) ≃ₗ[Aᵐᵒᵖ]
      ((Y ⟶ Z) ⧸ (restrictSourceCoefficients h.left Z ρ).ker) := by
  letI := largerSourceCoefficients h.left Z ρ
  letI := smallerSourceCoefficients h.left Z ρ
  letI := largerSourceCoefficients h.right Z (σ.comp χ)
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  exact LinearEquiv.ofBijective (sourceQuotientComparison h ρ σ χ hv Z)
    ⟨sourceQuotientComparison_injective h ρ σ χ hv Z,
      sourceQuotientComparison_surjective h ρ σ χ hv Z⟩

/-- **The actual larger source comparison intertwines the original hom projectors.**
For \(P=ER\) and \(P'=E'R'\), the original coefficient-linear maps satisfy
\(P(v^*f)=v^*(P'f)\). This follows from both earned source-retract squares.

Source: derived here.
-/
theorem sourceComparison_projector (f : Y' ⟶ Z) :
    letI := largerSourceCoefficients h.left Z ρ
    letI := smallerSourceCoefficients h.left Z ρ
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    extendSourceCoefficients h.left Z ρ
        (restrictSourceCoefficients h.left Z ρ (largerSourceComparison h ρ σ χ hv Z f)) =
      largerSourceComparison h ρ σ χ hv Z
        (extendSourceCoefficients h.right Z (σ.comp χ)
          (restrictSourceCoefficients h.right Z (σ.comp χ) f)) := by
  letI := largerSourceCoefficients h.left Z ρ
  letI := smallerSourceCoefficients h.left Z ρ
  letI := largerSourceCoefficients h.right Z (σ.comp χ)
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  have hr := congrArg (fun t => t f)
    (restrictSourceCoefficients_comparison h ρ σ χ hv Z)
  have he := congrArg (fun t => t (restrictSourceCoefficients h.right Z (σ.comp χ) f))
    (extendSourceCoefficients_comparison h ρ σ χ hv Z)
  exact (congrArg (extendSourceCoefficients h.left Z ρ) hr).trans he

/-- **Epic smaller source maps give cancellation on the larger projector-fixed arrows.**
For \(u\) epic, two original arrows fixed by \(E'R'\) are equal whenever
their actual larger source comparisons agree. No injectivity of the
larger comparison or coefficient-ring map is assumed.

Source: derived here.
-/
theorem largerSourceComparison_cancel_fixed [Epi u] (f g : Y' ⟶ Z) :
    letI := largerSourceCoefficients h.left Z ρ
    letI := smallerSourceCoefficients h.left Z ρ
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    extendSourceCoefficients h.right Z (σ.comp χ)
        (restrictSourceCoefficients h.right Z (σ.comp χ) f) = f →
      extendSourceCoefficients h.right Z (σ.comp χ)
        (restrictSourceCoefficients h.right Z (σ.comp χ) g) = g →
      largerSourceComparison h ρ σ χ hv Z f = largerSourceComparison h ρ σ χ hv Z g →
      f = g := by
  letI := largerSourceCoefficients h.left Z ρ
  letI := smallerSourceCoefficients h.left Z ρ
  letI := largerSourceCoefficients h.right Z (σ.comp χ)
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  intro hf hg heq
  have hn := congrArg (restrictSourceCoefficients h.left Z ρ) heq
  have hnf := congrArg (fun t => t f)
    (restrictSourceCoefficients_comparison h ρ σ χ hv Z)
  have hng := congrArg (fun t => t g)
    (restrictSourceCoefficients_comparison h ρ σ χ hv Z)
  have hs := smallerSourceComparison_injective h ρ σ χ hv Z
    (hnf.symm.trans (hn.trans hng))
  exact hf.symm.trans ((congrArg (extendSourceCoefficients h.right Z (σ.comp χ)) hs).trans hg)

end CategoryTheory.Limits.WeightedKernel
