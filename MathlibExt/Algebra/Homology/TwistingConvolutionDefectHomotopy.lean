/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.TwistingConvolutionDefect

/-!
# Actual boundaries under odd-cochain homotopy

For an arbitrary coefficient complex map φ, its convolution defect satisfies
the signed differential law inherited from convolution and native cochain
transport. If an odd cochain τ is closed and τ is changed by δh with |h|=0,
the change of Dφ(τ,τ) is the actual boundary of
Dφ(h,τ)-Dφ(τ,h)+Dφ(h,δh). The same formula holds for ordinary curvature.

Closedness is explicit. For a nonclosed τ, the boundary formula retains the
two correction terms involving δτ; no cohomology-class assertion is made from
those more general equations. No multiplicativity condition on φ is needed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomComplex.Cochain MonoidalCategory

namespace CochainComplex

variable {R : Type*} [CommRing R]
  {C A B : CochainComplex (ModuleCat R) ℤ}

variable [∀ (X₁ X₂ : GradedObject ℤ (ModuleCat R)), GradedObject.HasTensor X₁ X₂]
  [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
    ((curriedTensor (ModuleCat R)).obj X)]
  [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
    ((curriedTensor (ModuleCat R)).flip.obj X)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
    GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
    GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
    GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

variable [ComonObj C] [MonObj A] [MonObj B]

private theorem conv_differential_zero_one (h : HomComplex.Cochain C A 0)
    (τ : HomComplex.Cochain C A 1) :
    HomComplex.δ 1 2 (conv h τ) = conv (HomComplex.δ 0 1 h) τ +
      conv h (HomComplex.δ 1 2 τ) := by
  have e := conv_leibniz h τ
  change HomComplex.δ 1 2 (conv h τ) = conv (HomComplex.δ 0 1 h) τ +
    (0 : ℤ).negOnePow • conv h (HomComplex.δ 1 2 τ) at e
  simpa only [Int.negOnePow_zero, one_smul] using e

private theorem conv_differential_one_zero (τ : HomComplex.Cochain C A 1)
    (h : HomComplex.Cochain C A 0) :
    HomComplex.δ 1 2 (conv τ h) = conv (HomComplex.δ 1 2 τ) h -
      conv τ (HomComplex.δ 0 1 h) := by
  have e := conv_leibniz τ h
  change HomComplex.δ 1 2 (conv τ h) = conv (HomComplex.δ 1 2 τ) h +
    (1 : ℤ).negOnePow • conv τ (HomComplex.δ 0 1 h) at e
  simpa only [Int.negOnePow_one, Units.neg_smul, one_smul, sub_eq_add_neg] using e

private theorem conv_differential_one_one (τ σ : HomComplex.Cochain C A 1) :
    HomComplex.δ 2 3 (conv τ σ) = conv (HomComplex.δ 1 2 τ) σ -
      conv τ (HomComplex.δ 1 2 σ) := by
  have e := conv_leibniz τ σ
  change HomComplex.δ 2 3 (conv τ σ) = conv (HomComplex.δ 1 2 τ) σ +
    (1 : ℤ).negOnePow • conv τ (HomComplex.δ 1 2 σ) at e
  simpa only [Int.negOnePow_one, Units.neg_smul, one_smul, sub_eq_add_neg] using e

/-- The actual defect is additive in its first homogeneous factor. -/
theorem coefficientConvolutionDefect_add_left (φ : A ⟶ B) {m n : ℤ}
    (f h : HomComplex.Cochain C A m) (g : HomComplex.Cochain C A n) :
    coefficientConvolutionDefect φ (f + h) g =
      coefficientConvolutionDefect φ f g + coefficientConvolutionDefect φ h g := by
  simp only [coefficientConvolutionDefect, map_add, conv_add_left]
  abel

/-- The actual defect is additive in its second homogeneous factor. -/
theorem coefficientConvolutionDefect_add_right (φ : A ⟶ B) {m n : ℤ}
    (f : HomComplex.Cochain C A m) (g h : HomComplex.Cochain C A n) :
    coefficientConvolutionDefect φ f (g + h) =
      coefficientConvolutionDefect φ f g + coefficientConvolutionDefect φ f h := by
  simp only [coefficientConvolutionDefect, map_add, conv_add_right]
  abel

@[simp]
theorem coefficientConvolutionDefect_zero_left (φ : A ⟶ B) {m n : ℤ}
    (g : HomComplex.Cochain C A n) :
    coefficientConvolutionDefect φ (0 : HomComplex.Cochain C A m) g = 0 := by
  simp only [coefficientConvolutionDefect, map_zero, conv_zero_left, sub_self]

@[simp]
theorem coefficientConvolutionDefect_zero_right (φ : A ⟶ B) {m n : ℤ}
    (f : HomComplex.Cochain C A m) :
    coefficientConvolutionDefect φ f (0 : HomComplex.Cochain C A n) = 0 := by
  simp only [coefficientConvolutionDefect, map_zero, conv_zero_right, sub_self]

private theorem defect_differential_zero_one (φ : A ⟶ B)
    (h : HomComplex.Cochain C A 0) (τ : HomComplex.Cochain C A 1) :
    HomComplex.δ 1 2 (coefficientConvolutionDefect φ h τ) =
      coefficientConvolutionDefect φ (HomComplex.δ 0 1 h) τ +
        coefficientConvolutionDefect φ h (HomComplex.δ 1 2 τ) := by
  simp only [coefficientConvolutionDefect, HomComplex.δ_sub,
    conv_differential_zero_one, ← sourceTargetMap_δ, map_add]
  abel

private theorem defect_differential_one_zero (φ : A ⟶ B)
    (τ : HomComplex.Cochain C A 1) (h : HomComplex.Cochain C A 0) :
    HomComplex.δ 1 2 (coefficientConvolutionDefect φ τ h) =
      coefficientConvolutionDefect φ (HomComplex.δ 1 2 τ) h -
        coefficientConvolutionDefect φ τ (HomComplex.δ 0 1 h) := by
  simp only [coefficientConvolutionDefect, HomComplex.δ_sub,
    conv_differential_one_zero, ← sourceTargetMap_δ, map_sub]
  abel

/-- The signed native differential of two odd defect factors. -/
theorem coefficientConvolutionDefect_differential_odd (φ : A ⟶ B)
    (τ σ : HomComplex.Cochain C A 1) :
    HomComplex.δ 2 3 (coefficientConvolutionDefect φ τ σ) =
      coefficientConvolutionDefect φ (HomComplex.δ 1 2 τ) σ -
        coefficientConvolutionDefect φ τ (HomComplex.δ 1 2 σ) := by
  simp only [coefficientConvolutionDefect, HomComplex.δ_sub,
    conv_differential_one_one, ← sourceTargetMap_δ, map_sub]
  abel

/-- Closed odd inputs give an actual closed degree-two defect. -/
theorem coefficientConvolutionDefect_odd_closed (φ : A ⟶ B)
    (τ : HomComplex.Cochain C A 1) (hτ : HomComplex.δ 1 2 τ = 0) :
    HomComplex.δ 2 3 (coefficientConvolutionDefect φ τ τ) = 0 := by
  simp only [coefficientConvolutionDefect_differential_odd, hτ,
    coefficientConvolutionDefect_zero_left, coefficientConvolutionDefect_zero_right, sub_self]

/-- A native boundary perturbation of a closed odd cochain remains closed. -/
theorem oddCochain_boundary_perturbation_closed (τ : HomComplex.Cochain C A 1)
    (hτ : HomComplex.δ 1 2 τ = 0) (h : HomComplex.Cochain C A 0) :
    HomComplex.δ 1 2 (τ + HomComplex.δ 0 1 h) = 0 := by
  simp only [HomComplex.δ_add, HomComplex.δ_δ, hτ, add_zero]

/-- The general change formula keeps both correction terms involving the nonclosed input. -/
theorem coefficientConvolutionDefect_odd_change_boundary (φ : A ⟶ B)
    (τ : HomComplex.Cochain C A 1) (h : HomComplex.Cochain C A 0) :
    coefficientConvolutionDefect φ (τ + HomComplex.δ 0 1 h) (τ + HomComplex.δ 0 1 h) -
        coefficientConvolutionDefect φ τ τ =
      HomComplex.δ 1 2 (coefficientConvolutionDefect φ h τ -
          coefficientConvolutionDefect φ τ h +
            coefficientConvolutionDefect φ h (HomComplex.δ 0 1 h)) -
        coefficientConvolutionDefect φ h (HomComplex.δ 1 2 τ) +
          coefficientConvolutionDefect φ (HomComplex.δ 1 2 τ) h := by
  simp only [coefficientConvolutionDefect_add_left, coefficientConvolutionDefect_add_right,
    HomComplex.δ_add, HomComplex.δ_sub, defect_differential_zero_one,
    defect_differential_one_zero, HomComplex.δ_δ, coefficientConvolutionDefect_zero_right]
  abel

/-- A native boundary perturbation of a closed odd cochain changes its defect
by the displayed actual boundary. -/
theorem coefficientConvolutionDefect_odd_homotopy_boundary (φ : A ⟶ B)
    (τ : HomComplex.Cochain C A 1) (hτ : HomComplex.δ 1 2 τ = 0)
    (h : HomComplex.Cochain C A 0) :
    coefficientConvolutionDefect φ (τ + HomComplex.δ 0 1 h) (τ + HomComplex.δ 0 1 h) -
        coefficientConvolutionDefect φ τ τ =
      HomComplex.δ 1 2 (coefficientConvolutionDefect φ h τ -
        coefficientConvolutionDefect φ τ h +
          coefficientConvolutionDefect φ h (HomComplex.δ 0 1 h)) := by
  simpa only [hτ, coefficientConvolutionDefect_zero_left,
    coefficientConvolutionDefect_zero_right, sub_zero, add_zero] using
    coefficientConvolutionDefect_odd_change_boundary φ τ h

/-- Closedness of the actual odd cochain gives closed degree-two curvature. -/
theorem oddCurvature_closed (τ : HomComplex.Cochain C A 1)
    (hτ : HomComplex.δ 1 2 τ = 0) :
    HomComplex.δ 2 3 (HomComplex.δ 1 2 τ + conv τ τ) = 0 := by
  simp only [HomComplex.δ_add, HomComplex.δ_δ, conv_differential_one_one,
    hτ, conv_zero_left, conv_zero_right, sub_self, add_zero]

/-- General curvature change has the explicit residual commutator with δτ. -/
theorem oddCurvature_change_boundary (τ : HomComplex.Cochain C A 1)
    (h : HomComplex.Cochain C A 0) :
    (HomComplex.δ 1 2 (τ + HomComplex.δ 0 1 h) +
        conv (τ + HomComplex.δ 0 1 h) (τ + HomComplex.δ 0 1 h)) -
        (HomComplex.δ 1 2 τ + conv τ τ) =
      HomComplex.δ 1 2 (conv h τ - conv τ h + conv h (HomComplex.δ 0 1 h)) -
        conv h (HomComplex.δ 1 2 τ) + conv (HomComplex.δ 1 2 τ) h := by
  simp only [HomComplex.δ_add, HomComplex.δ_sub, HomComplex.δ_δ,
    conv_add_left, conv_add_right, conv_differential_zero_one,
    conv_differential_one_zero, conv_zero_right]
  abel

/-- The explicit curvature boundary is valid for a closed odd input. -/
theorem oddCurvature_homotopy_boundary (τ : HomComplex.Cochain C A 1)
    (hτ : HomComplex.δ 1 2 τ = 0) (h : HomComplex.Cochain C A 0) :
    (HomComplex.δ 1 2 (τ + HomComplex.δ 0 1 h) +
        conv (τ + HomComplex.δ 0 1 h) (τ + HomComplex.δ 0 1 h)) -
        (HomComplex.δ 1 2 τ + conv τ τ) =
      HomComplex.δ 1 2 (conv h τ - conv τ h + conv h (HomComplex.δ 0 1 h)) := by
  simpa only [hτ, conv_zero_left, conv_zero_right, sub_zero, add_zero] using
    oddCurvature_change_boundary τ h

end CochainComplex
