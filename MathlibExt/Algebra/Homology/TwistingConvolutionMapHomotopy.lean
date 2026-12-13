/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.TwistingConvolutionDefectHomotopy
public import MathlibExt.Algebra.Homology.TwistingConvolutionDefectNaturality

/-!
# Native homotopies of source and coefficient maps

A native chain homotopy supplies its actual degree-minus-one cochain. Native
composition with this cochain gives explicit boundary formulas for changes
of source and coefficient maps, with the residual differential of the input
retained in every integer degree.

For a closed odd input, changing an arbitrary coefficient map by a chain
homotopy changes its degree-two convolution defect by a displayed boundary.
Two homotopic genuine coalgebra source maps give the corresponding actual
boundary for the defect and for curvature. No expected homology equality or
algebra-map hypothesis on the coefficient endpoints is supplied.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomComplex.Cochain MonoidalCategory

universe u v

namespace HomComplex.Cochain

variable {V : Type u} [Category.{v} V] [Preadditive V]
  {C C' A B : CochainComplex V ℤ} {n : ℤ}

/-- The actual coefficient-map homotopy composed after the original cochain. -/
def coefficientHomotopyCochain {φ₀ φ₁ : A ⟶ B} (H : Homotopy φ₀ φ₁)
    (f : Cochain C A n) : Cochain C B (n - 1) :=
  f.comp (HomComplex.Cochain.ofHomotopy H) (by omega)

/-- The actual source-map homotopy composed before the original cochain. -/
def sourceHomotopyCochain {ψ₀ ψ₁ : C' ⟶ C} (H : Homotopy ψ₀ ψ₁)
    (f : Cochain C A n) : Cochain C' A (n - 1) :=
  (HomComplex.Cochain.ofHomotopy H).comp f (by omega)

/-- Coefficient homotopies retain the residual differential in every degree. -/
theorem coefficientHomotopy_difference {φ₀ φ₁ : A ⟶ B} (H : Homotopy φ₀ φ₁)
    (f : Cochain C A n) :
    sourceTargetMap (𝟙 C) φ₀ f - sourceTargetMap (𝟙 C) φ₁ f =
      HomComplex.δ (n - 1) n (coefficientHomotopyCochain H f) +
        (HomComplex.δ n (n + 1) f).comp (HomComplex.Cochain.ofHomotopy H) (by omega) := by
  have hd := HomComplex.δ_comp f (HomComplex.Cochain.ofHomotopy H)
    (show n + (-1) = n - 1 by omega) (n + 1) 0 n (by omega) rfl (by decide)
  have hs : (-1 : ℤ).negOnePow = (-1 : ℤˣ) := by decide
  simp only [HomComplex.δ_ofHomotopy, hs, Units.neg_smul, one_smul,
    HomComplex.Cochain.comp_sub] at hd
  simp only [sourceTargetMap_apply, HomComplex.Cochain.id_comp, coefficientHomotopyCochain]
  rw [hd]
  abel

/-- Closed input cochains have the explicit coefficient-homotopy boundary. -/
theorem coefficientHomotopy_closed {φ₀ φ₁ : A ⟶ B} (H : Homotopy φ₀ φ₁)
    (f : Cochain C A n) (hf : HomComplex.δ n (n + 1) f = 0) :
    sourceTargetMap (𝟙 C) φ₀ f - sourceTargetMap (𝟙 C) φ₁ f =
      HomComplex.δ (n - 1) n (coefficientHomotopyCochain H f) := by
  simpa only [hf, HomComplex.Cochain.zero_comp, add_zero] using
    coefficientHomotopy_difference H f

/-- The native source-map homotopy has its required integer-degree phase and residual. -/
theorem sourceHomotopy_difference {ψ₀ ψ₁ : C' ⟶ C} (H : Homotopy ψ₀ ψ₁)
    (f : Cochain C A n) :
    sourceTargetMap ψ₀ (𝟙 A) f - sourceTargetMap ψ₁ (𝟙 A) f =
      n.negOnePow • HomComplex.δ (n - 1) n (sourceHomotopyCochain H f) -
        n.negOnePow • ((HomComplex.Cochain.ofHomotopy H).comp
          (HomComplex.δ n (n + 1) f) (by omega)) := by
  have hd := HomComplex.δ_comp (HomComplex.Cochain.ofHomotopy H) f
    (show (-1 : ℤ) + n = n - 1 by omega) 0 (n + 1) n (by omega) (by decide) rfl
  simp only [HomComplex.δ_ofHomotopy, HomComplex.Cochain.sub_comp] at hd
  simp only [sourceTargetMap_apply, HomComplex.Cochain.comp_id, sourceHomotopyCochain]
  rcases Int.units_eq_one_or n.negOnePow with hs | hs
  all_goals simp only [hs, Units.neg_smul, one_smul] at hd ⊢
  all_goals rw [hd]
  all_goals abel

/-- Closed input cochains have the phase-correct source-homotopy boundary. -/
theorem sourceHomotopy_closed {ψ₀ ψ₁ : C' ⟶ C} (H : Homotopy ψ₀ ψ₁)
    (f : Cochain C A n) (hf : HomComplex.δ n (n + 1) f = 0) :
    sourceTargetMap ψ₀ (𝟙 A) f - sourceTargetMap ψ₁ (𝟙 A) f =
      n.negOnePow • HomComplex.δ (n - 1) n (sourceHomotopyCochain H f) := by
  simpa only [hf, HomComplex.Cochain.comp_zero, smul_zero, sub_zero] using
    sourceHomotopy_difference H f

end HomComplex.Cochain

namespace CochainComplex

variable {R : Type*} [CommRing R]
  {C C' A B : CochainComplex (ModuleCat R) ℤ}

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

variable [ComonObj C] [ComonObj C'] [MonObj A] [MonObj B]

/-- Homotopic coefficient endpoints give this curvature boundary for a closed odd input. -/
theorem oddCurvature_coefficient_homotopy {φ₀ φ₁ : A ⟶ B} (H : Homotopy φ₀ φ₁)
    (τ : HomComplex.Cochain C A 1) (hτ : HomComplex.δ 1 2 τ = 0) :
    (HomComplex.δ 1 2 (sourceTargetMap (𝟙 C) φ₀ τ) +
        conv (sourceTargetMap (𝟙 C) φ₀ τ) (sourceTargetMap (𝟙 C) φ₀ τ)) -
        (HomComplex.δ 1 2 (sourceTargetMap (𝟙 C) φ₁ τ) +
          conv (sourceTargetMap (𝟙 C) φ₁ τ) (sourceTargetMap (𝟙 C) φ₁ τ)) =
      HomComplex.δ 1 2 (conv (coefficientHomotopyCochain H τ) (sourceTargetMap (𝟙 C) φ₁ τ) -
        conv (sourceTargetMap (𝟙 C) φ₁ τ) (coefficientHomotopyCochain H τ) +
        conv (coefficientHomotopyCochain H τ)
          (HomComplex.δ 0 1 (coefficientHomotopyCochain H τ))) := by
  let β := sourceTargetMap (𝟙 C) φ₁ τ
  let η := coefficientHomotopyCochain H τ
  have hβ : HomComplex.δ 1 2 β = 0 := by
    simp only [β, ← sourceTargetMap_δ, hτ, map_zero]
  have hd : sourceTargetMap (𝟙 C) φ₀ τ - β = HomComplex.δ 0 1 η :=
    coefficientHomotopy_closed H τ hτ
  have he : sourceTargetMap (𝟙 C) φ₀ τ = β + HomComplex.δ 0 1 η := by
    rw [← hd]
    abel
  have hc := oddCurvature_homotopy_boundary β hβ η
  simpa only [← he] using hc

/-- A homotopy of arbitrary coefficient endpoints gives this actual odd-defect boundary. -/
theorem coefficientConvolutionDefect_coefficient_homotopy {φ₀ φ₁ : A ⟶ B}
    (H : Homotopy φ₀ φ₁) (τ : HomComplex.Cochain C A 1)
    (hτ : HomComplex.δ 1 2 τ = 0) :
    coefficientConvolutionDefect φ₀ τ τ - coefficientConvolutionDefect φ₁ τ τ =
      HomComplex.δ 1 2 (conv (coefficientHomotopyCochain H τ) (sourceTargetMap (𝟙 C) φ₁ τ) -
        conv (sourceTargetMap (𝟙 C) φ₁ τ) (coefficientHomotopyCochain H τ) +
        conv (coefficientHomotopyCochain H τ) (HomComplex.δ 0 1 (coefficientHomotopyCochain H τ)) -
        coefficientHomotopyCochain H (HomComplex.δ 1 2 τ + conv τ τ)) := by
  let β := sourceTargetMap (𝟙 C) φ₁ τ
  let η := coefficientHomotopyCochain H τ
  let K := conv η β - conv β η + conv η (HomComplex.δ 0 1 η)
  have hc := oddCurvature_coefficient_homotopy H τ hτ
  have hχ := coefficientHomotopy_closed H (HomComplex.δ 1 2 τ + conv τ τ)
    (oddCurvature_closed τ hτ)
  change _ = HomComplex.δ 1 2 (K -
    coefficientHomotopyCochain H (HomComplex.δ 1 2 τ + conv τ τ))
  calc
    _ = ((HomComplex.δ 1 2 (sourceTargetMap (𝟙 C) φ₀ τ) +
          conv (sourceTargetMap (𝟙 C) φ₀ τ) (sourceTargetMap (𝟙 C) φ₀ τ)) -
        (HomComplex.δ 1 2 β + conv β β)) -
        (sourceTargetMap (𝟙 C) φ₀ (HomComplex.δ 1 2 τ + conv τ τ) -
          sourceTargetMap (𝟙 C) φ₁ (HomComplex.δ 1 2 τ + conv τ τ)) := by
      rw [coefficientCurvature_defect φ₀ τ, coefficientCurvature_defect φ₁ τ]
      abel
    _ = HomComplex.δ 1 2 K -
        HomComplex.δ 1 2 (coefficientHomotopyCochain H (HomComplex.δ 1 2 τ + conv τ τ)) := by
      rw [hc, hχ]
    _ = _ := by rw [HomComplex.δ_sub]

/-- Homotopic genuine coalgebra source endpoints give an explicit degree-two defect boundary. -/
theorem coefficientConvolutionDefect_source_homotopy {ψ₀ ψ₁ : C' ⟶ C}
    [IsComonHom ψ₀] [IsComonHom ψ₁] (H : Homotopy ψ₀ ψ₁) (φ : A ⟶ B)
    (τ : HomComplex.Cochain C A 1) (hτ : HomComplex.δ 1 2 τ = 0) :
    coefficientConvolutionDefect φ (sourceTargetMap ψ₀ (𝟙 A) τ) (sourceTargetMap ψ₀ (𝟙 A) τ) -
        coefficientConvolutionDefect φ (sourceTargetMap ψ₁ (𝟙 A) τ) (sourceTargetMap ψ₁ (𝟙 A) τ) =
      HomComplex.δ 1 2 (sourceHomotopyCochain H (coefficientConvolutionDefect φ τ τ)) := by
  rw [← coefficientConvolutionDefect_source ψ₀ φ, ← coefficientConvolutionDefect_source ψ₁ φ]
  have h := sourceHomotopy_closed H (coefficientConvolutionDefect φ τ τ)
    (coefficientConvolutionDefect_odd_closed φ τ hτ)
  have htwo : (2 : ℤ).negOnePow = (1 : ℤˣ) := by decide
  simpa only [htwo, one_smul] using h

/-- The same source homotopy gives the actual curvature boundary for a closed odd input. -/
theorem oddCurvature_source_homotopy {ψ₀ ψ₁ : C' ⟶ C}
    [IsComonHom ψ₀] [IsComonHom ψ₁] (H : Homotopy ψ₀ ψ₁)
    (τ : HomComplex.Cochain C A 1) (hτ : HomComplex.δ 1 2 τ = 0) :
    (HomComplex.δ 1 2 (sourceTargetMap ψ₀ (𝟙 A) τ) +
        conv (sourceTargetMap ψ₀ (𝟙 A) τ) (sourceTargetMap ψ₀ (𝟙 A) τ)) -
        (HomComplex.δ 1 2 (sourceTargetMap ψ₁ (𝟙 A) τ) +
          conv (sourceTargetMap ψ₁ (𝟙 A) τ) (sourceTargetMap ψ₁ (𝟙 A) τ)) =
      HomComplex.δ 1 2 (sourceHomotopyCochain H (HomComplex.δ 1 2 τ + conv τ τ)) := by
  rw [sourceTargetMap_curvature ψ₀ (𝟙 A) τ, sourceTargetMap_curvature ψ₁ (𝟙 A) τ]
  have h := sourceHomotopy_closed H (HomComplex.δ 1 2 τ + conv τ τ)
    (oddCurvature_closed τ hτ)
  have htwo : (2 : ℤ).negOnePow = (1 : ℤˣ) := by decide
  simpa only [htwo, one_smul] using h

end CochainComplex
