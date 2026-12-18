/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSplitScalarCoefficients
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSplitRightDerivedCoordinates

/-!
# Naturality of original native limit-cokernel coordinates

The positive split Roos boundary, read into the actual first-derived inverse-limit
object, lies in the native first-derived annihilator. Its published universal
linear inverse supplies an original cokernel coordinate.

This coordinate is natural under compatible original sequence maps and
contravariant testing-object maps. In a linear coefficient category it is also
linear over the coefficient ring, by testing-object scalar precomposition.
All native resolution, derived-category and exact-product contexts remain explicit.
No equality with a canonical native right-derived connecting transformation is imposed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uR uC vC

namespace CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasCountableProducts C]
  [HasExactLimitsOfShape (Discrete ℕ) C] [HasLimitsOfShape ℕᵒᵖ C]
  [HasExactLimitsOfShape (Discrete ℕᵒᵖ) C] [EnoughInjectives C]
  [HasInjectiveResolutions (ℕᵒᵖ ⥤ C)] [EnoughInjectives (ℕᵒᵖ ⥤ C)]
  [HasDerivedCategory (ℕᵒᵖ ⥤ C)] [HasDerivedCategory C]
  [(lim (J := ℕᵒᵖ) (C := C)).Additive]
  [PreservesFiniteLimits (lim (J := ℕᵒᵖ) (C := C))]

/-- **Compatible original maps preserve the actual native annihilator class.**
For \(\mu:S\to S'\), arbitrary component splittings and coherent \(x\), the
published first-derived source class map carries the constructed class to the
class of \(\lim\mu_3\circ x\). All displayed native contexts are retained.

Source: derived here. -/
theorem sequentialSplitRightDerivedKernelCoordinate_naturality
    {S S' : ShortComplex (ℕᵒᵖ ⥤ C)} (μ : S ⟶ S')
    (h : SequentialObjectwiseSplitting S) (h' : SequentialObjectwiseSplitting S')
    (U : C) (x : U ⟶ limit S.X₃) :
    (lim (J := ℕᵒᵖ) (C := C)).rightDerivedOneClassSource μ U
        (sequentialSplitRightDerivedKernelCoordinate S h U x) =
      sequentialSplitRightDerivedKernelCoordinate S' h' U (x ≫ limMap μ.τ₃) := by
  apply Subtype.ext
  exact sequentialSplitRightDerivedCoordinate_naturality μ h h' U x

/-- **Testing-object changes preserve the actual native annihilator class.**
For \(u:V\to U\), the constructed class of \(x\circ u\) is the published class
precomposition by \(u\). This retains the actual R1 object chart and all displayed contexts.

Source: derived here. -/
theorem sequentialSplitRightDerivedKernelCoordinate_precompose
    (S : ShortComplex (ℕᵒᵖ ⥤ C)) (h : SequentialObjectwiseSplitting S)
    {U V : C} (u : V ⟶ U) (x : U ⟶ limit S.X₃) :
    sequentialSplitRightDerivedKernelCoordinate S h V (u ≫ x) =
      (lim (J := ℕᵒᵖ) (C := C)).rightDerivedOneClassPrecompose S u
        (sequentialSplitRightDerivedKernelCoordinate S h U x) := by
  apply Subtype.ext
  exact sequentialSplitRightDerivedCoordinate_precompose S h u x

/-- **Compatible original maps preserve the original native cokernel coordinate.**
For \(\mu:S\to S'\), objectwise splitting choices and coherent \(x\), the
published original cokernel source map carries its native coordinate to the
native coordinate of \(\lim\mu_3\circ x\). The proof uses the already published
universal linear class inverse, in all displayed native contexts.

Source: derived here. -/
theorem sequentialSplitNativeCokernelCoordinate_naturality
    {S S' : ShortComplex (ℕᵒᵖ ⥤ C)} (μ : S ⟶ S')
    (h : SequentialObjectwiseSplitting S) (h' : SequentialObjectwiseSplitting S')
    (U : C) (x : U ⟶ limit S.X₃) :
    sequentialSplitNativeCokernelCoordinate S h U x ≫
        (lim (J := ℕᵒᵖ) (C := C)).nativeInjectiveCokernelMap μ =
      sequentialSplitNativeCokernelCoordinate S' h' U (x ≫ limMap μ.τ₃) := by
  apply ((lim (J := ℕᵒᵖ) (C := C)).rightDerivedOneClassLinearEquiv S'
    (sequentialShortExact_of_objectwiseSplitting S' h') U).injective
  rw [(lim (J := ℕᵒᵖ) (C := C)).rightDerivedOneClassLinearEquiv_source]
  change (lim (J := ℕᵒᵖ) (C := C)).rightDerivedOneClassSource μ U
      ((lim (J := ℕᵒᵖ) (C := C)).rightDerivedOneClassLinearEquiv S
        (sequentialShortExact_of_objectwiseSplitting S h) U
          (((lim (J := ℕᵒᵖ) (C := C)).rightDerivedOneClassLinearEquiv S
            (sequentialShortExact_of_objectwiseSplitting S h) U).symm
              (sequentialSplitRightDerivedKernelCoordinate S h U x))) =
    (lim (J := ℕᵒᵖ) (C := C)).rightDerivedOneClassLinearEquiv S'
      (sequentialShortExact_of_objectwiseSplitting S' h') U
        (((lim (J := ℕᵒᵖ) (C := C)).rightDerivedOneClassLinearEquiv S'
          (sequentialShortExact_of_objectwiseSplitting S' h') U).symm
            (sequentialSplitRightDerivedKernelCoordinate S' h' U (x ≫ limMap μ.τ₃)))
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact sequentialSplitRightDerivedKernelCoordinate_naturality μ h h' U x

/-- **Testing-object maps preserve original native cokernel coordinates.**
For \(u:V\to U\), the coordinate of \(x\circ u\) is \(u\) followed by the
original coordinate of \(x\). The actual published inverse class equivalence
retains this contravariant naturality in all displayed native contexts.

Source: derived here. -/
theorem sequentialSplitNativeCokernelCoordinate_precompose
    (S : ShortComplex (ℕᵒᵖ ⥤ C)) (h : SequentialObjectwiseSplitting S)
    {U V : C} (u : V ⟶ U) (x : U ⟶ limit S.X₃) :
    sequentialSplitNativeCokernelCoordinate S h V (u ≫ x) =
      u ≫ sequentialSplitNativeCokernelCoordinate S h U x := by
  apply ((lim (J := ℕᵒᵖ) (C := C)).rightDerivedOneClassLinearEquiv S
    (sequentialShortExact_of_objectwiseSplitting S h) V).injective
  rw [(lim (J := ℕᵒᵖ) (C := C)).rightDerivedOneClassLinearEquiv_precompose]
  change (lim (J := ℕᵒᵖ) (C := C)).rightDerivedOneClassLinearEquiv S
      (sequentialShortExact_of_objectwiseSplitting S h) V
        (((lim (J := ℕᵒᵖ) (C := C)).rightDerivedOneClassLinearEquiv S
          (sequentialShortExact_of_objectwiseSplitting S h) V).symm
            (sequentialSplitRightDerivedKernelCoordinate S h V (u ≫ x))) =
    (lim (J := ℕᵒᵖ) (C := C)).rightDerivedOneClassPrecompose S u
      ((lim (J := ℕᵒᵖ) (C := C)).rightDerivedOneClassLinearEquiv S
        (sequentialShortExact_of_objectwiseSplitting S h) U
          (((lim (J := ℕᵒᵖ) (C := C)).rightDerivedOneClassLinearEquiv S
            (sequentialShortExact_of_objectwiseSplitting S h) U).symm
              (sequentialSplitRightDerivedKernelCoordinate S h U x)))
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact sequentialSplitRightDerivedKernelCoordinate_precompose S h u x

variable {R : Type uR} [Semiring R] [Linear R C]

/-- **The original native cokernel coordinate is linear over the coefficient ring.**
For \(c\in R\) and coherent \(x\), the coordinate of \(cx\) is \(c\) times
the original coordinate. This follows from actual testing-object precomposition
by \(c1_U\); no ring-linearity of an unspecified derived model is assumed.
All displayed native and linear contexts are retained.

Source: derived here. -/
theorem sequentialSplitNativeCokernelCoordinate_smul
    (S : ShortComplex (ℕᵒᵖ ⥤ C)) (h : SequentialObjectwiseSplitting S)
    (U : C) (c : R) (x : U ⟶ limit S.X₃) :
    sequentialSplitNativeCokernelCoordinate S h U (c • x) =
      c • sequentialSplitNativeCokernelCoordinate S h U x := by
  have hc := sequentialSplitNativeCokernelCoordinate_precompose S h (c • 𝟙 U) x
  simpa only [Linear.smul_comp, Category.id_comp] using hc

/-- **The original native cokernel coordinate has its actual coefficient-linear map.**
For fixed original objectwise split \(S\), testing object \(U\), and linear
coefficient category, the constructed coordinate is an \(R\)-linear map between
the original morphism modules. Its values are the same universal inverse
coordinates, with all displayed native contexts retained.

Source: derived here. -/
def sequentialSplitNativeCokernelCoordinateRingLinear
    (S : ShortComplex (ℕᵒᵖ ⥤ C)) (h : SequentialObjectwiseSplitting S) (U : C) :
    (U ⟶ limit S.X₃) →ₗ[R] (U ⟶ cokernel (limMap S.g)) where
  toFun := sequentialSplitNativeCokernelCoordinate S h U
  map_add' x y := (sequentialSplitNativeCokernelCoordinate S h U).map_add x y
  map_smul' c x := sequentialSplitNativeCokernelCoordinate_smul S h U c x

end CategoryTheory.Limits
