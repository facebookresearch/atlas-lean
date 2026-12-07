/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.NativeKernelFiberQuasiIso
public import MathlibExt.Algebra.Homology.SequentialHolimShiftedCoordinates
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialFunctorComparison
public import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# The actual strict inverse-limit comparison with native sequential holim

The original chosen inverse limit embeds into the actual product-difference
kernel. Its actual kernel map gives a cochain map to the native shifted cone,
with the original limit-to-product map as first component and zero second
component. This is natural in strict tower maps and additive coefficients.

An epimorphic actual complex product difference earns a short exact
limit-product-difference sequence. The native acyclic quotient certificate
then makes the same actual comparison a quasi-isomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.SequentialStrictHolimComparison

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasCountableProducts (CochainComplex C ℤ)]
  [HasLimitsOfShape ℕᵒᵖ (CochainComplex C ℤ)]

/-- The actual limit-to-native-holim cochain comparison. -/
def comparison (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) : limit K ⟶ sequentialHomotopyLimit K :=
  NativeKernelFiber.inclusion (sequentialDifference K) (sequentialLimitToProduct K)
    (sequentialLimitToProduct_comp_difference K)

@[reassoc]
theorem comparison_first (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i : ℤ) :
    (comparison K).f i ≫ sequentialHomotopyLimitFirst K i = (sequentialLimitToProduct K).f i :=
  NativeKernelFiber.inclusion_first (sequentialDifference K) (sequentialLimitToProduct K)
    (sequentialLimitToProduct_comp_difference K) i

@[reassoc]
theorem comparison_second (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i : ℤ) :
    (comparison K).f i ≫ sequentialHomotopyLimitSecond K i = 0 :=
  NativeKernelFiber.inclusion_second (sequentialDifference K) (sequentialLimitToProduct K)
    (sequentialLimitToProduct_comp_difference K) i

/-- The actual strict-limit and actual native holim maps commute with comparison. -/
@[reassoc]
theorem naturality {K L : ℕᵒᵖ ⥤ CochainComplex C ℤ} (a : K ⟶ L) :
    comparison K ≫ sequentialHomotopyLimitMap a = limMap a ≫ comparison L := by
  apply HomologicalComplex.hom_ext
  intro i
  apply NativeKernelFiber.ext_to (sequentialDifference L) i
  · have hp := congrArg (fun f => f.f i) (sequentialLimitToProduct_naturality a)
    simp only [HomologicalComplex.comp_f] at hp
    simp only [HomologicalComplex.comp_f, Category.assoc,
      NativeSequentialHolimCoordinates.map_first, comparison_first_assoc, comparison_first]
    exact hp
  · simp only [HomologicalComplex.comp_f, Category.assoc,
      NativeSequentialHolimCoordinates.map_second, comparison_second_assoc, comparison_second,
      CategoryTheory.Limits.zero_comp, CategoryTheory.Limits.comp_zero]

/-- The actual complex-difference epimorphism earns quasi-isomorphy through
the original short exact row and native identity-fiber acyclic quotient. -/
theorem quasiIso_of_epi (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (hK : Epi (sequentialDifference K)) :
    QuasiIso (comparison K) :=
  NativeKernelFiber.inclusion_quasiIso (sequentialLimitShortComplex K)
    (sequentialLimitShortComplex_shortExact_of_epi K hK)

section Coefficients

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasCountableProducts (CochainComplex D ℤ)]
  [HasLimitsOfShape ℕᵒᵖ (CochainComplex D ℤ)] (F : C ⥤ D) [F.Additive]

/-- The actual limit and product comparisons agree at the original chosen
limit-to-product inclusion, independently of product preservation by F. -/
@[reassoc]
theorem coefficient_limit_toProduct (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (sequentialLimitToProduct K) ≫
        piComparison (F.mapHomologicalComplex (ComplexShape.up ℤ)) (fun n : ℕ => K.obj (op n)) =
      limit.post K (F.mapHomologicalComplex (ComplexShape.up ℤ)) ≫
        sequentialLimitToProduct (K ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ)) := by
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, piComparison_comp_π, ← Functor.map_comp,
    sequentialLimitToProduct_π, Category.assoc, sequentialLimitToProduct_π, limit.post_π]

/-- Native additive coefficient maps commute with the actual strict-limit
comparison through their original chosen limit comparison. -/
@[reassoc]
theorem coefficient_naturality (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (comparison K) ≫
        sequentialHomotopyLimitCoefficientMap F K =
      limit.post K (F.mapHomologicalComplex (ComplexShape.up ℤ)) ≫
        comparison (K ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ)) := by
  apply HomologicalComplex.hom_ext
  intro i
  apply NativeKernelFiber.ext_to
    (sequentialDifference (K ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ))) i
  · have hp := congrArg (fun f => f.f i) (coefficient_limit_toProduct F K)
    simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f] at hp
    simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f, Category.assoc,
      NativeSequentialHolimCoordinates.coefficient_first,
      ← Functor.map_comp, comparison_first, comparison_first_assoc]
    exact hp
  · simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f, Category.assoc,
      NativeSequentialHolimCoordinates.coefficient_second, ← Functor.map_comp,
      comparison_second, Functor.map_zero, comparison_second_assoc,
      CategoryTheory.Limits.zero_comp, CategoryTheory.Limits.comp_zero]

end Coefficients

end CochainComplex.SequentialStrictHolimComparison
