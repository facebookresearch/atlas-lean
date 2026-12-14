/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.LeftDerived.KernelComparisonCoefficients

/-!
# Additive coefficient maps on the original obstruction

The original kernel inclusion computes addition and integer scalar action
of coefficient transformations on the obstruction. The canonical quotient
presentation gives the same laws on the preceding derived cokernels.
Native first Tor consequently has the corresponding scalar reader through
its actual boundary, and through its projective-presentation isomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.LeftDerivedDelta

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasProjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  [PreservesFiniteColimits F] [PreservesFiniteColimits G]
  (α β : F ⟶ G) {X Y : C} (f : X ⟶ Y) [Epi f]

theorem kernelComparisonCoefficientMap_add :
    kernelComparisonCoefficientMap (α + β) f =
      kernelComparisonCoefficientMap α f + kernelComparisonCoefficientMap β f := by
  apply (cancel_mono (kernel.ι (kernelComparison f G))).1
  simp only [kernelComparisonCoefficientMap_ι, Preadditive.add_comp]
  change kernel.ι (kernelComparison f F) ≫ (α.app (kernel f) + β.app (kernel f)) = _
  rw [Preadditive.comp_add]

theorem kernelComparisonCoefficientMap_zsmul (r : ℤ) :
    kernelComparisonCoefficientMap (r • α) f = r • kernelComparisonCoefficientMap α f := by
  apply (cancel_mono (kernel.ι (kernelComparison f G))).1
  simp only [kernelComparisonCoefficientMap_ι, Preadditive.zsmul_comp]
  change kernel.ι (kernelComparison f F) ≫ (r • α.app (kernel f)) = _
  rw [Preadditive.comp_zsmul]

@[simp]
theorem kernelComparisonCoefficientMap_zero :
    kernelComparisonCoefficientMap (0 : F ⟶ G) f = 0 := by
  apply (cancel_mono (kernel.ι (kernelComparison f G))).1
  simp only [kernelComparisonCoefficientMap_ι, zero_comp]
  change kernel.ι (kernelComparison f F) ≫ 0 = 0
  simp only [comp_zero]

theorem kernelComparisonDerivedCokernelCoefficientMap_add :
    kernelComparisonDerivedCokernelCoefficientMap (α + β) f =
      kernelComparisonDerivedCokernelCoefficientMap α f +
        kernelComparisonDerivedCokernelCoefficientMap β f := by
  apply (cancel_mono (kernelComparisonDerivedCokernelIso G f).hom).1
  simp only [Preadditive.add_comp, kernelComparisonDerivedCokernelIso_coefficient,
    kernelComparisonCoefficientMap_add, Preadditive.comp_add]

theorem kernelComparisonDerivedCokernelCoefficientMap_zsmul (r : ℤ) :
    kernelComparisonDerivedCokernelCoefficientMap (r • α) f =
      r • kernelComparisonDerivedCokernelCoefficientMap α f := by
  apply (cancel_mono (kernelComparisonDerivedCokernelIso G f).hom).1
  simp only [Preadditive.zsmul_comp, kernelComparisonDerivedCokernelIso_coefficient,
    kernelComparisonCoefficientMap_zsmul, Preadditive.comp_zsmul]

@[simp]
theorem kernelComparisonDerivedCokernelCoefficientMap_zero :
    kernelComparisonDerivedCokernelCoefficientMap (0 : F ⟶ G) f = 0 := by
  apply (cancel_mono (kernelComparisonDerivedCokernelIso G f).hom).1
  simp only [kernelComparisonDerivedCokernelIso_coefficient,
    kernelComparisonCoefficientMap_zero, comp_zero, zero_comp]

section Tor

open CategoryTheory.MonoidalCategory

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C]
  (A : C) (r : ℤ)

private theorem tensorCoefficient_zsmul_id :
    (tensoringLeft C).map (r • 𝟙 A) = r • 𝟙 ((tensoringLeft C).obj A) := by
  apply NatTrans.ext
  funext V
  change ((tensoringRight C).obj V).map (r • 𝟙 A) = r • 𝟙 (A ⊗ V)
  rw [Functor.map_zsmul, Functor.map_id]

/-- The actual Tor boundary reads scalar coefficients on the same obstruction. -/
@[reassoc]
theorem torKernelComparisonBoundary_coefficient_zsmul :
    ((Tor C 1).map (r • 𝟙 A)).app Y ≫ torKernelComparisonBoundary A f =
      torKernelComparisonBoundary A f ≫
        (r • 𝟙 (kernel (kernelComparison f ((tensoringLeft C).obj A)))) := by
  rw [torKernelComparisonBoundary_coefficient, tensorCoefficient_zsmul_id,
    kernelComparisonCoefficientMap_zsmul, kernelComparisonCoefficientMap_id]

/-- A projective presentation gives the same scalar reader through its native Tor Iso. -/
@[reassoc]
theorem torFirstKernelComparisonIso_coefficient_zsmul [Projective X] :
    ((Tor C 1).map (r • 𝟙 A)).app Y ≫ (torFirstKernelComparisonIso A f).hom =
      (torFirstKernelComparisonIso A f).hom ≫
        (r • 𝟙 (kernel (kernelComparison f ((tensoringLeft C).obj A)))) := by
  rw [torFirstKernelComparisonIso_coefficient, tensorCoefficient_zsmul_id,
    kernelComparisonCoefficientMap_zsmul, kernelComparisonCoefficientMap_id]

end Tor

end CategoryTheory.LeftDerivedDelta
