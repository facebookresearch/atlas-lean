/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.ProductTotalWindowImageKernelSequence
public import MathlibExt.Algebra.Homology.ProductTotalTailWindowHomologyComparison
public import MathlibExt.CategoryTheory.Abelian.RightDerived.NativeConnectingLeftExact
public import Mathlib.CategoryTheory.Adjunction.Limits

/-! # The original finite-window obstruction in native first right-derived limit -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex₂

variable {C : Type*} [Category* C] [Abelian C]
  [HasLimitsOfShape (OrderDual ℕ) C]
  [HasInjectiveResolutions (OrderDual ℕ ⥤ C)] [EnoughInjectives (OrderDual ℕ ⥤ C)]
  [HasDerivedCategory C] [HasDerivedCategory (OrderDual ℕ ⥤ C)]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
  (hneg : ∀ i r : ℤ, r < 0 → IsZero ((M.X i).X r))

local notation "L" => lim (J := OrderDual ℕ) (C := C)
local notation "S" p n => productTotalWindowImageKernelSequence M hneg p n
local notation "hS" p n => productTotalWindowImageKernelSequence_shortExact M hneg p n

/-- The original coherent-image obstruction is the canonical native degree-zero
connecting map into first right-derived limit of the actual image-lift kernel. -/
def productTotalWindowDerivedLimitObstruction (p : ℕ) (n : ℤ) :
    limit (productTotalWindowImageFunctor M hneg p n) ⟶
      (L.rightDerived 1).obj (productTotalWindowImageLiftKernelFunctor M hneg p n) :=
  L.nativeRightDerivedZeroConnecting (S p n) (hS p n)

/-- The original coherent window/image comparison kills its actual derived-limit obstruction. -/
@[reassoc (attr := simp)]
theorem productTotalWindowCoherentImageLift_derivedObstruction (p : ℕ) (n : ℤ) :
    productTotalWindowCoherentImageLift M hneg p n ≫
        productTotalWindowDerivedLimitObstruction M hneg p n = 0 :=
  L.nativeRightDerivedZeroConnecting_zero (S p n) (hS p n)

/-- The actual coherent-image comparison and derived-limit obstruction form an exact segment. -/
theorem productTotalWindowCoherentImageLift_derivedObstruction_exact (p : ℕ) (n : ℤ) :
    (ShortComplex.mk _ _
      (productTotalWindowCoherentImageLift_derivedObstruction M hneg p n)).Exact :=
  L.nativeRightDerivedZeroConnecting_exact (S p n) (hS p n)

/-- The original coherent window/image limit map is epic exactly when this
native first-derived-limit obstruction vanishes. -/
theorem productTotalWindowCoherentImageLift_epi_iff_derivedObstruction_eq_zero
    (p : ℕ) (n : ℤ) :
    Epi (productTotalWindowCoherentImageLift M hneg p n) ↔
      productTotalWindowDerivedLimitObstruction M hneg p n = 0 :=
  L.epi_map_iff_nativeRightDerivedZeroConnecting_eq_zero (S p n) (hS p n)

/-- The next actual derived-limit map is induced by the original image-lift kernel inclusion. -/
def productTotalWindowLiftKernelDerivedLimitMap (p : ℕ) (n : ℤ) :
    (L.rightDerived 1).obj (productTotalWindowImageLiftKernelFunctor M hneg p n) ⟶
      (L.rightDerived 1).obj (productTotalWindowHomologyFunctor M hneg p n) :=
  (L.rightDerived 1).map (productTotalWindowImageLiftKernelInclusion M hneg p n)

/-- The actual derived-limit obstruction kills the next original derived-limit inclusion. -/
@[reassoc (attr := simp)]
theorem productTotalWindowDerivedLimitObstruction_comp (p : ℕ) (n : ℤ) :
    productTotalWindowDerivedLimitObstruction M hneg p n ≫
        productTotalWindowLiftKernelDerivedLimitMap M hneg p n = 0 :=
  L.nativeRightDerivedZeroConnecting_comp_zero (S p n) (hS p n)

/-- The original compatible-image/first-derived-kernel/first-derived-window segment is exact. -/
theorem productTotalWindowDerivedLimitObstruction_comp_exact (p : ℕ) (n : ℤ) :
    (ShortComplex.mk _ _ (productTotalWindowDerivedLimitObstruction_comp M hneg p n)).Exact :=
  L.nativeRightDerivedZeroConnecting_left_exact (S p n) (hS p n)

/-- Monicity of the actual first-derived-limit kernel inclusion is equivalent
to epimorphy of the original coherent window/image comparison. -/
theorem productTotalWindowLiftKernelDerivedLimitMap_mono_iff (p : ℕ) (n : ℤ) :
    Mono (productTotalWindowLiftKernelDerivedLimitMap M hneg p n) ↔
      Epi (productTotalWindowCoherentImageLift M hneg p n) :=
  (L.nativeRightDerivedZeroConnecting_left_exact (S p n) (hS p n)).mono_g_iff.trans
    (productTotalWindowCoherentImageLift_epi_iff_derivedObstruction_eq_zero M hneg p n).symm

/-- The actual native obstruction preserves every original short-exact
kernel/window/image diagram morphism. -/
theorem productTotalWindowDerivedLimitObstruction_naturality
    (N : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [N.HasTotal (.down ℤ)]
    (hnegN : ∀ i r : ℤ, r < 0 → IsZero ((N.X i).X r)) (p : ℕ) (n : ℤ)
    (f : productTotalWindowImageKernelSequence M hneg p n ⟶
      productTotalWindowImageKernelSequence N hnegN p n) :
    limMap f.τ₃ ≫ productTotalWindowDerivedLimitObstruction N hnegN p n =
      productTotalWindowDerivedLimitObstruction M hneg p n ≫ (L.rightDerived 1).map f.τ₁ :=
  L.nativeRightDerivedZeroConnecting_naturality (hS p n)
    (productTotalWindowImageKernelSequence_shortExact N hnegN p n) f

/-- A projective test object has original coherent finite-window representatives
precisely when its specified native derived-limit obstruction is zero. -/
theorem productTotalWindow_existsCompatibleRepresentative_iff_derivedObstruction_eq_zero
    (p : ℕ) (n : ℤ) {Z : C} [Projective Z]
    (x : Z ⟶ limit (productTotalWindowImageFunctor M hneg p n)) :
    (∃ y : Z ⟶ limit (productTotalWindowHomologyFunctor M hneg p n),
      y ≫ productTotalWindowCoherentImageLift M hneg p n = x) ↔
      x ≫ productTotalWindowDerivedLimitObstruction M hneg p n = 0 :=
  L.exists_lift_iff_nativeRightDerivedZeroConnecting_eq_zero (S p n) (hS p n) x

/-- The literal original-tail coherent leading map has zero native derived-limit obstruction. -/
@[reassoc (attr := simp)]
theorem productTotalTailCoherentLeadingImage_derivedObstruction (p : ℕ) (n : ℤ) :
    productTotalTailCoherentLeadingImage M hneg p n ≫
        productTotalWindowDerivedLimitObstruction M hneg p n = 0 := by
  rw [productTotalTailCoherentLeadingImage, Category.assoc,
    productTotalWindowCoherentImageLift_derivedObstruction, comp_zero]

end HomologicalComplex₂
