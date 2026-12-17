/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ProductTotalOneBandHomologyReader
public import MathlibExt.Algebra.Homology.HomologicalComplex.RecordedHomologyResolution
public import MathlibExt.Algebra.Homology.Embedding.DownNatToInt

/-!
# Original product-total column homology from recorded resolutions

The original column map agrees with the native unop functor map.
Recorded projective homology resolutions therefore give exactness of
these original maps and the initial monic augmentation. Only the actual
complex equality and augmentation fields are used.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
    (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]

/-- The original column morphism is the actual native unop cochain map. -/
theorem productTotalResolutionColumnMap_eq_unopFunctor_map (p : ℕ) :
    productTotalResolutionColumnMap M p =
      (unopFunctor C (.down ℤ)).map (M.flip.d ((p + 1 : ℕ) : ℤ) (p : ℤ)).op := by
  ext i
  rfl

/-- Consecutive original column homology maps have zero composite. -/
theorem productTotalResolutionColumnHomology_comp_zero (q : ℤ) (p : ℕ) :
    homologyMap (productTotalResolutionColumnMap M p) q ≫
      homologyMap (productTotalResolutionColumnMap M (p + 1)) q = 0 := by
  simpa only [productTotalResolutionColumnMap_eq_unopFunctor_map] using
    recordedHomologyRowMap_comp_zero M q ComplexShape.embeddingDownNatToInt p

local notation "H" q =>
  ((homologyFunctor Cᵒᵖ (.down ℤ) q).mapHomologicalComplex (.down ℤ)).obj M.flip
local notation "B" q => (ComplexShape.embeddingDownNatToInt.restrictionFunctor Cᵒᵖ).obj (H q)

/-- The recorded original homology resolution is exact in the actual column maps. -/
theorem productTotalResolutionColumnHomology_exact (q : ℤ) {Z : Cᵒᵖ}
    (R : ProjectiveResolution Z) (hR : R.complex = B q) (p : ℕ) :
    (ShortComplex.mk (homologyMap (productTotalResolutionColumnMap M p) q)
      (homologyMap (productTotalResolutionColumnMap M (p + 1)) q)
      (productTotalResolutionColumnHomology_comp_zero M q p)).Exact := by
  simpa only [productTotalResolutionColumnMap_eq_unopFunctor_map] using
    recordedHomologyResolution_exact M q ComplexShape.embeddingDownNatToInt R hR p

/-- Literal resolution augmentation data give the actual initial column Mono and Exact. -/
theorem productTotalResolutionColumnHomology_initial_mono_exact
    (q : ℤ) (A : ChainComplex Cᵒᵖ ℤ) (α : M.flip.X 0 ⟶ A)
    (R : ProjectiveResolution (A.homology q)) (hR : R.complex = B q)
    (π : B q ⟶ (ChainComplex.single₀ Cᵒᵖ).obj (A.homology q))
    (hπ : hR ▸ R.π = π) (hzero : π.f 0 = homologyMap α q) :
    Mono (homologyMap ((unopFunctor C (.down ℤ)).map α.op) q) ∧
      (ShortComplex.mk (homologyMap ((unopFunctor C (.down ℤ)).map α.op) q)
        (homologyMap (productTotalResolutionColumnMap M 0) q)
        (by
          simpa only [productTotalResolutionColumnMap_eq_unopFunctor_map] using
            recordedHomologyResolution_augmentation_comp_zero M q
              ComplexShape.embeddingDownNatToInt A R hR π hπ α hzero)).Exact := by
  simpa only [productTotalResolutionColumnMap_eq_unopFunctor_map] using
    recordedHomologyResolution_augmentation_mono_exact M q
      ComplexShape.embeddingDownNatToInt A R hR π hπ α hzero

end HomologicalComplex₂
