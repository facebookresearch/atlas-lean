/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ProductTotalOriginalConnectingNormalForm
public import MathlibExt.Algebra.Homology.ResolutionProductTailCommonBoundary

/-!
# The actual restricted infinity boundary in the original tail

The original adjacent-tail retraction earns a graded section of the layer
projection. The intrinsic class cover represents the literal kernel of the
finite-detected connecting map. Its normalized cycle retains the original
restricted connecting map in degree `p + q`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open HomologicalComplex₂.ResolutionProductTailCommonBoundary

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
    (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]

/-- The actual original adjacent-tail degree sequence splits by its given retraction. -/
def productTotalLayerDegreeSplitting (p n : ℤ) :
    ((layerSequence M p).map (HomologicalComplex.eval C (.up ℤ) n)).Splitting := by
  let S := layerSequence M p
  haveI : Mono S.f := (layerSequence_shortExact M p).mono_f
  haveI : Epi S.g := (layerSequence_shortExact M p).epi_g
  have hS : (S.map (HomologicalComplex.eval C (.up ℤ) n)).Exact :=
    (layerSequence_shortExact M p).exact.map_of_mono_of_preservesKernel
      (HomologicalComplex.eval C (.up ℤ) n) (by infer_instance) (by infer_instance)
  exact ShortComplex.Splitting.ofExactOfRetraction _ hS
    (M.dualResolutionTailDegreeRetraction p (p + 1) n)
    (M.dualResolutionTailDegreeRetraction_inclusion p (p + 1) n (by omega))
    (by infer_instance)

/-- The graded section is earned from the actual adjacent-tail sequence. -/
def productTotalLayerDegreeSection (p n : ℤ) :
    (layer M p).X n ⟶ (M.dualResolutionTail p).X n :=
  (productTotalLayerDegreeSplitting M p n).s

theorem productTotalLayerDegreeSection_projection (p n : ℤ) :
    productTotalLayerDegreeSection M p n ≫ (layerSequence M p).g.f n = 𝟙 _ :=
  (productTotalLayerDegreeSplitting M p n).s_g

variable [HasCountableProducts C]

/-- The literal finite-detected connecting kernel has its native cycle class cover. -/
abbrev productTotalActualInfinityClassCover (p q : ℤ) : C :=
  RelativeConnecting.classCover (layerSequence M p) (p + q)
    (kernel.ι (inverseConnecting M p (p + q)))

/-- The constructed cycle represents the ORIGINAL restricted connecting morphism. -/
def productTotalActualInfinityCycle (p q : ℤ) :
    productTotalActualInfinityClassCover M p q ⟶
      (M.dualResolutionTail (p + 1)).cycles (p + q + 1) :=
  RelativeConnecting.classCycle (layerSequence M p) (layerSequence_shortExact M p)
    (p + q) (p + q + 1) (productTotalLayerDegreeSection M p (p + q))
    (productTotalLayerDegreeSection_projection M p (p + q))
    (kernel.ι (inverseConnecting M p (p + q)))

variable (hneg : ∀ i r : ℤ, r < 0 → IsZero ((M.X i).X r))
    (s : ∀ r : ℕ, Splitting ((M.flip).X (r : ℤ)))

/-- Normalize this actual cycle inside the same original next tail. -/
def productTotalActualInfinityNormalCycle (p q : ℤ) :
    productTotalActualInfinityClassCover M p q ⟶
      (M.dualResolutionTail (p + 1)).cycles (p + q + 1) :=
  productTotalOriginalCycleError M hneg (p + 1 : OrderDual ℤ) s (p + q)
    (productTotalActualInfinityCycle M p q)

/-- The original next-tail homology projection reads exactly the restricted boundary. -/
@[reassoc]
theorem productTotalActualInfinityNormalCycle_homologyπ (p q : ℤ) :
    productTotalActualInfinityNormalCycle M hneg s p q ≫
        (M.dualResolutionTail (p + 1)).homologyπ (p + q + 1) =
      RelativeConnecting.classCoverMap (layerSequence M p) (p + q)
          (kernel.ι (inverseConnecting M p (p + q))) ≫
        kernel.ι (inverseConnecting M p (p + q)) ≫ connecting M p (p + q) := by
  simpa only [productTotalActualInfinityNormalCycle, productTotalActualInfinityCycle,
    connecting] using productTotalOriginalConnecting_homologyπ M hneg
      (p + 1 : OrderDual ℤ) s (layerSequence M p).f (layerSequence M p).g
      (layerSequence M p).zero (layerSequence_shortExact M p) (p + q)
      (productTotalLayerDegreeSection M p (p + q))
      (productTotalLayerDegreeSection_projection M p (p + q))
      (kernel.ι (inverseConnecting M p (p + q)))

/-- The unresolved class is exactly the original unrestricted infinity obstruction. -/
theorem productTotalActualInfinityNormalCycle_zero_iff (p q : ℤ) :
    kernel.ι (inverseConnecting M p (p + q)) ≫ connecting M p (p + q) = 0 ↔
      productTotalActualInfinityNormalCycle M hneg s p q ≫
        (M.dualResolutionTail (p + 1)).homologyπ (p + q + 1) = 0 := by
  simpa only [productTotalActualInfinityNormalCycle, productTotalActualInfinityCycle,
    connecting] using productTotalOriginalConnecting_zero_iff M hneg
      (p + 1 : OrderDual ℤ) s (layerSequence M p).f (layerSequence M p).g
      (layerSequence M p).zero (layerSequence_shortExact M p) (p + q)
      (productTotalLayerDegreeSection M p (p + q))
      (productTotalLayerDegreeSection_projection M p (p + q))
      (kernel.ι (inverseConnecting M p (p + q)))

end HomologicalComplex₂
