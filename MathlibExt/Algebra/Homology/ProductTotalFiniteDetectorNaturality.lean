/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ProductTotalFiniteDetectorCorrection
public import MathlibExt.Algebra.Homology.ResolutionProductTailNaturality
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
meta import Lean.Elab.Tactic.Omega

/-!
# Maps of earned finite-detector cycle witnesses

An integer bicomplex morphism induces the original contravariant product-tail maps.
These maps give the actual quotient and adjacent-layer morphisms, commute with finite
homology detection, and induce a map between the kernels of the original detected
connecting maps.

An earned finite-detector cycle is transported on its original cover. Its finite
vanishing conditions and restricted connecting-class reader commute with these maps.
The source cover remains epimorphic; no epimorphy onto the target kernel, naturality of
chosen graded sections, or canonical choice of corrected cycles is asserted.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open HomologicalComplex₂.ResolutionProductTailCommonBoundary

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  {M N : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)}
  [M.HasTotal (.down ℤ)] [N.HasTotal (.down ℤ)] {U : C}

/-- The native quotient map induced by the original tail coefficient maps. -/
def productTotalWindowCoefficient (w : N ⟶ M) (a b : ℤ) (hab : a ≤ b) :
    cokernel (M.dualResolutionTailMap a b hab) ⟶
      cokernel (N.dualResolutionTailMap a b hab) :=
  cokernel.map _ _ (dualResolutionTailHom w b) (dualResolutionTailHom w a)
    (dualResolutionTailHom_cutoff w hab).symm

/-- The window coefficient map keeps the original quotient projections. -/
@[reassoc]
theorem productTotalWindowCoefficient_π (w : N ⟶ M) (a b : ℤ) (hab : a ≤ b) :
    cokernel.π (M.dualResolutionTailMap a b hab) ≫
        productTotalWindowCoefficient w a b hab =
      dualResolutionTailHom w a ≫ cokernel.π (N.dualResolutionTailMap a b hab) :=
  cokernel.π_desc _ _ _

/-- The original adjacent-tail short exact sequences form an actual coefficient diagram. -/
def productTotalLayerSequenceCoefficient (w : N ⟶ M) (p : ℤ) :
    layerSequence M p ⟶ layerSequence N p where
  τ₁ := dualResolutionTailHom w (p + 1)
  τ₂ := dualResolutionTailHom w p
  τ₃ := productTotalWindowCoefficient w p (p + 1) (by omega)
  comm₁₂ := dualResolutionTailHom_cutoff w (by omega)
  comm₂₃ := (productTotalWindowCoefficient_π w p (p + 1) (by omega)).symm

/-- The original connecting maps commute with the actual tail and layer coefficient maps. -/
theorem productTotalConnecting_coefficient (w : N ⟶ M) (p n : ℤ) :
    connecting M p n ≫ homologyMap (dualResolutionTailHom w (p + 1)) (n + 1) =
      homologyMap (productTotalWindowCoefficient w p (p + 1) (by omega)) n ≫
        connecting N p n := by
  simpa only [connecting, productTotalLayerSequenceCoefficient] using
    HomologicalComplex.HomologySequence.δ_naturality
      (productTotalLayerSequenceCoefficient w p)
      (layerSequence_shortExact M p) (layerSequence_shortExact N p)
      n (n + 1) (by change n + 1 = n + 1; rfl)

variable [HasCountableProducts C]

/-- The product of the actual finite-window homology coefficient maps. -/
def productTotalFiniteHomologyCoefficient (w : N ⟶ M) (a n : ℤ) :
    ∏ᶜ (fun r : ℕ => (finiteQuotient M a r).homology n) ⟶
      ∏ᶜ (fun r : ℕ => (finiteQuotient N a r).homology n) :=
  Pi.map (fun r => homologyMap
    (productTotalWindowCoefficient w a (a + 1 + (r : ℤ)) (by omega)) n)

/-- The original finite detector commutes with the product of actual window maps. -/
theorem productTotalFiniteComparison_coefficient (w : N ⟶ M) (a n : ℤ) :
    finiteComparison M a n ≫ productTotalFiniteHomologyCoefficient w a n =
      homologyMap (dualResolutionTailHom w a) n ≫ finiteComparison N a n := by
  apply Pi.hom_ext
  intro r
  simp only [Category.assoc, productTotalFiniteHomologyCoefficient, Pi.map_π,
    finiteComparison_π, finiteComparison_π_assoc]
  rw [← homologyMap_comp, ← homologyMap_comp, productTotalWindowCoefficient_π]

/-- The original detected connecting map commutes with the coefficient diagram. -/
theorem productTotalInverseConnecting_coefficient (w : N ⟶ M) (p n : ℤ) :
    inverseConnecting M p n ≫
        productTotalFiniteHomologyCoefficient w (p + 1) (n + 1) =
      homologyMap (productTotalWindowCoefficient w p (p + 1) (by omega)) n ≫
        inverseConnecting N p n := by
  dsimp only [inverseConnecting]
  rw [Category.assoc, productTotalFiniteComparison_coefficient,
    ← Category.assoc, productTotalConnecting_coefficient, Category.assoc]

/-- The actual map of the kernels defining the original restricted infinity classes. -/
def productTotalInfinityKernelCoefficient (w : N ⟶ M) (p n : ℤ) :
    kernel (inverseConnecting M p n) ⟶ kernel (inverseConnecting N p n) :=
  kernel.map _ _
    (homologyMap (productTotalWindowCoefficient w p (p + 1) (by omega)) n)
    (productTotalFiniteHomologyCoefficient w (p + 1) (n + 1))
    (productTotalInverseConnecting_coefficient w p n)

/-- The kernel coefficient map retains both literal original inclusions. -/
@[reassoc]
theorem productTotalInfinityKernelCoefficient_ι (w : N ⟶ M) (p n : ℤ) :
    productTotalInfinityKernelCoefficient w p n ≫ kernel.ι (inverseConnecting N p n) =
      kernel.ι (inverseConnecting M p n) ≫
        homologyMap (productTotalWindowCoefficient w p (p + 1) (by omega)) n :=
  kernel.lift_ι _ _ _

/-- Map an actual cycle while retaining its finite-detector vanishing condition. -/
theorem productTotalFiniteCycle_coefficient_zero (w : N ⟶ M) (a n : ℤ) (r : ℕ)
    (ζ : U ⟶ (M.dualResolutionTail a).cycles n)
    (hz : ζ ≫ (M.dualResolutionTail a).homologyπ n ≫ finiteComparison M a n ≫
      Pi.π (fun k : ℕ => (finiteQuotient M a k).homology n) r = 0) :
    (ζ ≫ cyclesMap (dualResolutionTailHom w a) n) ≫
      (N.dualResolutionTail a).homologyπ n ≫ finiteComparison N a n ≫
        Pi.π (fun k : ℕ => (finiteQuotient N a k).homology n) r = 0 := by
  let πM := cokernel.π (M.dualResolutionTailMap a (a + 1 + (r : ℤ)) (by omega))
  let πN := cokernel.π (N.dualResolutionTailMap a (a + 1 + (r : ℤ)) (by omega))
  let q := productTotalWindowCoefficient w a (a + 1 + (r : ℤ)) (by omega)
  have hq : homologyMap πM n ≫ homologyMap q n =
      homologyMap (dualResolutionTailHom w a) n ≫ homologyMap πN n := by
    simpa only [homologyMap_comp] using
      congrArg (fun f => homologyMap f n)
        (productTotalWindowCoefficient_π w a (a + 1 + (r : ℤ)) (by omega))
  have hzM : ζ ≫ (M.dualResolutionTail a).homologyπ n ≫ homologyMap πM n = 0 := by
    simpa only [Category.assoc, finiteComparison_π] using hz
  calc
    _ = ζ ≫ (M.dualResolutionTail a).homologyπ n ≫
        homologyMap (dualResolutionTailHom w a) n ≫ homologyMap πN n := by
      rw [finiteComparison_π]
      simpa only [Category.assoc] using
        congrArg (fun f => ζ ≫ f ≫ homologyMap πN n)
          (homologyπ_naturality (dualResolutionTailHom w a) n).symm
    _ = (ζ ≫ (M.dualResolutionTail a).homologyπ n ≫ homologyMap πM n) ≫
        homologyMap q n := by
      simpa only [Category.assoc] using
        congrArg (fun f => ζ ≫ (M.dualResolutionTail a).homologyπ n ≫ f) hq.symm
    _ = 0 := by rw [hzM, zero_comp]

/-- The mapped actual cycle retains the original restricted connecting-class reader. -/
theorem productTotalFiniteCycle_coefficient_reader (w : N ⟶ M) (p q : ℤ)
    (e : U ⟶ productTotalActualInfinityClassCover M p q)
    (ζ : U ⟶ (M.dualResolutionTail (p + 3)).cycles (p + q + 1))
    (hζ : ζ ≫ (M.dualResolutionTail (p + 3)).homologyπ (p + q + 1) ≫
      homologyMap (M.dualResolutionTailMap (p + 1) (p + 3) (by omega)) (p + q + 1) =
      e ≫ RelativeConnecting.classCoverMap (layerSequence M p) (p + q)
          (kernel.ι (inverseConnecting M p (p + q))) ≫
        kernel.ι (inverseConnecting M p (p + q)) ≫ connecting M p (p + q)) :
    (ζ ≫ cyclesMap (dualResolutionTailHom w (p + 3)) (p + q + 1)) ≫
      (N.dualResolutionTail (p + 3)).homologyπ (p + q + 1) ≫
        homologyMap (N.dualResolutionTailMap (p + 1) (p + 3) (by omega)) (p + q + 1) =
      e ≫ RelativeConnecting.classCoverMap (layerSequence M p) (p + q)
          (kernel.ι (inverseConnecting M p (p + q))) ≫
        productTotalInfinityKernelCoefficient w p (p + q) ≫
          kernel.ι (inverseConnecting N p (p + q)) ≫ connecting N p (p + q) := by
  have hcut : homologyMap (dualResolutionTailHom w (p + 3)) (p + q + 1) ≫
      homologyMap (N.dualResolutionTailMap (p + 1) (p + 3) (by omega)) (p + q + 1) =
      homologyMap (M.dualResolutionTailMap (p + 1) (p + 3) (by omega)) (p + q + 1) ≫
        homologyMap (dualResolutionTailHom w (p + 1)) (p + q + 1) := by
    simpa only [homologyMap_comp] using
      congrArg (fun f => homologyMap f (p + q + 1))
        (dualResolutionTailHom_cutoff w (show p + 1 ≤ p + 3 by omega))
  calc
    _ = ζ ≫ (M.dualResolutionTail (p + 3)).homologyπ (p + q + 1) ≫
        homologyMap (dualResolutionTailHom w (p + 3)) (p + q + 1) ≫
          homologyMap (N.dualResolutionTailMap (p + 1) (p + 3) (by omega)) (p + q + 1) := by
      simpa only [Category.assoc] using
        congrArg (fun f => ζ ≫ f ≫
          homologyMap (N.dualResolutionTailMap (p + 1) (p + 3) (by omega)) (p + q + 1))
          (homologyπ_naturality (dualResolutionTailHom w (p + 3)) (p + q + 1)).symm
    _ = ζ ≫ (M.dualResolutionTail (p + 3)).homologyπ (p + q + 1) ≫
        homologyMap (M.dualResolutionTailMap (p + 1) (p + 3) (by omega)) (p + q + 1) ≫
          homologyMap (dualResolutionTailHom w (p + 1)) (p + q + 1) := by rw [hcut]
    _ = (e ≫ RelativeConnecting.classCoverMap (layerSequence M p) (p + q)
          (kernel.ι (inverseConnecting M p (p + q))) ≫
        kernel.ι (inverseConnecting M p (p + q)) ≫ connecting M p (p + q)) ≫
          homologyMap (dualResolutionTailHom w (p + 1)) (p + q + 1) := by
      simpa only [Category.assoc] using
        congrArg (fun f => f ≫ homologyMap (dualResolutionTailHom w (p + 1)) (p + q + 1)) hζ
    _ = e ≫ RelativeConnecting.classCoverMap (layerSequence M p) (p + q)
          (kernel.ι (inverseConnecting M p (p + q))) ≫
        kernel.ι (inverseConnecting M p (p + q)) ≫
          homologyMap (productTotalWindowCoefficient w p (p + 1) (by omega)) (p + q) ≫
            connecting N p (p + q) := by
      simp only [Category.assoc]
      rw [productTotalConnecting_coefficient]
    _ = _ := by
      simpa only [Category.assoc] using congrArg
        (fun f => e ≫ RelativeConnecting.classCoverMap (layerSequence M p) (p + q)
          (kernel.ι (inverseConnecting M p (p + q))) ≫ f ≫ connecting N p (p + q))
        (productTotalInfinityKernelCoefficient_ι w p (p + q)).symm

variable (hneg : ∀ i r : ℤ, r < 0 → IsZero ((M.X i).X r))
  (s : ∀ r : ℕ, Splitting ((M.flip).X (r : ℤ)))

include hneg s

/-- Transport an earned finite-detector witness on its original epimorphic source cover. -/
theorem productTotalActualInfinity_finiteDetectorCoefficientWitness
    (w : N ⟶ M) (p q : ℤ) (L : Finset ℕ) :
    ∃ (W : C) (e : W ⟶ productTotalActualInfinityClassCover M p q)
        (ζM : W ⟶ (M.dualResolutionTail (p + 3)).cycles (p + q + 1))
        (ζN : W ⟶ (N.dualResolutionTail (p + 3)).cycles (p + q + 1)),
      Epi e ∧
        Epi (e ≫ RelativeConnecting.classCoverMap (layerSequence M p) (p + q)
          (kernel.ι (inverseConnecting M p (p + q)))) ∧
        ζN = ζM ≫ cyclesMap (dualResolutionTailHom w (p + 3)) (p + q + 1) ∧
        (∀ r ∈ L, ζN ≫ (N.dualResolutionTail (p + 3)).homologyπ (p + q + 1) ≫
          finiteComparison N (p + 3) (p + q + 1) ≫
            Pi.π (fun k : ℕ => (finiteQuotient N (p + 3) k).homology (p + q + 1)) r = 0) ∧
        ζN ≫ (N.dualResolutionTail (p + 3)).homologyπ (p + q + 1) ≫
          homologyMap (N.dualResolutionTailMap (p + 1) (p + 3) (by omega)) (p + q + 1) =
        e ≫ RelativeConnecting.classCoverMap (layerSequence M p) (p + q)
            (kernel.ι (inverseConnecting M p (p + q))) ≫
          productTotalInfinityKernelCoefficient w p (p + q) ≫
            kernel.ι (inverseConnecting N p (p + q)) ≫ connecting N p (p + q) := by
  obtain ⟨W, e, ζM, he, hcover, hreader, hfinite⟩ :=
    productTotalActualInfinity_finiteDetectorCorrection M hneg s p q L
  let ζN := ζM ≫ cyclesMap (dualResolutionTailHom w (p + 3)) (p + q + 1)
  refine ⟨W, e, ζM, ζN, he, hcover, rfl, ?_, ?_⟩
  · intro r hr
    exact productTotalFiniteCycle_coefficient_zero w (p + 3) (p + q + 1) r ζM (hfinite r hr)
  · exact productTotalFiniteCycle_coefficient_reader w p q e ζM hreader

end HomologicalComplex₂
