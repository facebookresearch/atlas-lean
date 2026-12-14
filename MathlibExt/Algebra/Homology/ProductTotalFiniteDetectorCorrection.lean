/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ProductTotalNestedWindowCorrection
public import Mathlib.Data.Finset.Lattice.Fold
meta import Lean.Elab.Tactic.Omega

/-!
# Compatible corrections for finitely many original tail detectors

A class killed by one longer original window is killed by every shorter window. Applying
the nested-window correction at the largest index in a finite detector set therefore
gives one deeper cycle, on one epimorphic cover, satisfying every detector in that set.
The image of its homology class in the original next tail is the original restricted
connecting class.

The resulting choice and cover depend on the finite set. The assertion is that every
finite set admits such a choice, without asserting one choice for all detector indices.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open HomologicalComplex₂.ResolutionProductTailCommonBoundary

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)] {U : C}

/-- Vanishing in a longer original quotient implies vanishing in a shorter quotient. -/
theorem productTotalWindowHomology_zero_of_larger
    (a b c : ℤ) (hab : a ≤ b) (hbc : b ≤ c) (n : ℤ)
    (z : U ⟶ (M.dualResolutionTail a).homology n)
    (hz : z ≫ homologyMap
      (cokernel.π (M.dualResolutionTailMap a c (hab.trans hbc))) n = 0) :
    z ≫ homologyMap (cokernel.π (M.dualResolutionTailMap a b hab)) n = 0 := by
  let r := productTotalWindowRestriction M a b c hab hbc
  calc
    _ = z ≫ homologyMap
          (cokernel.π (M.dualResolutionTailMap a c (hab.trans hbc))) n ≫
        homologyMap r n := by
      rw [← homologyMap_comp, productTotalWindowRestriction_projection]
    _ = 0 := by rw [← Category.assoc, hz, zero_comp]

variable [HasCountableProducts C]

/-- One longer-window zero class kills the indicated component of the original finite detector. -/
theorem productTotalFiniteComparison_component_zero_of_larger_window
    (a n : ℤ) (r t : ℕ) (hrt : r + 1 ≤ t)
    (z : U ⟶ (M.dualResolutionTail a).homology n)
    (hz : z ≫ homologyMap
      (cokernel.π (M.dualResolutionTailMap a (a + (t : ℤ)) (by omega))) n = 0) :
    z ≫ finiteComparison M a n ≫
      Pi.π (fun k : ℕ => (finiteQuotient M a k).homology n) r = 0 := by
  rw [finiteComparison_π]
  exact productTotalWindowHomology_zero_of_larger M a (a + 1 + (r : ℤ))
    (a + (t : ℤ)) (by omega) (by omega) n z hz

variable (hneg : ∀ i r : ℤ, r < 0 → IsZero ((M.X i).X r))
  (s : ∀ r : ℕ, Splitting ((M.flip).X (r : ℤ)))

include hneg s

/-- Any finite set of detector components has a compatible original-tail cycle on one
intrinsic epimorphic cover, retaining the original restricted connecting class. -/
theorem productTotalActualInfinity_finiteDetectorCorrection
    (p q : ℤ) (L : Finset ℕ) :
    ∃ (W : C) (e : W ⟶ productTotalActualInfinityClassCover M p q)
        (ζ : W ⟶ (M.dualResolutionTail (p + 3)).cycles (p + q + 1)),
      Epi e ∧
        Epi (e ≫ RelativeConnecting.classCoverMap (layerSequence M p) (p + q)
          (kernel.ι (inverseConnecting M p (p + q)))) ∧
        ζ ≫ (M.dualResolutionTail (p + 3)).homologyπ (p + q + 1) ≫
          homologyMap (M.dualResolutionTailMap (p + 1) (p + 3) (by omega)) (p + q + 1) =
        e ≫ RelativeConnecting.classCoverMap (layerSequence M p) (p + q)
            (kernel.ι (inverseConnecting M p (p + q))) ≫
          kernel.ι (inverseConnecting M p (p + q)) ≫ connecting M p (p + q) ∧
        ∀ r ∈ L, ζ ≫ (M.dualResolutionTail (p + 3)).homologyπ (p + q + 1) ≫
          finiteComparison M (p + 3) (p + q + 1) ≫
            Pi.π (fun k : ℕ => (finiteQuotient M (p + 3) k).homology (p + q + 1)) r = 0 := by
  let t := L.sup id + 1
  obtain ⟨W, e, vB, vC, ζB, ζC, h, he, hsupB, hsupC,
      hproj, hdiff, hboundary, hζB, hζC, hcompat, hwindow, hclass⟩ :=
    productTotalActualInfinity_nestedCorrection M hneg s p q t
  letI epiCover : Epi e := he
  let π := cokernel.π
    (M.dualResolutionTailMap (p + 3) (p + 3 + (t : ℤ)) (by omega))
  have hz : (ζB ≫ (M.dualResolutionTail (p + 3)).homologyπ (p + q + 1)) ≫
      homologyMap π (p + q + 1) = 0 := by
    calc
      _ = (ζB ≫ cyclesMap π (p + q + 1)) ≫
          (cokernel (M.dualResolutionTailMap (p + 3)
            (p + 3 + (t : ℤ)) (by omega))).homologyπ (p + q + 1) := by
        simpa only [Category.assoc] using congrArg (fun k => ζB ≫ k)
          (HomologicalComplex.homologyπ_naturality π (p + q + 1))
      _ = 0 := hwindow
  refine ⟨W, e, ζB, he, inferInstance, hclass, ?_⟩
  intro r hr
  have hrt : r + 1 ≤ t := by
    have hle : r ≤ L.sup id := Finset.le_sup (f := id) hr
    dsimp only [t]
    omega
  simpa only [Category.assoc] using
    productTotalFiniteComparison_component_zero_of_larger_window M
      (p + 3) (p + q + 1) r t hrt
      (ζB ≫ (M.dualResolutionTail (p + 3)).homologyπ (p + q + 1)) hz

end HomologicalComplex₂
