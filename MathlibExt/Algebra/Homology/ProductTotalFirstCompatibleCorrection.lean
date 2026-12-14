/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.FiniteCycleBoundaryCorrection
public import MathlibExt.Algebra.Homology.ProductTotalActualInfinityCycle

/-!
# The first compatible correction of the actual infinity-boundary cycle

The literal inverse-connecting kernel kills every original finite quotient
class. Its two-column quotient therefore gives one native boundary cover.
The actual quotient section lifts that finite primitive back to the original
tail and leaves a compatible cycle in the deeper original tail.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open HomologicalComplex₂.ResolutionProductTailCommonBoundary

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
    (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]

/-- The actual window quotient splits in each degree by its original tail retraction. -/
def productTotalWindowDegreeSplitting (a b : ℤ) (hab : a ≤ b) (n : ℤ) :
    ((ShortComplex.cokernelSequence (M.dualResolutionTailMap a b hab)).map
      (HomologicalComplex.eval C (.up ℤ) n)).Splitting := by
  let S := ShortComplex.cokernelSequence (M.dualResolutionTailMap a b hab)
  have hS : S.ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact _
      mono_f := by infer_instance
      epi_g := by infer_instance }
  haveI : Mono S.f := hS.mono_f
  haveI : Epi S.g := hS.epi_g
  have hE : (S.map (HomologicalComplex.eval C (.up ℤ) n)).Exact :=
    hS.exact.map_of_mono_of_preservesKernel (HomologicalComplex.eval C (.up ℤ) n)
      (by infer_instance) (by infer_instance)
  exact ShortComplex.Splitting.ofExactOfRetraction _ hE
    (M.dualResolutionTailDegreeRetraction a b n)
    (M.dualResolutionTailDegreeRetraction_inclusion a b n hab) (by infer_instance)

/-- This graded section uses the computed original quotient and degree retraction. -/
def productTotalWindowDegreeSection (a b : ℤ) (hab : a ≤ b) (n : ℤ) :
    (cokernel (M.dualResolutionTailMap a b hab)).X n ⟶ (M.dualResolutionTail a).X n :=
  (productTotalWindowDegreeSplitting M a b hab n).s

theorem productTotalWindowDegreeSection_projection (a b : ℤ) (hab : a ≤ b) (n : ℤ) :
    productTotalWindowDegreeSection M a b hab n ≫
      (cokernel.π (M.dualResolutionTailMap a b hab)).f n = 𝟙 _ :=
  (productTotalWindowDegreeSplitting M a b hab n).s_g

/-- The lifted finite primitive has no component in the later tail. -/
theorem productTotalWindowDegreeSection_retraction (a b : ℤ) (hab : a ≤ b) (n : ℤ) :
    productTotalWindowDegreeSection M a b hab n ≫
      M.dualResolutionTailDegreeRetraction a b n = 0 :=
  (productTotalWindowDegreeSplitting M a b hab n).s_r

variable [HasCountableProducts C]
    (hneg : ∀ i r : ℤ, r < 0 → IsZero ((M.X i).X r))
    (s : ∀ r : ℕ, Splitting ((M.flip).X (r : ℤ)))

/-- The actual normalized cycle still has zero image in the product of finite homologies. -/
theorem productTotalActualInfinityNormalCycle_finiteComparison (p q : ℤ) :
    productTotalActualInfinityNormalCycle M hneg s p q ≫
        (M.dualResolutionTail (p + 1)).homologyπ (p + q + 1) ≫
          finiteComparison M (p + 1) (p + q + 1) = 0 := by
  calc
    _ = RelativeConnecting.classCoverMap (layerSequence M p) (p + q)
          (kernel.ι (inverseConnecting M p (p + q))) ≫
        kernel.ι (inverseConnecting M p (p + q)) ≫ connecting M p (p + q) ≫
          finiteComparison M (p + 1) (p + q + 1) := by
      simpa only [Category.assoc] using congrArg
        (fun k => k ≫ finiteComparison M (p + 1) (p + q + 1))
        (productTotalActualInfinityNormalCycle_homologyπ M hneg s p q)
    _ = 0 := by
      change RelativeConnecting.classCoverMap (layerSequence M p) (p + q)
          (kernel.ι (inverseConnecting M p (p + q))) ≫
        (kernel.ι (inverseConnecting M p (p + q)) ≫ inverseConnecting M p (p + q)) = 0
      rw [kernel.condition, comp_zero]

/-- Classical permanence gives the actual cycle's vanishing class in every native window. -/
theorem productTotalActualInfinityNormalCycle_finiteQuotient (p q : ℤ) (r : ℕ) :
    (productTotalActualInfinityNormalCycle M hneg s p q ≫
        cyclesMap (cokernel.π
          (M.dualResolutionTailMap (p + 1) (p + 1 + 1 + (r : ℤ)) (by omega)))
          (p + q + 1)) ≫ (finiteQuotient M (p + 1) r).homologyπ (p + q + 1) = 0 := by
  let π := cokernel.π
    (M.dualResolutionTailMap (p + 1) (p + 1 + 1 + (r : ℤ)) (by omega))
  have h := congrArg
    (fun k => k ≫ Pi.π (fun t : ℕ => (finiteQuotient M (p + 1) t).homology (p + q + 1)) r)
    (productTotalActualInfinityNormalCycle_finiteComparison M hneg s p q)
  have h' : productTotalActualInfinityNormalCycle M hneg s p q ≫
      (M.dualResolutionTail (p + 1)).homologyπ (p + q + 1) ≫ homologyMap π (p + q + 1) = 0 := by
    simpa only [Category.assoc, finiteComparison_π, zero_comp] using h
  simpa only [Category.assoc] using
    (congrArg (fun k => productTotalActualInfinityNormalCycle M hneg s p q ≫ k)
      (HomologicalComplex.homologyπ_naturality π (p + q + 1))).symm.trans h'

/-- One native cover earns the first two compatible row corrections and a deeper cycle. -/
theorem productTotalActualInfinity_firstTwoCorrection (p q : ℤ) :
    ∃ (W : C) (e : W ⟶ productTotalActualInfinityClassCover M p q)
        (v : W ⟶ (M.dualResolutionTail (p + 1)).X (p + q))
        (ζ : W ⟶ (M.dualResolutionTail (p + 3)).cycles (p + q + 1)),
      Epi e ∧
        Epi (e ≫ RelativeConnecting.classCoverMap (layerSequence M p) (p + q)
          (kernel.ι (inverseConnecting M p (p + q)))) ∧
        v ≫ M.dualResolutionTailDegreeRetraction (p + 1) (p + 3) (p + q) = 0 ∧
        ζ ≫ cyclesMap (M.dualResolutionTailMap (p + 1) (p + 3) (by omega)) (p + q + 1) =
          e ≫ productTotalActualInfinityNormalCycle M hneg s p q -
            v ≫ (M.dualResolutionTail (p + 1)).toCycles (p + q) (p + q + 1) ∧
        ζ ≫ (M.dualResolutionTail (p + 3)).homologyπ (p + q + 1) ≫
            homologyMap (M.dualResolutionTailMap (p + 1) (p + 3) (by omega)) (p + q + 1) =
          e ≫ RelativeConnecting.classCoverMap (layerSequence M p) (p + q)
              (kernel.ι (inverseConnecting M p (p + q))) ≫
            kernel.ι (inverseConnecting M p (p + q)) ≫ connecting M p (p + q) := by
  let f := M.dualResolutionTailMap (p + 1) (p + 3) (by omega)
  let S := ShortComplex.cokernelSequence f
  have hS : S.ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact _
      mono_f := by infer_instance
      epi_g := by infer_instance }
  let ρ := productTotalWindowDegreeSection M (p + 1) (p + 3) (by omega) (p + q)
  have hρ : ρ ≫ S.g.f (p + q) = 𝟙 _ :=
    productTotalWindowDegreeSection_projection M (p + 1) (p + 3) (by omega) (p + q)
  have hz : (productTotalActualInfinityNormalCycle M hneg s p q ≫ cyclesMap S.g (p + q + 1)) ≫
      S.X₃.homologyπ (p + q + 1) = 0 := by
    have h := productTotalActualInfinityNormalCycle_finiteQuotient M hneg s p q 1
    have hb : p + 1 + 1 + (1 : ℤ) = p + 3 := by omega
    rw [hb] at h
    exact h
  obtain ⟨W, e, w, v, ζ, he, hv, hw, hζ, hclass⟩ :=
    CompatibleFiniteCorrection.exists_correction S hS (p + q) (p + q + 1)
      ((ComplexShape.up ℤ).prev_eq' (by rfl)) ρ hρ
      (productTotalActualInfinityNormalCycle M hneg s p q) hz
  haveI : Epi e := he
  have hsupp : v ≫ M.dualResolutionTailDegreeRetraction (p + 1) (p + 3) (p + q) = 0 := by
    rw [hv, Category.assoc, productTotalWindowDegreeSection_retraction, comp_zero]
  refine ⟨W, e, v, ζ, he, inferInstance, hsupp, hζ, ?_⟩
  simpa only [Category.assoc, productTotalActualInfinityNormalCycle_homologyπ] using hclass

end HomologicalComplex₂
