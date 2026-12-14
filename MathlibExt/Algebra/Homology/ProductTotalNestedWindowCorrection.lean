/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ProductTotalFirstCompatibleCorrection

/-!
# Compatible finite choices from one longer original window

The original quotient restriction sends a longer-window primitive to a
shorter-window primitive on the same cover. Their lifted primitive difference
factors through the intermediate tail. Adding its actual boundary constructs
the shorter corrected cycle and preserves the deeper homology class. This
does not select one shorter choice that works for every longer window.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open HomologicalComplex₂.ResolutionProductTailCommonBoundary

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
    (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]

/-- The original longer quotient maps to the original shorter quotient. -/
def productTotalWindowRestriction (a b c : ℤ) (hab : a ≤ b) (hbc : b ≤ c) :
    cokernel (M.dualResolutionTailMap a c (hab.trans hbc)) ⟶
      cokernel (M.dualResolutionTailMap a b hab) :=
  cokernel.map _ _ (M.dualResolutionTailMap b c hbc) (𝟙 _) (by
    rw [Category.comp_id, M.dualResolutionTailMap_comp])

/-- The restriction keeps both original quotient projections. -/
@[reassoc]
theorem productTotalWindowRestriction_projection (a b c : ℤ)
    (hab : a ≤ b) (hbc : b ≤ c) :
    cokernel.π (M.dualResolutionTailMap a c (hab.trans hbc)) ≫
        productTotalWindowRestriction M a b c hab hbc =
      cokernel.π (M.dualResolutionTailMap a b hab) := by
  dsimp only [productTotalWindowRestriction, cokernel.map]
  rw [cokernel.π_desc, Category.id_comp]

variable [HasCountableProducts C]
    (hneg : ∀ i r : ℤ, r < 0 → IsZero ((M.X i).X r))
    (s : ∀ r : ℕ, Splitting ((M.flip).X (r : ℤ)))

/-- One longer primitive yields compatible shorter choices and survival to that longer cut. -/
theorem productTotalActualInfinity_nestedCorrection (p q : ℤ) (t : ℕ) :
    ∃ (W : C) (e : W ⟶ productTotalActualInfinityClassCover M p q)
        (vB vC : W ⟶ (M.dualResolutionTail (p + 1)).X (p + q))
        (ζB : W ⟶ (M.dualResolutionTail (p + 3)).cycles (p + q + 1))
        (ζC : W ⟶ (M.dualResolutionTail (p + 3 + (t : ℤ))).cycles (p + q + 1))
        (h : W ⟶ (M.dualResolutionTail (p + 3)).X (p + q)),
      Epi e ∧
        vB ≫ M.dualResolutionTailDegreeRetraction (p + 1) (p + 3) (p + q) = 0 ∧
        vC ≫ M.dualResolutionTailDegreeRetraction (p + 1) (p + 3 + (t : ℤ)) (p + q) = 0 ∧
        vB ≫ (cokernel.π
          (M.dualResolutionTailMap (p + 1) (p + 3) (by omega))).f (p + q) =
        vC ≫ (cokernel.π
          (M.dualResolutionTailMap (p + 1) (p + 3) (by omega))).f (p + q) ∧
        h ≫ (M.dualResolutionTailMap (p + 1) (p + 3) (by omega)).f (p + q) = vC - vB ∧
        ζB = ζC ≫ cyclesMap
          (M.dualResolutionTailMap (p + 3) (p + 3 + (t : ℤ)) (by omega)) (p + q + 1) +
          h ≫ (M.dualResolutionTail (p + 3)).toCycles (p + q) (p + q + 1) ∧
        ζB ≫ cyclesMap (M.dualResolutionTailMap (p + 1) (p + 3) (by omega)) (p + q + 1) =
          e ≫ productTotalActualInfinityNormalCycle M hneg s p q -
            vB ≫ (M.dualResolutionTail (p + 1)).toCycles (p + q) (p + q + 1) ∧
        ζC ≫ cyclesMap
          (M.dualResolutionTailMap (p + 1) (p + 3 + (t : ℤ)) (by omega)) (p + q + 1) =
          e ≫ productTotalActualInfinityNormalCycle M hneg s p q -
            vC ≫ (M.dualResolutionTail (p + 1)).toCycles (p + q) (p + q + 1) ∧
        ζC ≫ (M.dualResolutionTail (p + 3 + (t : ℤ))).homologyπ (p + q + 1) ≫
          homologyMap
            (M.dualResolutionTailMap (p + 3) (p + 3 + (t : ℤ)) (by omega)) (p + q + 1) =
          ζB ≫ (M.dualResolutionTail (p + 3)).homologyπ (p + q + 1) ∧
        (ζB ≫ cyclesMap (cokernel.π
          (M.dualResolutionTailMap (p + 3) (p + 3 + (t : ℤ)) (by omega))) (p + q + 1)) ≫
          (cokernel (M.dualResolutionTailMap (p + 3)
            (p + 3 + (t : ℤ)) (by omega))).homologyπ (p + q + 1) = 0 ∧
        ζB ≫ (M.dualResolutionTail (p + 3)).homologyπ (p + q + 1) ≫
          homologyMap (M.dualResolutionTailMap (p + 1) (p + 3) (by omega)) (p + q + 1) =
          e ≫ RelativeConnecting.classCoverMap (layerSequence M p) (p + q)
              (kernel.ι (inverseConnecting M p (p + q))) ≫
            kernel.ι (inverseConnecting M p (p + q)) ≫ connecting M p (p + q) := by
  let a := p + 1
  let b := p + 3
  let c := p + 3 + (t : ℤ)
  have hab : a ≤ b := by dsimp [a, b]; omega
  have hbc : b ≤ c := by dsimp [b, c]; omega
  let iAB := M.dualResolutionTailMap a b hab
  let iBC := M.dualResolutionTailMap b c hbc
  let iAC := M.dualResolutionTailMap a c (hab.trans hbc)
  let SB := ShortComplex.cokernelSequence iAB
  let SC := ShortComplex.cokernelSequence iAC
  have hSB : SB.ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact _
      mono_f := by infer_instance
      epi_g := by infer_instance }
  have hSC : SC.ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact _
      mono_f := by infer_instance
      epi_g := by infer_instance }
  let ρB := productTotalWindowDegreeSection M a b hab (p + q)
  let ρC := productTotalWindowDegreeSection M a c (hab.trans hbc) (p + q)
  have hρB : ρB ≫ SB.g.f (p + q) = 𝟙 _ :=
    productTotalWindowDegreeSection_projection M a b hab (p + q)
  have hρC : ρC ≫ SC.g.f (p + q) = 𝟙 _ :=
    productTotalWindowDegreeSection_projection M a c (hab.trans hbc) (p + q)
  let z := productTotalActualInfinityNormalCycle M hneg s p q
  have hz : (z ≫ cyclesMap SC.g (p + q + 1)) ≫ SC.X₃.homologyπ (p + q + 1) = 0 := by
    have h := productTotalActualInfinityNormalCycle_finiteQuotient M hneg s p q (1 + t)
    have hc : p + 1 + 1 + ((1 + t : ℕ) : ℤ) = c := by dsimp [c]; omega
    rw [hc] at h
    exact h
  obtain ⟨W, e, wC, vC, ζC, he, hvC, hwC, hζC, hclassC⟩ :=
    CompatibleFiniteCorrection.exists_correction SC hSC (p + q) (p + q + 1)
      ((ComplexShape.up ℤ).prev_eq' (by rfl)) ρC hρC z hz
  let rCB := productTotalWindowRestriction M a b c hab hbc
  have hr : SC.g.f (p + q) ≫ rCB.f (p + q) = SB.g.f (p + q) := by
    simpa only [HomologicalComplex.comp_f] using HomologicalComplex.congr_hom
      (productTotalWindowRestriction_projection M a b c hab hbc) (p + q)
  let wB := wC ≫ rCB.f (p + q)
  let vB := wB ≫ ρB
  have hvCproj : vC ≫ SC.g.f (p + q) = wC := by
    rw [hvC, Category.assoc, hρC, Category.comp_id]
  have hvBproj : vB ≫ SB.g.f (p + q) = wB := by
    simp only [vB, Category.assoc, hρB, Category.comp_id]
  have hvCshort : vC ≫ SB.g.f (p + q) = wB := by
    rw [← hr, ← Category.assoc, hvCproj]
  have hsupB : vB ≫ M.dualResolutionTailDegreeRetraction a b (p + q) = 0 := by
    simp only [vB, Category.assoc, productTotalWindowDegreeSection_retraction, comp_zero]
  have hsupC : vC ≫ M.dualResolutionTailDegreeRetraction a c (p + q) = 0 := by
    rw [hvC, Category.assoc, productTotalWindowDegreeSection_retraction, comp_zero]
  have hdiff : (vC - vB) ≫ SB.g.f (p + q) = 0 := by
    simp only [Preadditive.sub_comp, hvCshort, hvBproj, sub_self]
  haveI : Mono SB.f := hSB.mono_f
  let E := HomologicalComplex.eval C (.up ℤ) (p + q)
  have hE : (SB.map E).Exact := hSB.exact.map_of_mono_of_preservesKernel E
    (by infer_instance) (by infer_instance)
  haveI : Mono (SB.map E).f := by dsimp [E]; infer_instance
  let h := hE.lift (vC - vB) hdiff
  have hh : h ≫ iAB.f (p + q) = vC - vB := hE.lift_f (vC - vB) hdiff
  let ζB := ζC ≫ cyclesMap iBC (p + q + 1) +
    h ≫ (M.dualResolutionTail b).toCycles (p + q) (p + q + 1)
  have hm : cyclesMap iBC (p + q + 1) ≫ cyclesMap iAB (p + q + 1) =
      cyclesMap iAC (p + q + 1) := by
    rw [← cyclesMap_comp, M.dualResolutionTailMap_comp]
  have hn : h ≫ (M.dualResolutionTail b).toCycles (p + q) (p + q + 1) ≫
      cyclesMap iAB (p + q + 1) =
      (vC - vB) ≫ (M.dualResolutionTail a).toCycles (p + q) (p + q + 1) := by
    have hnat : h ≫ (M.dualResolutionTail b).toCycles (p + q) (p + q + 1) ≫
        cyclesMap iAB (p + q + 1) =
        (h ≫ iAB.f (p + q)) ≫
          (M.dualResolutionTail a).toCycles (p + q) (p + q + 1) := by
      apply (cancel_mono ((M.dualResolutionTail a).iCycles (p + q + 1))).1
      simpa only [Category.assoc, HomologicalComplex.cyclesMap_i,
        HomologicalComplex.toCycles_i_assoc, HomologicalComplex.toCycles_i] using
        congrArg (fun k => h ≫ k) (iAB.comm (p + q) (p + q + 1)).symm
    exact hnat.trans (congrArg
      (fun k => k ≫ (M.dualResolutionTail a).toCycles (p + q) (p + q + 1)) hh)
  have hζB : ζB ≫ cyclesMap iAB (p + q + 1) =
      e ≫ z - vB ≫ (M.dualResolutionTail a).toCycles (p + q) (p + q + 1) := by
    simp only [ζB, Preadditive.add_comp, Category.assoc, hm, hn]
    rw [hζC, Preadditive.sub_comp]
    exact sub_add_sub_cancel _ _ _
  have hcompat : ζC ≫ (M.dualResolutionTail c).homologyπ (p + q + 1) ≫
      homologyMap iBC (p + q + 1) =
      ζB ≫ (M.dualResolutionTail b).homologyπ (p + q + 1) := by
    simp only [ζB, Preadditive.add_comp, Category.assoc,
      HomologicalComplex.toCycles_comp_homologyπ, comp_zero, add_zero]
    exact congrArg (fun k => ζC ≫ k)
      (HomologicalComplex.homologyπ_naturality iBC (p + q + 1))
  let πBC := cokernel.π iBC
  have hd : ζB ≫ (M.dualResolutionTail b).homologyπ (p + q + 1) ≫
      homologyMap πBC (p + q + 1) = 0 := by
    calc
      _ = ζC ≫ (M.dualResolutionTail c).homologyπ (p + q + 1) ≫
          homologyMap iBC (p + q + 1) ≫ homologyMap πBC (p + q + 1) := by
        simpa only [Category.assoc] using congrArg
          (fun k => k ≫ homologyMap πBC (p + q + 1)) hcompat.symm
      _ = 0 := by
        simp only [← homologyMap_comp, cokernel.condition, homologyMap_zero, comp_zero]
  have hwindow : (ζB ≫ cyclesMap πBC (p + q + 1)) ≫
      (cokernel iBC).homologyπ (p + q + 1) = 0 := by
    simpa only [Category.assoc] using
      (congrArg (fun k => ζB ≫ k)
        (HomologicalComplex.homologyπ_naturality πBC (p + q + 1))).symm.trans hd
  have hclassB : ζB ≫ (M.dualResolutionTail b).homologyπ (p + q + 1) ≫
      homologyMap iAB (p + q + 1) =
      e ≫ z ≫ (M.dualResolutionTail a).homologyπ (p + q + 1) := by
    calc
      _ = ζC ≫ (M.dualResolutionTail c).homologyπ (p + q + 1) ≫
          homologyMap iBC (p + q + 1) ≫ homologyMap iAB (p + q + 1) := by
        simpa only [Category.assoc] using congrArg
          (fun k => k ≫ homologyMap iAB (p + q + 1)) hcompat.symm
      _ = ζC ≫ (M.dualResolutionTail c).homologyπ (p + q + 1) ≫
          homologyMap iAC (p + q + 1) := by
        rw [← homologyMap_comp, M.dualResolutionTailMap_comp]
      _ = _ := hclassC
  refine ⟨W, e, vB, vC, ζB, ζC, h, he, hsupB, hsupC,
    ?_, hh, rfl, hζB, hζC, hcompat, hwindow, ?_⟩
  · exact hvBproj.trans hvCshort.symm
  · rw [hclassB]
    exact congrArg (fun k => e ≫ k)
      (productTotalActualInfinityNormalCycle_homologyπ M hneg s p q)

end HomologicalComplex₂
