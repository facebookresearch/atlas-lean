/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ResolutionProductTailFiniteCycleStage

/-!
# The genuine infinity cycles and finite-quotient detection

The recursive initial-page cycle stages are the physical finite
connecting kernels. Their genuine intersection is therefore the kernel
of the connecting map followed by the product of the finite
next-tail quotient projections. No compatible backward family is inferred.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.SpectralSequence HomologicalComplex

universe u v

namespace HomologicalComplex₂.ResolutionProductTailCommonBoundary

variable {D : Type u} [Category.{v} D] [Abelian D] [HasCountableProducts D]
  [LocallySmall.{v} D] [WellPowered.{v} D] [HasWidePullbacks.{v} D]
  [HasCoproducts.{v} D]
  (K : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)) [K.HasTotal (.down ℤ)]

local notation "S" => K.dualResolutionTailSpectralSequence

/-- The infinity cycles transport to the kernel detected by all
finite next-tail quotients, in total degree `p+q`. -/
theorem initialCyclesInfinity_eq_detectedKernel (p q : ℤ) :
    (Subobject.map (finiteStageFirstLayerIso K p q).hom).obj
      (initialPageCyclesInfinity S (p, q)) =
        Subobject.mk (kernel.ι (inverseConnecting K p (p + q))) := by
  let e := Subobject.mapIsoToOrderIso (finiteStageFirstLayerIso K p q)
  change e (⨅ k : ℕ, initialPageCycleSubobject S (p, q) k) = _
  rw [e.map_iInf]
  let J := ⨅ k : ℕ, e (initialPageCycleSubobject S (p, q) k)
  apply le_antisymm
  · have hcut (r : ℕ) : J ≤ Subobject.mk (kernel.ι (connecting K p (p + q) ≫
        homologyMap (cokernel.π
          (K.dualResolutionTailMap (p + 1) ((p + 1) + 1 + (r : ℤ)) (by omega)))
          (p + q + 1))) := by
      have h := iInf_le (fun k : ℕ => e (initialPageCycleSubobject S (p, q) k)) (r + 1)
      simpa only [e, finiteStageCycleSubobject_succ_kernel] using h
    have hz : J.arrow ≫ inverseConnecting K p (p + q) = 0 := by
      apply (inverseConnecting_comp_eq_zero_iff K p (p + q) J.arrow).2
      intro r
      let d := connecting K p (p + q) ≫ homologyMap (cokernel.π
        (K.dualResolutionTailMap (p + 1) ((p + 1) + 1 + (r : ℤ)) (by omega)))
        (p + q + 1)
      let a := Subobject.ofLEMk J (kernel.ι d) (hcut r)
      have ha : a ≫ kernel.ι d = J.arrow := Subobject.ofLEMk_comp (hcut r)
      have hd : J.arrow ≫ d = 0 := by
        rw [← ha, Category.assoc, kernel.condition, comp_zero]
      simpa only [d, Category.assoc, connecting_projection] using hd
    exact Subobject.le_mk_of_comm (kernel.lift _ J.arrow hz) (kernel.lift_ι _ _ _)
  · apply le_iInf
    intro k
    cases k with
    | zero =>
      letI := (initialPageStage S (p, q) 0).mono_incl
      change Subobject.mk (kernel.ι (inverseConnecting K p (p + q))) ≤
        (Subobject.map (finiteStageFirstLayerIso K p q).hom).obj
          (Subobject.mk (𝟙 ((S.page 1 le_rfl).X (p, q))))
      rw [Subobject.map_mk]
      refine Subobject.mk_le_mk_of_comm
        (kernel.ι (inverseConnecting K p (p + q)) ≫ (finiteStageFirstLayerIso K p q).inv) ?_
      simp only [Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    | succ r =>
      change Subobject.mk (kernel.ι (inverseConnecting K p (p + q))) ≤
        (Subobject.map (finiteStageFirstLayerIso K p q).hom).obj
          (initialPageCycleSubobject S (p, q) (r + 1))
      rw [finiteStageCycleSubobject_succ_kernel]
      have h := (inverseConnecting_comp_eq_zero_iff K p (p + q)
        (kernel.ι (inverseConnecting K p (p + q)))).1
          (kernel.condition (inverseConnecting K p (p + q))) r
      have hz : kernel.ι (inverseConnecting K p (p + q)) ≫
          (connecting K p (p + q) ≫ homologyMap (cokernel.π
            (K.dualResolutionTailMap (p + 1) ((p + 1) + 1 + (r : ℤ)) (by omega)))
            (p + q + 1)) = 0 := by
        simpa only [Category.assoc, connecting_projection] using h
      exact Subobject.mk_le_mk_of_comm (kernel.lift _ _ hz) (kernel.lift_ι _ _ _)

/-- The literal first-page physical comparison identifies the
genuine initial infinity cycles with the same detected connecting kernel. -/
theorem originalInitialCyclesInfinity_eq_detectedKernel (p q : ℤ) :
    (Subobject.map (K.dualResolutionTailSpectralSequenceE1PhysicalIso p q).hom).obj
      (initialPageCyclesInfinity S (p, q)) =
        Subobject.mk (kernel.ι (inverseConnecting K p (p + q))) := by
  rw [← finiteStageFirstLayerIso_eq_original]
  exact initialCyclesInfinity_eq_detectedKernel K p q

end HomologicalComplex₂.ResolutionProductTailCommonBoundary
