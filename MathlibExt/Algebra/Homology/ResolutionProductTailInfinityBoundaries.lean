/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ResolutionProductTailOriginalIncomingBoundary
public import MathlibExt.Algebra.Homology.ResolutionProductTailIncomingStabilization

/-!
# The genuine infinity-boundary image

Nonnegative resolution support stabilizes the recursive incoming
boundary at offset `p`. The physical finite boundary at that offset
comes from the resolution-zero prefix. The zero-tail/full-total
isomorphism identifies its boundary with the total
prefix boundary, retaining the first-layer projection.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.SpectralSequence HomologicalComplex

universe u v

namespace HomologicalComplex₂.ResolutionProductTailCommonBoundary

variable {D : Type u} [Category.{v} D] [Abelian D]
  [LocallySmall.{v} D] [WellPowered.{v} D] [HasWidePullbacks.{v} D]
  [HasCoproducts.{v} D]
  (K : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)) [K.HasTotal (.down ℤ)]
  (hz : ∀ i j : ℤ, j < 0 → IsZero ((K.X i).X j))

local notation "S" => K.dualResolutionTailSpectralSequence

include hz

/-- At a nonnegative resolution cut, the genuine infinity boundaries
are the image of the incoming total-prefix boundary in the layer. -/
theorem initialBoundariesInfinity_eq_originalIncoming (p q : ℤ) (hp : 0 ≤ p) :
    (Subobject.map (finiteStageFirstLayerIso K p q).hom).obj
      (initialPageBoundariesInfinity S (p, q)) =
        Subobject.mk (image.ι (incomingBoundary K p (p + q) ≫
          kernel.ι (connecting K p (p + q)))) := by
  let n := p + q
  let β := incomingBoundary K p n ≫ kernel.ι (connecting K p n)
  let δ := (physicalTriangleSequence_shortExact K 0 p (p + 1) hp (by omega)).δ
    (n - 1) n (by omega)
  let e₀ := (HomologicalComplex.homologyFunctor D (.up ℤ) (n - 1)).mapIso
    (finitePrefixOriginalIso K hz p hp)
  have hδ : δ = e₀.hom ≫ β := by
    simpa only [δ, e₀, β, Functor.mapIso_hom, Category.assoc,
      incomingBoundary_ι] using originalIncomingBoundary_transport K hz p n hp
  letI : IsIso (image.preComp e₀.hom β) := isIso_of_mono_of_epi _
  let e := image.eqToIso hδ ≪≫ asIso (image.preComp e₀.hom β)
  have he : e.hom ≫ image.ι β = image.ι δ := by
    simp only [e, Iso.trans_hom, Category.assoc, image.preComp_ι]
    exact (image.eq_fac hδ).symm
  rw [initialBoundariesInfinity_eq_finite K hz p q, finiteStageBoundarySubobject_physical]
  have h : p - (p.toNat : ℤ) = 0 := by omega
  simp only [h]
  exact Subobject.mk_eq_mk_of_comm _ _ e he

/-- The same boundary image is read by the literal first-page
comparison, preserving the sequence and chosen total. -/
theorem originalInitialBoundariesInfinity_eq_originalIncoming (p q : ℤ) (hp : 0 ≤ p) :
    (Subobject.map (K.dualResolutionTailSpectralSequenceE1PhysicalIso p q).hom).obj
      (initialPageBoundariesInfinity S (p, q)) =
        Subobject.mk (image.ι (incomingBoundary K p (p + q) ≫
          kernel.ι (connecting K p (p + q)))) := by
  rw [← finiteStageFirstLayerIso_eq_original]
  exact initialBoundariesInfinity_eq_originalIncoming K hz p q hp

end HomologicalComplex₂.ResolutionProductTailCommonBoundary
