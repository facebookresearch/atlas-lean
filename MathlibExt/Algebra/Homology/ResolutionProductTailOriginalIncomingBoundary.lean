/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ResolutionProductTailFiniteBoundaryStage
public import MathlibExt.Algebra.Homology.ResolutionProductTailZeroIso

/-!
# The finite incoming layer boundary and the total prefix

The cokernel-composition sequence of the adjacent tail map and
its inclusion into the chosen total receives the prefix short
exact sequence. Its boundary is the prefix boundary followed
by the first-layer projection. The resolution-zero/full-total
isomorphism identifies the stabilized finite incoming sequence with this
same sequence.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace HomologicalComplex₂.ResolutionProductTailCommonBoundary

variable {D : Type u} [Category.{v} D] [Abelian D]
  (K : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)) [K.HasTotal (.down ℤ)]

private abbrev θ (p : ℤ) := K.dualResolutionTailMap p (p + 1) (by omega)
private abbrev incomingSequence (p : ℤ) :=
  cokernelCompShortComplex (θ K p) (K.dualResolutionTailInclusion p)

private theorem incomingSequence_shortExact (p : ℤ) :
    (incomingSequence K p).ShortExact := cokernelCompShortComplex_shortExact _ _

private def prefixToIncoming (p : ℤ) : prefixSequence K p ⟶ incomingSequence K p where
  τ₁ := cokernel.π (θ K p)
  τ₂ := cokernel.π (θ K p ≫ K.dualResolutionTailInclusion p)
  τ₃ := 𝟙 _
  comm₁₂ := by
    dsimp [prefixSequence, ShortComplex.cokernelSequence, incomingSequence,
      cokernelCompShortComplex, kernelCokernelCompSequence]
    simp only [cokernel.map, cokernel.π_desc]
  comm₂₃ := by
    dsimp [prefixSequence, ShortComplex.cokernelSequence, incomingSequence,
      cokernelCompShortComplex, kernelCokernelCompSequence]
    simp only [cokernel.map, cokernel.π_desc, Category.comp_id, Category.id_comp]

private theorem incomingSequence_boundary (p n : ℤ) :
    (incomingSequence_shortExact K p).δ (n - 1) n (by omega) =
      prefixBoundary K p n ≫ homologyMap (cokernel.π (θ K p)) n := by
  have h := HomologicalComplex.HomologySequence.δ_naturality
    (prefixToIncoming K p) (prefixSequence_shortExact K p)
    (incomingSequence_shortExact K p) (n - 1) n (by omega)
  simpa only [prefixToIncoming, homologyMap_id, Category.id_comp] using h.symm

variable (hz : ∀ i j : ℤ, j < 0 → IsZero ((K.X i).X j))

private def zeroTailIso : K.dualResolutionTail 0 ≅ K.dualResolutionTotal := by
  letI := K.isIso_dualResolutionTailInclusion_zero hz
  exact asIso (K.dualResolutionTailInclusion 0)

/-- The finite resolution prefix agrees with the prefix quotient
of the chosen full total through the resolution-zero inclusion. -/
def finitePrefixOriginalIso (p : ℤ) (hp : 0 ≤ p) :
    cokernel (K.dualResolutionTailMap 0 p hp) ≅ prefix K p := by
  exact cokernel.mapIso _ _ (Iso.refl _) (zeroTailIso K hz)
    (by simpa only [zeroTailIso, Iso.refl_hom, Category.id_comp] using
      K.dualResolutionTailMap_inclusion 0 p hp)

private def finiteIncomingSequenceIso (p : ℤ) (hp : 0 ≤ p) :
    cokernelCompShortComplex (θ K p) (K.dualResolutionTailMap 0 p hp) ≅
      incomingSequence K p := by
  let e₂ := cokernel.mapIso
    (θ K p ≫ K.dualResolutionTailMap 0 p hp)
    (θ K p ≫ K.dualResolutionTailInclusion p) (Iso.refl _) (zeroTailIso K hz)
    (by
      simp only [Iso.refl_hom, Category.id_comp, zeroTailIso]
      rw [Category.assoc, dualResolutionTailMap_inclusion])
  refine ShortComplex.isoMk (Iso.refl _) e₂ (finitePrefixOriginalIso K hz p hp) ?_ ?_
  · apply (cancel_epi (cokernel.π (θ K p))).1
    dsimp [incomingSequence, cokernelCompShortComplex, kernelCokernelCompSequence,
      e₂, finitePrefixOriginalIso]
    simp only [Category.assoc, Iso.refl_hom, Category.id_comp, Category.comp_id,
      cokernel.mapIso_hom, cokernel.map, cokernel.π_desc, cokernel.π_desc_assoc]
    exact congrArg (fun t => t ≫ cokernel.π (θ K p ≫ K.dualResolutionTailInclusion p))
      (K.dualResolutionTailMap_inclusion 0 p hp).symm
  · apply (cancel_epi (cokernel.π (θ K p ≫ K.dualResolutionTailMap 0 p hp))).1
    dsimp [incomingSequence, cokernelCompShortComplex, kernelCokernelCompSequence,
      e₂, finitePrefixOriginalIso]
    simp only [Category.assoc, Iso.refl_hom, Category.id_comp, Category.comp_id,
      cokernel.mapIso_hom, cokernel.map, cokernel.π_desc, cokernel.π_desc_assoc]

private def originalIncomingPhysicalIso (p : ℤ) (hp : 0 ≤ p) :
    physicalTriangleSequence K 0 p (p + 1) hp (by omega) ≅ incomingSequence K p :=
  (compositePhysicalSequenceIso K 0 p (p + 1) hp (by omega)).symm ≪≫
    finiteIncomingSequenceIso K hz p hp

/-- The stabilized physical incoming boundary is the prefix
boundary followed by the first-layer projection, with a constructed
isomorphism on its prefix domain and identity on the layer. -/
theorem originalIncomingBoundary_transport (p n : ℤ) (hp : 0 ≤ p) :
    (physicalTriangleSequence_shortExact K 0 p (p + 1) hp (by omega)).δ
        (n - 1) n (by omega) =
      homologyMap (finitePrefixOriginalIso K hz p hp).hom (n - 1) ≫
        prefixBoundary K p n ≫
          homologyMap (cokernel.π (K.dualResolutionTailMap p (p + 1) (by omega))) n := by
  have h := HomologicalComplex.HomologySequence.δ_naturality
    (originalIncomingPhysicalIso K hz p hp).hom
    (physicalTriangleSequence_shortExact K 0 p (p + 1) hp (by omega))
    (incomingSequence_shortExact K p) (n - 1) n (by omega)
  simpa only [originalIncomingPhysicalIso, compositePhysicalSequenceIso,
    finiteIncomingSequenceIso, Iso.trans_hom, ShortComplex.comp_τ₁, ShortComplex.comp_τ₃,
    ShortComplex.isoMk, ShortComplex.homMk, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, homologyMap_id,
    Category.comp_id, Category.id_comp, incomingSequence_boundary, Category.assoc] using h

end HomologicalComplex₂.ResolutionProductTailCommonBoundary
