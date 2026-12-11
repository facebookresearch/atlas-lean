/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.ProjectiveSplitting
public import MathlibExt.Algebra.Homology.CartanEilenberg.BoundaryFunctor

/-!
# Projective boundary kernels give an arbitrary-shape splitting

The actual incoming-image/kernel comparison converts projectivity of
the native boundary kernels into projectivity of outgoing images at
each allowed edge. At a terminal edge the differential and its image
are zero. Main's arbitrary-shape projective-image/homology constructor
then gives an actual splitting, with no integer-degree restriction.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι}

/-- The actual outgoing image is projective from the boundary kernel
at its target; no projectivity of the cycles is supplied. -/
theorem projective_outgoingImage_of_boundaryKernels
    (K : HomologicalComplex C c) (hB : ∀ j : ι, Projective (K.boundaries j)) (i : ι) :
    Projective (Abelian.image (K.d i (c.next i))) := by
  by_cases hrel : c.Rel i (c.next i)
  · have hi : c.prev (c.next i) = i := c.prev_eq' hrel
    have h := Projective.of_iso (K.incomingImageKernelIso (c.next i)).symm (hB (c.next i))
    simpa only [hi] using h
  · let f := K.d i (c.next i)
    have hf : f = 0 := K.shape i (c.next i) hrel
    have hι : Abelian.image.ι f = 0 := by
      apply (cancel_epi (Abelian.factorThruImage f)).mp
      rw [Abelian.image.fac, comp_zero, hf]
    have hz : IsZero (Abelian.image f) := by
      apply (IsZero.iff_id_eq_zero _).mpr
      apply (cancel_mono (Abelian.image.ι f)).mp
      simp only [Category.id_comp, zero_comp, hι]
    exact hz.projective

/-- The native projective-image constructor supplies an actual splitting
from the original boundary-kernel and homology projectivity data. -/
def Splitting.ofProjectiveBoundaryKernelsAndHomology
    (K : HomologicalComplex C c)
    (hB : ∀ i : ι, Projective (K.boundaries i))
    (hH : ∀ i : ι, Projective (K.homology i)) : Splitting K :=
  Splitting.ofProjectiveImagesAndHomology K
    (projective_outgoingImage_of_boundaryKernels K hB) hH

end HomologicalComplex
