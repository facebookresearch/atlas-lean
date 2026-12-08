/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.SpectralObject.StabilizedNativeSuccessor

/-!
# Vanishing of actual native page differentials at a stabilized term

The current/next omitted-interval bounds make the native cycle
inclusion and homology projection invertible. The cycle inclusion
annihilates every outgoing differential, and the class projection
annihilates every native boundary representative. Epic and monic
cancellation therefore prove that all differential components leaving
or entering this term are zero.

The vanishing is derived from the original interval bounds, rather than
assumed in order to construct a successor comparison.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type u} [Category.{v} C] [Abelian C] (X : SpectralObject C EInt)

/-- Every outgoing native differential component is zero at a term satisfying the current/next bounds. -/
theorem page_d_outgoing_eq_zero (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ)
    (br : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) r)
    (bn : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) (r + 1)) (pq' : ℤ × ℤ) :
    ((X.skeletalSpectralSequence).page r).d pq pq' = 0 := by
  letI := X.page_iCycles_isIso r hr pq br bn
  exact zero_of_epi_comp (((X.skeletalSpectralSequence).page r).iCycles pq)
    (((X.skeletalSpectralSequence).page r).iCycles_d pq pq')

/-- Every incoming native differential component is zero at a term satisfying the current/next bounds. -/
theorem page_d_incoming_eq_zero (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ)
    (br : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) r)
    (bn : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) (r + 1)) (pq' : ℤ × ℤ) :
    ((X.skeletalSpectralSequence).page r).d pq' pq = 0 := by
  letI := X.page_homologyπ_isIso r hr pq br bn
  have hz : ((X.skeletalSpectralSequence).page r).toCycles pq' pq = 0 :=
    zero_of_comp_mono (((X.skeletalSpectralSequence).page r).homologyπ pq)
      (((X.skeletalSpectralSequence).page r).toCycles_comp_homologyπ pq' pq)
  rw [← ((X.skeletalSpectralSequence).page r).toCycles_i pq' pq, hz, zero_comp]

end CategoryTheory.Abelian.SpectralObject
