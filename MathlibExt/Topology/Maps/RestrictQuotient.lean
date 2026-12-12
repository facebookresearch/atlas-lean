/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Constructions
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Restricting a quotient map to a saturated subspace

A saturated subspace contains every fibre it meets. If it is open or closed, restricting a
quotient map to that subspace and its image preserves the quotient topology.

## References

* J. R. Munkres, *Topology*, 2nd edition, §22, Theorem 22.1(1); see the statement in the ETSU
  notes [*The Quotient Topology*](https://faculty.etsu.edu/gardnerr/5357/notes/Munkres-22.pdf),
  p. 8.
-/

public section

open Set Topology

namespace Topology.IsQuotientMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {q : X → Y}

/-- **Restricting a quotient map to an open or closed saturated set.** Let $q:X\to Y$ be a
quotient map. Suppose $A\subseteq X$ contains every fibre of $q$ that it meets, or equivalently
$A=q^{-1}(q(A))$. If $A$ is open in $X$ or closed in $X$, the restriction $A\to q(A)$ is a
quotient map for the subspace topologies on its domain and codomain.

Source: J. R. Munkres, *Topology*, 2nd edition, §22, Theorem 22.1(1), as stated on p. 8 of
[*The Quotient Topology*](https://faculty.etsu.edu/gardnerr/5357/notes/Munkres-22.pdf#page=8)
(ETSU notes). -/
theorem imageFactorization_of_saturated (hq : IsQuotientMap q) {A : Set X}
    (hA : A = q ⁻¹' (q '' A)) (h : IsOpen A ∨ IsClosed A) :
    IsQuotientMap (A.imageFactorization q) := by
  let B := q '' A
  have hp : IsQuotientMap (B.restrictPreimage q) := by
    rcases h with ho | hc
    · exact hq.restrictPreimage_isOpen (hq.isOpen_preimage.mp (hA ▸ ho))
    · have hB : IsClosed B := hq.isClosed_preimage.mp (hA ▸ hc)
      refine isQuotientMap_iff_isClosed.mpr ⟨hq.surjective.restrictPreimage _, fun s ↦
        ⟨fun hs ↦ hs.preimage hq.continuous.restrictPreimage, fun hs ↦ ?_⟩⟩
      apply hB.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mpr
      apply hq.isClosed_preimage.mp
      rw [← image_val_preimage_restrictPreimage]
      exact (hB.preimage hq.continuous).isClosedMap_subtype_val _ hs
  exact hp.comp (Homeomorph.setCongr hA).isQuotientMap

end Topology.IsQuotientMap
