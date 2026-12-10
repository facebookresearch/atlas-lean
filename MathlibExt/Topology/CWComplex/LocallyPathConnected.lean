/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.CWComplex.Classical.Basic
public import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Local path-connectedness of classical CW complexes

The characteristic disks, together with the base in the relative case, present the complex
as a quotient. Since the disks are locally path-connected, so is the complex when its base is
locally path-connected. For an absolute CW complex in a Hausdorff space this shows that
connectedness and path-connectedness coincide.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Appendix,
  Proposition A.2, p. 521 (closed sets tested on characteristic disks), and the paragraph
  following Proposition A.4, p. 522 (local path-connectedness and connectedness).
  Page numbers here are those of that edition.
-/

@[expose] public section

open Set Metric
namespace Topology

variable {X : Type*} [TopologicalSpace X] {C D : Set X}
local notation "Disk" n => Subtype (Membership.mem (closedBall (0 : Fin n → ℝ) 1))

namespace RelCWComplex

/-- **Evaluating characteristic disks and the base.** For a relative CW complex $C$ with base
$D$, the map from the disjoint union of $D$ and one closed disk for each cell to $C$ includes
$D$ and evaluates each disk by the characteristic map of its cell.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Appendix, Proposition A.2, p. 521 (the absolute characteristic disks). -/
def characteristicSum (C : Set X) {D : Set X} [RelCWComplex C D] :
    D ⊕ (Σ i : (Σ n, cell C n), Disk i.1) → C :=
  Sum.elim (Set.inclusion base_subset_complex) fun ⟨⟨n, j⟩, z⟩ ↦
    ⟨map n j z, closedCell_subset_complex n j ⟨z, z.2, rfl⟩⟩

/-- **The characteristic disks and base give a quotient presentation.** For a relative CW
complex in a Hausdorff space, the map from the disjoint union of the base and all characteristic
disks onto the complex is a quotient map for its subspace topology.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Appendix, Proposition A.2 and the reformulation of condition (iii), p. 521
(for absolute CW complexes). -/
theorem isQuotientMap_characteristicSum [T2Space X] (C : Set X) {D : Set X} [RelCWComplex C D] :
    IsQuotientMap (characteristicSum C) := by
  have hc : Continuous (characteristicSum C) := by
    apply continuous_sum_dom.mpr
    constructor
    · exact (continuous_subtype_val (p := (· ∈ D))).subtype_mk _
    apply continuous_sigma
    rintro ⟨n, j⟩
    exact (continuousOn n j).domRestrict.subtype_mk _
  refine ⟨.of_isClosed_preimage_iff_isClosed (fun s ↦ ⟨?_, fun hs ↦ hs.preimage hc⟩), ?_⟩
  · intro hs
    let A : Set X := Subtype.val '' s
    have hAC : A ⊆ C := fun _ ⟨z, _, hz⟩ ↦ hz ▸ z.2
    have cellClosed (n : ℕ) (j : cell C n) : IsClosed (A ∩ closedCell n j) := by
      let φ : (Disk n) → X := fun z ↦ map n j z
      have hφ : Continuous φ := (continuousOn n j).domRestrict
      let T : Set (Disk n) := (fun z ↦ characteristicSum C (.inr ⟨⟨n, j⟩, z⟩)) ⁻¹' s
      have hT : IsClosed T := isClosed_sigma_iff.mp (isClosed_sum_iff.mp hs).2 ⟨n, j⟩
      have heq : φ '' T = A ∩ closedCell n j := by
        ext x
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨⟨_, hz, rfl⟩, ⟨z, z.2, rfl⟩⟩
        · rintro ⟨⟨v, hv, rfl⟩, z, hz, he⟩
          refine ⟨⟨z, hz⟩, ?_, he⟩
          change characteristicSum C (.inr ⟨⟨n, j⟩, ⟨z, hz⟩⟩) ∈ s
          rwa [show characteristicSum C (.inr ⟨⟨n, j⟩, ⟨z, hz⟩⟩) = v from Subtype.ext he]
      exact heq ▸ (hT.isCompact.image hφ).isClosed
    have baseClosed : IsClosed (A ∩ D) := by
      let T : Set D := (fun z ↦ characteristicSum C (.inl z)) ⁻¹' s
      have hT : IsClosed T := (isClosed_sum_iff.mp hs).1
      have heq : Subtype.val '' T = A ∩ D := by
        ext x
        constructor
        · rintro ⟨z, hz, rfl⟩; exact ⟨⟨_, hz, rfl⟩, z.2⟩
        · rintro ⟨⟨v, hv, rfl⟩, hd⟩; exact ⟨⟨v.val, hd⟩, hv, rfl⟩
      exact heq ▸ (isClosedBase C).isClosedMap_subtype_val _ hT
    have hA := (closed C A hAC).mpr ⟨cellClosed, baseClosed⟩
    simpa [A] using hA.preimage (continuous_subtype_val (p := (· ∈ C)))
  · rintro ⟨x, hx⟩
    rw [← RelCWComplex.union (C := C)] at hx
    rcases hx with hd | hcell
    · exact ⟨.inl ⟨x, hd⟩, rfl⟩
    · simp only [mem_iUnion] at hcell
      obtain ⟨n, j, z, hz, he⟩ := hcell
      exact ⟨.inr ⟨⟨n, j⟩, ⟨z, hz⟩⟩, Subtype.ext he⟩

/-- **Local path-connectedness passes from the base to the relative CW complex.** If a relative
CW complex lies in a Hausdorff space and its base is locally path-connected, every point of the
complex has a neighbourhood basis of path-connected sets.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Appendix, following Proposition A.4, p. 522 (the absolute case). -/
theorem locallyPathConnectedSpace [T2Space X] (C : Set X) {D : Set X} [RelCWComplex C D]
    [LocallyPathConnectedSpace D] : LocallyPathConnectedSpace C := by
  let (i : Σ n, cell C n) : LocallyPathConnectedSpace (Disk i.1) :=
    (convex_closedBall (0 : Fin i.1 → ℝ) 1).locallyPathConnectedSpace
  exact (isQuotientMap_characteristicSum C).locallyPathConnectedSpace

end RelCWComplex

/-- **A classical CW complex in a Hausdorff space is locally path-connected.** Each point has
a neighbourhood basis of path-connected sets in the complex's subspace topology.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Appendix, following Proposition A.4, p. 522. -/
instance CWComplex.locallyPathConnectedSpace [T2Space X] (C : Set X) [CWComplex C] :
    LocallyPathConnectedSpace C := RelCWComplex.locallyPathConnectedSpace C

/-- **Connectedness and path-connectedness of a classical CW complex in a Hausdorff space.**
The complex is connected if and only if it is path-connected, with both properties understood
to require nonemptiness.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Appendix, following Proposition A.4, p. 522. -/
theorem CWComplex.isConnected_iff_isPathConnected [T2Space X] (C : Set X) [CWComplex C] :
    IsConnected C ↔ IsPathConnected C := by
  rw [isConnected_iff_connectedSpace, isPathConnected_iff_pathConnectedSpace,
    pathConnectedSpace_iff_connectedSpace]

end Topology
