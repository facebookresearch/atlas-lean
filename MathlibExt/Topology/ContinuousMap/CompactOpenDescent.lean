/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Compact-open descent along quotient maps

## References

* O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
  §25x, problem 25.Tx, p. 137.
-/

public noncomputable section

open Function Set Topology Filter TopologicalSpace
open scoped Topology

namespace ContinuousMap.CompactOpenDescent

variable {E X Y : Type*} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y]

/-- **Compact lifts give a compact-open embedding by precomposition.**
Suppose every compact subset of the range space is the exact image of some compact
subset of the source of a continuous map. Pulling back maps to any target then embeds
their compact-open mapping space. No separation or quotient hypothesis is needed.

Source: Posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
25.Tx, p. 137, for a closed partition of a compact Hausdorff space.
The compact-lifting criterion is derived here. -/
theorem isEmbedding_precomp (q : C(E, X))
    (liftK : ∀ K : Set X, IsCompact K → ∃ L : Set E, IsCompact L ∧ q '' L = K) :
    IsEmbedding (fun f : C(X, Y) => f.comp q) := by
  have surj : Surjective q := by
    intro x; obtain ⟨L, _, h⟩ := liftK {x} isCompact_singleton
    exact (show x ∈ q '' L by rw [h]; rfl).elim fun e he => ⟨e, he.2⟩
  constructor
  · constructor; apply le_antisymm (continuous_precomp q).le_induced
    apply le_generateFrom; rintro _ ⟨K, hK, U, hU, rfl⟩
    obtain ⟨L, hL, rfl⟩ := liftK K hK
    apply isOpen_induced_iff.mpr; refine ⟨{g : C(E, Y) | MapsTo g L U},
      isOpen_setOfPred_mapsTo hL hU, ?_⟩
    ext f; exact (mapsTo_image_iff (f := (f : X → Y)) (g := (q : E → X))).symm
  · intro f g h; ext x; obtain ⟨e, rfl⟩ := surj x; exact DFunLike.congr_fun h e

/-- **Sierpiński-valued precomposition detects compact lifts over a Hausdorff space.**
For a continuous map into a Hausdorff space, compact subsets lift as exact images if
and only if precomposition induces the compact-open topology for just the Sierpiński
target. In particular surjectivity need not be assumed in the test.

Source: Posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
25.Tx, p. 137, for the compact Hausdorff closed-partition question. The converse test
using the Sierpiński space is derived here. -/
theorem compact_lifts_iff_sierpinski [T2Space X] (q : C(E, X)) :
    (∀ K : Set X, IsCompact K → ∃ L : Set E, IsCompact L ∧ q '' L = K) ↔
      IsInducing (fun f : C(X, Prop) => f.comp q) := by
  classical
  refine ⟨fun h => (isEmbedding_precomp q h).isInducing, ?_⟩
  intro hi K hK
  let c := const X True
  have N : {g : C(X, Prop) | MapsTo g K {True}} ∈ 𝓝 c :=
    (isOpen_setOfPred_mapsTo hK isOpen_singleton_true).mem_nhds fun _ _ => rfl
  rw [hi.nhds_eq_comap c] at N
  obtain ⟨B, hB, sub⟩ := N
  obtain ⟨S, fin, ok, hb⟩ := ContinuousMap.mem_nhds_iff.mp hB
  let L : Set E := ⋃ p ∈ S, p.1
  have hL : IsCompact L := fin.isCompact_biUnion fun p hp => (ok _ _ hp).1
  have cover : K ⊆ q '' L := by
    intro x hx; by_contra miss
    let detect : C(X, Prop) := ⟨fun z => z ≠ x, continuous_Prop.mpr isOpen_compl_singleton⟩
    have mem : detect.comp q ∈ B := by
      apply hb; intro A U hp a ha
      have eq : detect (q a) = True := eq_true (fun e => miss ⟨a, mem_biUnion hp ha, e⟩)
      exact eq ▸ (ok _ _ hp).2.2 ha
    have bad := sub mem hx
    have he : detect x = True := bad
    exact (of_eq_true he) rfl
  refine ⟨L ∩ q ⁻¹' K, hL.inter_right (hK.isClosed.preimage q.continuous), ?_⟩
  rw [image_inter_preimage, inter_eq_right.mpr cover]

/-- **Descent through a compact-covering quotient is a homeomorphism of mapping spaces.**
Maps out of the quotient correspond homeomorphically to the subspace of continuous maps
upstairs that agree on every fiber. The topology on the subspace is inherited from the
ordinary compact-open topology, and the inverse is quotient descent.

Source: Posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
25.Tx, p. 137, for the embedding question in the compact Hausdorff case. The image and
homeomorphism for compact-covering quotient maps are derived here. -/
def quotientHomeomorph (q : C(E, X)) (hq : IsQuotientMap q)
    (liftK : ∀ K : Set X, IsCompact K → ∃ L : Set E, IsCompact L ∧ q '' L = K) :
    C(X, Y) ≃ₜ {g : C(E, Y) // FactorsThrough g q} :=
  hq.liftEquiv.symm.toHomeomorphOfIsInducing (by
    have hv : IsInducing (@Subtype.val _ (fun g : C(E, Y) => FactorsThrough g q)) :=
      IsInducing.subtypeVal (t := {g : C(E, Y) | FactorsThrough g q})
    apply hv.of_comp_iff.mp
    exact (isEmbedding_precomp (Y := Y) q liftK).isInducing)

@[simp] theorem quotientHomeomorph_apply (q : C(E, X)) (hq : IsQuotientMap q) (liftK)
    (f : C(X, Y)) : (quotientHomeomorph q hq liftK f).val = f.comp q := by rfl

@[simp] theorem quotientHomeomorph_symm_apply (q : C(E, X)) (hq : IsQuotientMap q) (liftK)
    (g : {g : C(E, Y) // FactorsThrough g q}) (a : E) :
    (quotientHomeomorph q hq liftK).symm g (q a) = g.val a := by
  let e := quotientHomeomorph (Y := Y) q hq liftK
  exact (congrArg (fun v : {g : C(E, Y) // FactorsThrough g q} => v.val a) (e.apply_symm_apply g))

/-- **A closed quotient of a compact space embeds its compact-open mapping space.**
Precomposition by a surjective closed continuous map out of a compact space with closed
points embeds the mapping space out of the quotient, for every value space.

Source: Posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
25.Tx, p. 137, for a closed partition of a compact Hausdorff space. The weaker
closed-point hypothesis and formulation by the projection are derived here. -/
theorem isEmbedding_closed_quotient [CompactSpace E] [T1Space E] (q : C(E, X))
    (hs : Surjective q) (hc : IsClosedMap q) : IsEmbedding (fun f : C(X, Y) => f.comp q) := by
  have proper : IsProperMap q := isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨q.continuous, hc, fun x => by
      obtain ⟨e, rfl⟩ := hs x
      have one : IsClosed ({q e} : Set X) := by simpa using hc {e} isClosed_singleton
      exact (one.preimage q.continuous).isCompact⟩
  exact isEmbedding_precomp q fun K hK =>
    ⟨q ⁻¹' K, proper.isCompact_preimage hK, image_preimage_eq _ hs⟩

/-- **A closed partition embeds maps from its quotient by precomposition.**
Let an equivalence relation partition a compact space whose points are closed. If the
saturation of every closed set is closed, the projection embeds the compact-open space
of maps from the quotient into the compact-open space of maps from the original space.

Source: Posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
25.Tx and footnote 2, p. 137, for a compact Hausdorff space. The version for a compact space
whose points are closed is derived here. -/
theorem isEmbedding_partition [CompactSpace E] [T1Space E] (r : Setoid E)
    (sat : ∀ F : Set E, IsClosed F → IsClosed (Quotient.mk r ⁻¹' (Quotient.mk r '' F))) :
    IsEmbedding (fun f : C(Quotient r, Y) => f.comp ⟨Quotient.mk r, continuous_quotient_mk'⟩) :=
  isEmbedding_closed_quotient _ Quotient.mk_surjective fun F hF =>
    isQuotientMap_quotient_mk'.isCoinducing.isClosed_preimage.mp (sat F hF)

end ContinuousMap.CompactOpenDescent
