/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.CWComplex.Classical.Subcomplex

/-!
# A classical CW complex relative to a subcomplex

Enlarge the base of a classical relative CW complex to one of its subcomplexes. The
ambient carrier, its topology, and the characteristic maps of the remaining cells stay
unchanged. This is not a construction on the complement space or on the quotient space.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Chapter 0,
  p. 7, Appendix, p. 520 (subcomplexes), and §4.1, proof of Lemma 4.6, p. 347
  (skeleta relative to a subcomplex). Page numbers here are those of that edition.
-/

public noncomputable section

open Set Metric

namespace Topology.RelCWComplex.Subcomplex

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C D : Set X} [K : RelCWComplex C D]

/-- **Taking a CW complex relative to a subcomplex.** Let $C$ be a classical relative CW
complex in a Hausdorff space, with base $D$, and let $A$ be a subcomplex. On the same space
$C$ there is a relative CW structure with base $A$: in each dimension its cells are precisely
the original cells not in $A$, with unchanged characteristic maps. No new cell represents
$A$ itself.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Chapter 0, p. 7, for CW pairs, and §4.1, proof of Lemma 4.6, p. 347, for
using the cells outside the subcomplex. Here the original complex may already have a base. -/
@[expose, instance_reducible] def relativeTo (A : Subcomplex C) : RelCWComplex C (A : Set X) where
  cell n := {i : cell C n // i ∉ A.I n}
  map n i := map (C := C) n i.val
  source_eq n i := source_eq (C := C) n i.val
  continuousOn n i := continuousOn (C := C) n i.val
  continuousOn_symm n i := continuousOn_symm (C := C) n i.val
  pairwiseDisjoint' := by
    intro ⟨n, i⟩ _ ⟨m, j⟩ _ hne
    exact disjoint_openCell_of_ne ((Function.injective_id.sigma_map
      (fun _ ↦ Subtype.val_injective)).ne hne)
  disjointBase' n i := A.disjoint_openCell_subcomplex_of_notMem i.property
  mapsTo := by
    classical
    intro n i
    obtain ⟨J, hJ⟩ := cellFrontier_subset_base_union_finite_closedCell n i.val
    use fun m ↦ Finset.preimage (J m) Subtype.val Subtype.val_injective.injOn
    rw [mapsTo_iff_image_subset]
    intro x hx; rcases hJ hx with hd | h
    · exact Or.inl (A.base_subset hd)
    · simp only [mem_union, mem_iUnion, exists_prop] at h ⊢
      obtain ⟨m, hm, j, hj, hxj⟩ := h
      by_cases ha : j ∈ A.I m
      · exact Or.inl (A.closedCell_subset_of_mem ha hxj)
      · exact Or.inr ⟨m, hm, ⟨j, ha⟩, Finset.mem_preimage.mpr hj, hxj⟩
  closed' T hT h := by
    apply (RelCWComplex.closed C T hT).mpr; constructor
    · intro n i
      by_cases hi : i ∈ A.I n
      · have e : T ∩ closedCell n i = (T ∩ (A : Set X)) ∩ closedCell n i :=
          Set.ext fun _ ↦ ⟨fun hx ↦ ⟨⟨hx.1, A.closedCell_subset_of_mem hi hx.2⟩, hx.2⟩,
            fun hx ↦ ⟨hx.1.1, hx.2⟩⟩
        rw [e]; exact h.2.inter isClosed_closedCell
      · exact h.1 n ⟨i, hi⟩
    · have e : T ∩ D = (T ∩ (A : Set X)) ∩ D := Set.ext fun _ ↦
        ⟨fun hx ↦ ⟨⟨hx.1, A.base_subset hx.2⟩, hx.2⟩, fun hx ↦ ⟨hx.1.1, hx.2⟩⟩
      rw [e]; exact h.2.inter (isClosedBase C)
  isClosedBase := A.closed
  union' := by
    refine subset_antisymm (union_subset A.subset_complex ?_) ?_
    · apply iUnion₂_subset; intro n i; exact closedCell_subset_complex n i.val
    intro x hx
    rw [← RelCWComplex.union (C := C)] at hx
    rcases hx with hd | h
    · exact Or.inl (A.base_subset hd)
    · obtain ⟨n, hn⟩ := mem_iUnion.mp h; obtain ⟨i, hi⟩ := mem_iUnion.mp hn
      by_cases hA : i ∈ A.I n
      · exact Or.inl (A.closedCell_subset_of_mem hA hi)
      · exact Or.inr (mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨⟨i, hA⟩, hi⟩⟩)

-- Keep both structures explicit: their ambient set is the same, but their bases differ.
@[simp] theorem relativeTo_map (A : Subcomplex C) (n : ℕ) (i : {j : cell C n // j ∉ A.I n}) :
    (A.relativeTo).map n i = K.map n i.val := rfl

/-- **Skeleta after enlarging the base of a CW complex.** For a subcomplex $A$ of a relative
CW complex $C$ in a Hausdorff space, the skeleton of $C$ relative to $A$ contains all of $A$
and all cells of the original skeleton. With stages indexed by a cutoff $n$, its carrier is
$A\cup C^{<n}$. This includes the zero stage and the union over all dimensions.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, proof of Lemma 4.6, p. 347, for the filtration by unions of the
subcomplex and the successive skeleta. Here the original complex may be relative. -/
theorem relativeTo_skeletonLT (A : Subcomplex C) (n : ℕ∞) :
    (@skeletonLT X _ _ C A A.relativeTo n : Set X) = (A : Set X) ∪ skeletonLT C n := by
  rw [@coe_skeletonLT X _ _ C A A.relativeTo, coe_skeletonLT]
  ext x; constructor
  · rintro (ha | h)
    · exact Or.inl ha
    · obtain ⟨m, hm, i, hx⟩ := by simpa only [mem_iUnion, exists_prop] using h
      exact Or.inr (Or.inr (mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨hm, mem_iUnion.mpr ⟨i.val, hx⟩⟩⟩))
  · rintro (ha | hd | h)
    · exact Or.inl ha
    · exact Or.inl (A.base_subset hd)
    · simp only [mem_union, mem_iUnion, exists_prop] at h ⊢
      obtain ⟨m, hm, i, hx⟩ := h
      by_cases hi : i ∈ A.I m
      · exact Or.inl (A.closedCell_subset_of_mem hi hx)
      · exact Or.inr ⟨m, hm, ⟨i, hi⟩, hx⟩

-- Subcomplexes for the new structure must be distinguished from those for the given one.
abbrev OverBase (A : Subcomplex C) := @RelCWComplex.Subcomplex X _ C A A.relativeTo

private def forgetBase (A : Subcomplex C) (B : OverBase A) : Subcomplex C where
  carrier := (B : Set X)
  I n := {j | j ∈ A.I n ∨ ∃ h : j ∉ A.I n,
    (⟨j, h⟩ : {k : cell C n // k ∉ A.I n}) ∈ @Subcomplex.I X _ C A A.relativeTo B n}
  closed' := (@Subcomplex.closed X _ C A A.relativeTo B)
  union' := by
    ext x; constructor
    · rintro (hd | hx)
      · exact (@Subcomplex.base_subset X _ C A A.relativeTo B) (A.base_subset hd)
      · obtain ⟨n, hn⟩ := mem_iUnion.mp hx
        obtain ⟨⟨j, hj⟩, hxj⟩ := mem_iUnion.mp hn
        rcases hj with h | ⟨h, hj⟩
        · exact (@Subcomplex.base_subset X _ C A A.relativeTo B) (A.openCell_subset_of_mem h hxj)
        · exact (@Subcomplex.openCell_subset_of_mem X _ C A _ A.relativeTo B) hj hxj
    · intro hx; rw [← (@Subcomplex.union X _ C A A.relativeTo B)] at hx; rcases hx with ha | hb
      · rw [← A.union] at ha; rcases ha with hd | ha
        · exact Or.inl hd
        · obtain ⟨n, hn⟩ := mem_iUnion.mp ha; obtain ⟨j, hj⟩ := mem_iUnion.mp hn
          exact Or.inr (mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨⟨j.val, Or.inl j.2⟩, hj⟩⟩)
      · obtain ⟨n, hn⟩ := mem_iUnion.mp hb; obtain ⟨j, hj⟩ := mem_iUnion.mp hn
        exact Or.inr (mem_iUnion.mpr ⟨n,
          mem_iUnion.mpr ⟨⟨j.val.val, Or.inr ⟨j.val.2, j.2⟩⟩, hj⟩⟩)

private def restrictBase (A E : Subcomplex C) (h : A ≤ E) : OverBase A :=
  @Subcomplex.mk X _ C A A.relativeTo E (fun n ↦ {j | j.val ∈ E.I n}) E.closed (by
    ext x; constructor
    · rintro (ha | hx)
      · exact h ha
      · obtain ⟨n, hn⟩ := mem_iUnion.mp hx; obtain ⟨j, hj⟩ := mem_iUnion.mp hn
        exact E.openCell_subset_of_mem j.2 hj
    · intro hx; rw [← E.union] at hx; rcases hx with hd | hx
      · exact Or.inl (A.base_subset hd)
      · obtain ⟨n, hn⟩ := mem_iUnion.mp hx; obtain ⟨j, hj⟩ := mem_iUnion.mp hn
        by_cases ha : j.val ∈ A.I n
        · exact Or.inl (A.openCell_subset_of_mem ha hj)
        · exact Or.inr (mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨⟨⟨j.val, ha⟩, j.2⟩, hj⟩⟩))

/-- **Subcomplexes containing an enlarged base.** Suppose $A$ is a subcomplex of a relative
CW complex $C$ in a Hausdorff space. The subcomplexes of $C$ containing $A$, ordered by
inclusion, correspond in both directions to the subcomplexes for the relative structure
with base $A$. In each direction the underlying subset is unchanged.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Chapter 0, p. 7 and Appendix, p. 520, for the closed-union-of-cells
description of subcomplexes. The order correspondence for a change of base is deduced here. -/
def relativeTo_orderIso (A : Subcomplex C) : Set.Ici A ≃o OverBase A where
  toFun E := restrictBase A E.val E.2
  invFun B := ⟨forgetBase A B, (@Subcomplex.base_subset X _ C A A.relativeTo B)⟩
  left_inv _ := Subtype.ext (SetLike.coe_injective rfl)
  right_inv _ := SetLike.coe_injective rfl
  map_rel_iff' := Iff.rfl

@[simp] theorem relativeTo_orderIso_carrier (A : Subcomplex C) (E : Set.Ici A) :
    (A.relativeTo_orderIso E : Set X) = E.val := by rfl

@[simp] theorem relativeTo_orderIso_symm_carrier (A : Subcomplex C) (B : OverBase A) :
    (A.relativeTo_orderIso.symm B).val.carrier = (B : Set X) := by rfl

-- The forward correspondence retains exactly the old labels which were not absorbed by A.
@[simp] theorem mem_relativeTo_orderIso (A : Subcomplex C) (E : Set.Ici A)
    (n : ℕ) (j : {k : cell C n // k ∉ A.I n}) :
    j ∈ @Subcomplex.I X _ C A A.relativeTo (A.relativeTo_orderIso E) n ↔ j.val ∈ E.val.I n := by rfl

-- A dimension cutoff can be tested on the old skeleton without inspecting individual cells.
theorem relativeTo_noCellsBelow_iff (A : Subcomplex C) (n : ℕ∞) :
    (∀ m : ℕ, (m : ℕ∞) < n → IsEmpty (A.relativeTo.cell m)) ↔
      (skeletonLT C n : Set X) ⊆ A := by
  constructor
  · intro h x hx; rcases mem_skeletonLT_iff.mp hx with hd | ⟨m, hm, i, hi⟩
    · exact A.base_subset hd
    · by_cases ha : i ∈ A.I m
      · exact A.openCell_subset_of_mem ha hi
      · exact ((h m hm).false ⟨i, ha⟩).elim
  · intro h m hm; refine ⟨fun i ↦ ?_⟩
    have hi := map_zero_mem_openCell m i.val
    exact (A.disjoint_openCell_subcomplex_of_notMem i.2).notMem_of_mem_left hi
      (h (mem_skeletonLT_iff.mpr (Or.inr ⟨m, hm, i.val, hi⟩)))

end Topology.RelCWComplex.Subcomplex
