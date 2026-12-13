/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-! # Preserving a fiber bound on a neighborhood of a compact set -/

public section

open Set Filter Topology

namespace CompactFiberBound

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {K : Set X} {f : X → Y}

/-- **A source and a target neighborhood control nearby fiber sizes.**
Let $K$ be compact, $Y$ Hausdorff, and $f:X\to Y$ continuous at each point of $K$.
Fix $y\in Y$. Suppose each point of $K$ over $y$ has a neighborhood on which $f$ is injective.
There are open neighborhoods $U$ of $K$ and $V$ of $y$ such that, for every $z\in V$, the
number of points of $U$ over $z$ is at most the number of points of $K$ over $y$.

Source: The injectivity case for a continuous map is posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§17, Problem 17.28, p. 96. The bound based on the fiber at one target point is derived here. -/
theorem local_bound (hk : IsCompact K) (hf : ∀ x ∈ K, ContinuousAt f x) (y : Y)
    (hl : ∀ x ∈ K ∩ f ⁻¹' {y}, ∃ U, IsOpen U ∧ x ∈ U ∧ InjOn f U) :
    ∃ U V, IsOpen U ∧ K ⊆ U ∧ IsOpen V ∧ y ∈ V ∧
      ∀ z ∈ V, (U ∩ f ⁻¹' {z}).encard ≤ (K ∩ f ⁻¹' {y}).encard := by
  classical
  let F := K ∩ f ⁻¹' {y}
  choose O ho ha hi using fun x : F ↦ hl x x.property
  let A := ⋃ x : F, O x
  have hA : IsOpen A := isOpen_iUnion ho
  have hC : IsCompact (f '' (K \ A)) :=
    (hk.inter_right hA.isClosed_compl).image_of_continuousOn
      (fun x hx ↦ (hf x hx.1).continuousWithinAt)
  have miss : y ∉ f '' (K \ A) := by
    rintro ⟨x, ⟨hx, hn⟩, he⟩
    exact hn (mem_iUnion.mpr ⟨⟨x, hx, he⟩, ha _⟩)
  obtain ⟨W, V, hw, hv, sub, hy, dis⟩ := hC.separation_of_notMem miss
  -- A source point over V must lie in a patch labeled by an old point over y.
  let U := A ∪ interior (f ⁻¹' W)
  refine ⟨U, V, hA.union isOpen_interior, ?_, hv, hy, ?_⟩
  · intro x hx
    by_cases h : x ∈ A
    · exact Or.inl h
    · exact Or.inr (mem_interior_iff_mem_nhds.mpr
        ((hf x hx).preimage_mem_nhds (hw.mem_nhds (sub ⟨x, ⟨hx, h⟩, rfl⟩))))
  · intro z hz
    have assign (x : ↥(U ∩ f ⁻¹' {z})) : ∃ a : F, x.val ∈ O a := by
      apply mem_iUnion.mp
      rcases x.property.1 with h | h
      · exact h
      · have hw' : x.val ∈ f ⁻¹' W := interior_subset h
        exact (disjoint_left.mp dis hw' ((show f x.val = z from x.property.2).symm ▸ hz)).elim
    choose label hit using assign
    apply ENat.card_le_card_of_injective (f := label)
    intro x x' e
    exact Subtype.ext (hi (label x) (hit x) (e.symm ▸ hit x')
      ((show f x.val = z from x.property.2).trans (show f x'.val = z from x'.property.2).symm))

/-- **A prescribed fiber bound persists near a compact set.**
Let $K\subseteq X$ be compact, $Y$ Hausdorff, and $f:X\to Y$ continuous at each point of $K$.
Each point of $K$ has a neighborhood on which $f$ is injective. If no fiber meets $K$ in more
than $k$ points, for a given natural number $k$, there is an open neighborhood of $K$ that no
fiber meets in more than $k$ points.

Source: The case $k=1$ for a continuous map is posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§17, Problem 17.28, p. 96. The preservation of an arbitrary finite bound is derived here. -/
theorem exists_open_bound (hk : IsCompact K) (hf : ∀ x ∈ K, ContinuousAt f x)
    (hl : ∀ x ∈ K, ∃ U, IsOpen U ∧ x ∈ U ∧ InjOn f U) (k : ℕ)
    (bound : ∀ y, (K ∩ f ⁻¹' {y}).encard ≤ k) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ ∀ y, (U ∩ f ⁻¹' {y}).encard ≤ k := by
  classical
  choose U V hu sub hv hy hb using fun y ↦ local_bound hk hf y (fun x hx ↦ hl x hx.1)
  have img := hk.image_of_continuousOn (fun x hx ↦ (hf x hx).continuousWithinAt)
  obtain ⟨t, ht⟩ := img.elim_finite_subcover V hv fun y _ ↦ mem_iUnion.mpr ⟨y, hy y⟩
  let T := ⋃ y ∈ t, V y
  have hT : IsOpen T := isOpen_biUnion fun y _ ↦ hv y
  -- The last factor keeps values outside the chosen target cover from reappearing.
  let A := (⋂ y ∈ t, U y) ∩ interior (f ⁻¹' T)
  refine ⟨A, (isOpen_biInter_finset fun y _ ↦ hu y).inter isOpen_interior, ?_, ?_⟩
  · intro x hx
    exact ⟨mem_iInter₂.mpr fun y _ ↦ sub y hx, mem_interior_iff_mem_nhds.mpr
      ((hf x hx).preimage_mem_nhds (hT.mem_nhds (ht (mem_image_of_mem _ hx))))⟩
  · intro z
    by_cases hz : z ∈ T
    · obtain ⟨y, hyt, hzy⟩ := mem_iUnion₂.mp hz
      have hsub : A ⊆ U y := fun x hx ↦ mem_iInter₂.mp hx.1 y hyt
      exact (encard_mono (inter_subset_inter_left _ hsub)).trans ((hb y z hzy).trans (bound y))
    · have empty : A ∩ f ⁻¹' {z} = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦
        hz ((show f x = z from hx.2) ▸ (show x ∈ f ⁻¹' T from interior_subset hx.1.2))
      simp [empty]

end CompactFiberBound
