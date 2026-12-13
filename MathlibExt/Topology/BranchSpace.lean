/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic

/-! # Subspaces of almost-disjoint branch spaces -/

public noncomputable section

open Set Topology TopologicalSpace

namespace BranchSpace

variable {D I : Type*}

local notation "L" => Sum.inl (α := D) (β := I)
local notation "R" => Sum.inr (α := D) (β := I)

/-- **The topology of an almost-disjoint branch space.**

Take disjoint copies of a set $D$ and a set of labels $I$. To each $i\in I$ assign a subset
$A_i\subseteq D$. The points of $D$ are isolated. A set is open exactly when for each label it
contains, it contains all but finitely many points of that label's branch. The topology is
defined even when the branches are finite, fail to cover $D$, or have infinite intersections.

Source: Classical Isbell–Mrówka construction.
V. de Oliveira Rodrigues, V. dos Santos Ronchim and P. Szeptycki,
[*Special sets of reals and weak forms of normality on Isbell–Mrówka spaces*](https://arxiv.org/pdf/2112.09830v1),
§1, p. 1, gives the topology for an almost-disjoint family on a countably infinite core. The
same formula is used here without those restrictions. -/
@[expose, instance_reducible]
def topology (A : I → Set D) : TopologicalSpace (D ⊕ I) where
  IsOpen U := ∀ i, R i ∈ U → (A i \ (L ⁻¹' U)).Finite
  isOpen_univ := by simp
  isOpen_inter U V hu hv i hi := ((hu i hi.1).union (hv i hi.2)).subset (by grind)
  isOpen_sUnion C hC i hi := by
    obtain ⟨U, hu, hi⟩ := hi
    exact (hC _ hu i hi).subset (by grind)

private def block (i : I) (B : Set D) : Set (D ⊕ I) := insert (R i) (L '' B)

@[local simp] private lemma l_block (d : D) (i : I) (B : Set D) : L d ∈ block i B ↔ d ∈ B := by
  simp [block]

@[local simp] private lemma r_block (i j : I) (B : Set D) : R j ∈ block i B ↔ j = i := by
  simp [block]

private lemma open_l (A : I → Set D) (B : Set D) : IsOpen[topology A] (L '' B) := by
  intro i hi; simp at hi

private lemma open_block (A : I → Set D) (i : I) {B : Set D} (hb : (A i \ B).Finite) :
    IsOpen[topology A] (block i B) := by
  intro j hj; obtain rfl := (r_block ..).mp hj
  exact hb.subset (fun x hx ↦ ⟨hx.1, fun h ↦ hx.2 ((l_block ..).mpr h)⟩)

private lemma compact_block (A : I → Set D) (i : I) (B : Set D) (hB : B ⊆ A i) :
    let _ := topology A; IsCompact (block i B) := by
  let := topology A
  apply isCompact_of_finite_subcover
  intro κ U hU hc
  obtain ⟨k, hk⟩ := mem_iUnion.mp (hc (mem_insert _ _))
  have hf : (B \ L ⁻¹' U k).Finite := (hU k i hk).subset (sdiff_subset_sdiff_left hB)
  obtain ⟨t, ht⟩ := (hf.image L).isCompact.elim_finite_subcover U hU
    (fun _ ⟨x, hx, he⟩ ↦ he ▸ hc (mem_insert_of_mem _ ⟨x, hx.1, rfl⟩))
  classical
  refine ⟨insert k t, ?_⟩
  rintro z (rfl | ⟨x, hx, rfl⟩)
  · exact mem_iUnion₂.mpr ⟨k, Finset.mem_insert_self .., hk⟩
  · by_cases hm : L x ∈ U k
    · exact mem_iUnion₂.mpr ⟨k, Finset.mem_insert_self .., hm⟩
    · obtain ⟨j, hj, h⟩ := mem_iUnion₂.mp (ht ⟨x, ⟨hx, hm⟩, rfl⟩)
      exact mem_iUnion₂.mpr ⟨j, Finset.mem_insert_of_mem hj, h⟩

private def star (A : I → Set D) : D ⊕ I → Set (D ⊕ I) :=
  Sum.elim (fun d ↦ {L d}) (fun i ↦ block i (A i))

private lemma star_nhds (A : I → Set D) (z : D ⊕ I) : let _ := topology A; star A z ∈ 𝓝 z := by
  let := topology A
  cases z with
  | inl d =>
    have ho := open_l A {d}; rw [image_singleton] at ho
    exact ho.mem_nhds (mem_singleton _)
  | inr i => exact (open_block A i (by simp)).mem_nhds (mem_insert _ _)

private lemma required {A : I → Set D} {S T : Set (D ⊕ I)} (ht : T ⊆ S)
    (hc : S ⊆ ⋃ z ∈ T, star A z) : (R ⁻¹' S) ⊆ R ⁻¹' T ∧
    (L ⁻¹' S \ ⋃ i ∈ R ⁻¹' S, A i) ⊆ L ⁻¹' T := by
  constructor
  · intro i hi
    obtain ⟨z, hz, he⟩ := mem_iUnion₂.mp (hc hi)
    cases z with
    | inl d => exact (Sum.inr_ne_inl (show R i = L d from he)).elim
    | inr j => exact ((r_block ..).mp he).symm ▸ hz
  · rintro d ⟨hd, hn⟩
    obtain ⟨z, hz, he⟩ := mem_iUnion₂.mp (hc hd)
    cases z with
    | inl e => exact (Sum.inl.inj (show L d = L e from he)).symm ▸ hz
    | inr i => exact (hn (mem_iUnion₂.mpr ⟨i, ht hz, (l_block ..).mp he⟩)).elim

private lemma decompose (A : I → Set D) (S : Set (D ⊕ I)) :
    S = L '' ((L ⁻¹' S) \ ⋃ i ∈ R ⁻¹' S, A i) ∪ ⋃ i ∈ R ⁻¹' S, block i (A i ∩ L ⁻¹' S) := by
  ext z; cases z <;> simp [block]; grind

/-- **Compact subsets of a branch space.**

For branches $A_i\subseteq D$, isolate the points of $D$ and give label $i$ the neighborhoods
containing all but finitely many points of $A_i$. Consider a subspace with core points $B$ and
labels $J$. It is compact exactly when $J$ is finite and only finitely many points of $B$ lie
outside the union of the branches of $J$. No covering or almost-disjointness assumption is needed.

Source: Derived here for the branch construction described by
V. de Oliveira Rodrigues, V. dos Santos Ronchim and P. Szeptycki,
[*Special sets of reals and weak forms of normality on Isbell–Mrówka spaces*](https://arxiv.org/pdf/2112.09830v1),
§1, p. 1, in the classical countable-core, almost-disjoint case. -/
theorem compact_iff (A : I → Set D) (S : Set (D ⊕ I)) : let _ := topology A
    IsCompact S ↔ (R ⁻¹' S).Finite ∧ (L ⁻¹' S \ ⋃ i ∈ R ⁻¹' S, A i).Finite := by
  let := topology A
  constructor
  · intro hs
    obtain ⟨T, ht, hc⟩ := hs.elim_nhds_subcover (star A) (fun z _ ↦ star_nhds A z)
    obtain ⟨hi, hd⟩ := required (A := A) (S := S) (T := (T : Set _)) (fun _ h ↦ ht _ h) hc
    exact ⟨(T.finite_toSet.preimage (Sum.inr_injective (α := D) (β := I)).injOn).subset hi,
      (T.finite_toSet.preimage (Sum.inl_injective (α := D) (β := I)).injOn).subset hd⟩
  · rintro ⟨hj, hd⟩; rw [decompose A S]
    exact (hd.image L).isCompact.union (hj.isCompact_biUnion fun i _ ↦
      compact_block A i _ inter_subset_left)

/-- **Lindelöf subspaces of a branch space.**

Isolate the core points $D$ and give label $i$ neighborhoods containing all but finitely many
points of its branch $A_i$. A subspace with core points $B$ and labels $J$ is Lindelöf if and
only if both $J$ and the points of $B$ outside all branches indexed by $J$ are countable. The
branches may overlap or leave points uncovered.

Source: Derived here for the branch construction described by
V. de Oliveira Rodrigues, V. dos Santos Ronchim and P. Szeptycki,
[*Special sets of reals and weak forms of normality on Isbell–Mrówka spaces*](https://arxiv.org/pdf/2112.09830v1),
§1, p. 1, in the classical countable-core, almost-disjoint case. -/
theorem lindelof_iff (A : I → Set D) (S : Set (D ⊕ I)) : let _ := topology A
    IsLindelof S ↔ (R ⁻¹' S).Countable ∧ (L ⁻¹' S \ ⋃ i ∈ R ⁻¹' S, A i).Countable := by
  let := topology A
  constructor
  · intro hs
    obtain ⟨T, hT, ht, hc⟩ := hs.elim_nhds_subcover (star A) (fun z _ ↦ star_nhds A z)
    obtain ⟨hi, hd⟩ := required (A := A) (S := S) (T := T) (fun _ h ↦ ht _ h) hc
    exact ⟨(hT.preimage (Sum.inr_injective (α := D) (β := I))).mono hi,
      (hT.preimage (Sum.inl_injective (α := D) (β := I))).mono hd⟩
  · rintro ⟨hj, hd⟩; rw [decompose A S]
    exact (hd.image L).isLindelof.union (hj.isLindelof_biUnion fun i _ ↦
      (compact_block A i _ inter_subset_left).isLindelof)

private lemma inl_closure (A : I → Set D) (T : Set (D ⊕ I)) (d : D) :
    let _ := topology A; L d ∈ closure T ↔ L d ∈ T := by
  let := topology A
  constructor
  · intro h
    have ho := open_l A {d}; rw [image_singleton] at ho
    obtain ⟨_, he, ht⟩ := mem_closure_iff.mp h _ ho (mem_singleton _)
    exact (show _ = L d from he) ▸ ht
  · exact fun hm ↦ subset_closure hm

private lemma at_label (A : I → Set D) (T : Set (D ⊕ I)) (i : I) :
    let _ := topology A; R i ∈ closure T ↔ R i ∈ T ∨ (A i ∩ L ⁻¹' T).Infinite := by
  let := topology A
  constructor
  · intro h; by_cases hi : R i ∈ T
    · exact .inl hi
    right; intro hf
    have ho := open_block A i (B := A i \ L ⁻¹' T)
      (hf.subset (by grind))
    obtain ⟨z, hz, ht⟩ := mem_closure_iff.mp h _ ho (mem_insert _ _)
    rcases hz with rfl | ⟨d, hd, rfl⟩
    · exact hi ht
    · exact hd.2 ht
  · rintro (h | h)
    · exact subset_closure h
    · apply mem_closure_iff.mpr
      intro U ho hu
      have small := ho i hu
      by_contra hn
      apply h
      apply small.subset
      intro x hx; refine ⟨hx.1, fun hxu ↦ ?_⟩
      exact hn ⟨L x, hxu, hx.2⟩

/-- **Separable subspaces of a branch space.**

In the branch space with isolated core $D$, each label $i$ has a neighborhood base consisting
of itself and cofinite subsets of its branch $A_i$. A subspace with core $B$ and labels $J$ is
separable in its own topology exactly when $B$ is countable and only countably many labels in
$J$ have finite intersection $A_i\cap B$. No restriction on intersections between branches is
needed.

Source: Derived here for the classical Isbell–Mrówka construction in
V. de Oliveira Rodrigues, V. dos Santos Ronchim and P. Szeptycki,
[*Special sets of reals and weak forms of normality on Isbell–Mrówka spaces*](https://arxiv.org/pdf/2112.09830v1),
§1, p. 1. An example of the phenomenon is requested in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§16, Problem 16.5, p. 88, which asks only for an example of nonhereditary separability. -/
theorem separable_iff (A : I → Set D) (S : Set (D ⊕ I)) : let _ := topology A
    SeparableSpace S ↔ (L ⁻¹' S).Countable ∧ {i | R i ∈ S ∧ (A i ∩ L ⁻¹' S).Finite}.Countable := by
  let := topology A
  constructor
  · intro h; obtain ⟨T, ht, hts, hd⟩ := exists_countable_dense_subset S
    constructor
    · exact (ht.preimage (Sum.inl_injective (α := D) (β := I))).mono fun d hm ↦
        (inl_closure A T d).mp (hd hm)
    · apply (ht.preimage (Sum.inr_injective (α := D) (β := I))).mono
      rintro i ⟨hi, hf⟩
      exact ((at_label A T i).mp (hd hi)).resolve_right fun hinf ↦
        hinf (hf.subset (inter_subset_inter_right _ (preimage_mono hts)))
  · rintro ⟨hd, hj⟩
    let T := L '' (L ⁻¹' S) ∪ R '' {i | R i ∈ S ∧ (A i ∩ L ⁻¹' S).Finite}
    have hT : T.Countable := (hd.image L).union (hj.image R)
    have hsub : T ⊆ S := by rintro _ (⟨x, hx, rfl⟩ | ⟨i, hi, rfl⟩); exacts [hx, hi.1]
    refine ⟨Subtype.val ⁻¹' T, hT.preimage Subtype.val_injective, fun z ↦ ?_⟩
    rw [closure_subtype, image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.mpr hsub]
    obtain ⟨d | i, hz⟩ := z
    · exact subset_closure (.inl ⟨d, hz, rfl⟩)
    · apply (at_label A T i).mpr
      by_cases hf : (A i ∩ L ⁻¹' S).Finite
      · exact .inl (.inr ⟨i, ⟨hz, hf⟩, rfl⟩)
      · exact .inr ((show (A i ∩ L ⁻¹' S).Infinite from hf).mono
          (inter_subset_inter_right _ fun d hd ↦ Or.inl ⟨d, hd, rfl⟩))

private lemma separate_branch (A : I → Set D) (i : I) (d : D) : let _ := topology A
    ∃ U V : Set (D ⊕ I), IsOpen U ∧ IsOpen V ∧ L d ∈ U ∧ R i ∈ V ∧ Disjoint U V := by
  let := topology A
  refine ⟨L '' {d}, block i (A i \ {d}), open_l A _, open_block A _ ?_,
    mem_image_of_mem _ rfl, mem_insert _ _, ?_⟩
  · exact (finite_singleton d).subset (by grind)
  · rw [image_singleton, disjoint_singleton_left, l_block]; simp

/-- **Hausdorff separation is exactly almost disjointness of the branches.**

Let $D$ be a set of isolated points with additional labels $i$, where a neighborhood of $i$
contains almost all points of $A_i\subseteq D$. The branch space is Hausdorff if and only if
$A_i\cap A_j$ is finite whenever $i\ne j$. Independently of this condition, each point has a
neighborhood base of compact neighborhoods.

Source: V. de Oliveira Rodrigues, V. dos Santos Ronchim and P. Szeptycki,
[*Special sets of reals and weak forms of normality on Isbell–Mrówka spaces*](https://arxiv.org/pdf/2112.09830v1),
§1, p. 1, records Hausdorffness and local compactness for the classical almost-disjoint family
on a countably infinite core. The arbitrary-family criterion is derived here. -/
theorem hausdorff_iff (A : I → Set D) : let _ := topology A
    (T2Space (D ⊕ I) ↔ Pairwise fun i j ↦ (A i ∩ A j).Finite) ∧
    LocallyCompactSpace (D ⊕ I) := by
  let := topology A
  constructor
  · constructor
    · intro h i j hn
      obtain ⟨U, V, ho, hp, hi, hj, hv⟩ := t2_separation (Sum.inr_injective.ne hn : R i ≠ R j)
      exact ((ho i hi).union (hp j hj)).subset (by
        intro d hd; by_cases hh : L d ∈ U
        · exact .inr ⟨hd.2, fun h ↦ disjoint_left.mp hv hh h⟩
        · exact .inl ⟨hd.1, hh⟩)
    · intro ha; constructor; rintro (d | i) (e | j) hn
      · exact ⟨L '' {d}, L '' {e}, open_l A _, open_l A _, mem_image_of_mem _ rfl,
          mem_image_of_mem _ rfl, by simpa using hn⟩
      · exact separate_branch A j d
      · obtain ⟨U, V, ho, hp, he, hi, hv⟩ := separate_branch A i e
        exact ⟨V, U, hp, ho, hi, he, hv.symm⟩
      · have hij : i ≠ j := fun h ↦ hn (congrArg R h)
        refine ⟨block i (A i \ A j), block j (A j), open_block A i ?_, open_block A j (by simp),
          mem_insert _ _, mem_insert _ _, disjoint_left.mpr ?_⟩
        · exact (ha hij).subset (by grind)
        · rintro (d | k) h h'
          · exact ((l_block ..).mp h).2 ((l_block ..).mp h')
          · exact hij (((r_block ..).mp h).symm.trans ((r_block ..).mp h'))
  · constructor
    rintro (d | i) N hn
    · exact ⟨{L d}, star_nhds A (L d), singleton_subset_iff.mpr (mem_of_mem_nhds hn),
        isCompact_singleton⟩
    · obtain ⟨U, hu, ho, hi⟩ := mem_nhds_iff.mp hn
      let B := A i ∩ L ⁻¹' U
      have hB : (A i \ B).Finite := (ho i hi).subset (by grind)
      refine ⟨block i B, (open_block A i hB).mem_nhds (mem_insert _ _), ?_,
        compact_block A i B inter_subset_left⟩
      rintro _ (rfl | ⟨d, hd, rfl⟩)
      · exact hu hi
      · exact hu hd.2

end BranchSpace
