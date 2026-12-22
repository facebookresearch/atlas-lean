/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic

/-! # Labeled finite remainders of discrete spaces -/

public section

open Set Topology TopologicalSpace Filter OnePoint Function
open scoped OnePoint

namespace FiniteRemainder

variable {D F G : Type*}

-- Identify the disjoint sum of the one-point pieces with the marked core and remainder.
private def assemble (p : D → F) : (Σ i, OnePoint {d // p d = i}) ≃ D ⊕ F where
  toFun := fun ⟨i, t⟩ ↦ OnePoint.elim t (.inr i) (fun d ↦ .inl d.val)
  invFun := Sum.elim (fun d ↦ ⟨p d, ↑(⟨d, rfl⟩ : {x // p x = p d})⟩) (fun i ↦ ⟨i, ∞⟩)
  left_inv := by
    rintro ⟨i, t⟩; cases t with
    | infty => rfl
    | coe t => rcases t with ⟨d, rfl⟩; rfl
  right_inv := by rintro (d | i) <;> rfl

variable [TopologicalSpace D] [DiscreteTopology D]

/-- **The marked topology associated to a labeled partition.**
For a map $p:D\to F$ from a topological space to a set of labels, give each fiber its subspace
topology and take its one-point compactification, with added point labeled $i$ over the fiber
at $i$. Give the sum of these pieces its disjoint sum topology. The underlying marked set
consists of the original points $D$ and the labels $F$.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19x, 19.Kx, p. 102, which treats uniqueness for one added point. -/
@[expose, instance_reducible]
def partitionTopology (p : D → F) : TopologicalSpace (D ⊕ F) :=
  TopologicalSpace.coinduced (fun z : Σ i, OnePoint {d // p d = i} ↦
    z.2.elim (.inr z.1) (fun d ↦ .inl d.val)) inferInstance

private lemma open_iff (p : D → F) (U : Set (D ⊕ F)) :
    IsOpen[partitionTopology p] U ↔ ∀ i, Sum.inr i ∈ U → {d | p d = i ∧ Sum.inl d ∉ U}.Finite := by
  change IsOpen ((assemble p) ⁻¹' U) ↔ _
  rw [isOpen_sigma_iff]
  apply forall_congr'; intro i
  rw [OnePoint.isOpen_def, and_iff_left (isOpen_discrete _)]
  change (Sum.inr i ∈ U → IsCompact {d : {x // p x = i} | Sum.inl d.val ∉ U}) ↔ _
  apply imp_congr_right; intro _
  rw [isCompact_iff_finite]
  rw [← finite_image_iff Subtype.val_injective.injOn]
  apply Iff.of_eq; congr 1; ext d; constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x.prop, hx⟩
  · rintro ⟨hp, hu⟩; exact ⟨⟨d, hp⟩, hu, rfl⟩

private def modelHomeo (p : D → F) :
    @Homeomorph (Σ i, OnePoint {d // p d = i}) (D ⊕ F) _ (partitionTopology p) := by
  letI := partitionTopology p
  exact (assemble p).toHomeomorphOfContinuousOpen continuous_coinduced_rng (by
    intro U hu; change IsOpen ((assemble p) ⁻¹' ((assemble p) '' U)); simpa using hu)

/-- **When the discrete core is dense in a finite partition compactification.**
For finitely many labels the partition topology is compact Hausdorff, and the discrete points
form an open embedded subspace. This subspace is dense if and only if each labeled class
is infinite.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19x, 19.Kx, p. 102, on compactifications with one added point. -/
theorem model_properties [Finite F] (p : D → F) :
    letI := partitionTopology p
    CompactSpace (D ⊕ F) ∧ T2Space (D ⊕ F) ∧ IsOpenEmbedding (Sum.inl : D → D ⊕ F) ∧
      (DenseRange (Sum.inl : D → D ⊕ F) ↔ ∀ i, (p ⁻¹' {i}).Infinite) := by
  let : TopologicalSpace (D ⊕ F) := partitionTopology p
  have emb : IsOpenEmbedding (Sum.inl : D → D ⊕ F) := by
    apply IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_of_discreteTopology
      Sum.inl_injective
    intro U _; apply (open_iff p _).mpr; simp
  refine ⟨(modelHomeo p).compactSpace, (modelHomeo p).symm.isEmbedding.t2Space, emb, ?_⟩
  constructor
  · intro dense i hfin
    have ho : IsOpen ({Sum.inr i} : Set (D ⊕ F)) := by
      apply (open_iff p _).mpr
      intro j he
      obtain rfl : j = i := Sum.inr.inj he
      exact hfin.subset fun d hd ↦ hd.1
    obtain ⟨_, he, d, hd⟩ := mem_closure_iff.mp (dense (.inr i)) _ ho rfl
    exact Sum.inl_ne_inr (hd.trans he)
  · intro hi x; cases x with
    | inl d => exact subset_closure (mem_range_self d)
    | inr i =>
      apply mem_closure_iff.mpr; intro U ho hu
      by_contra! bad
      apply hi i
      apply ((open_iff p U).mp ho i hu).subset
      intro d hd
      exact ⟨hd, fun h ↦ (Set.not_nonempty_iff_eq_empty.mpr bad) ⟨_, h, mem_range_self d⟩⟩

/-- **Maps fixing the discrete core are continuous exactly up to finitely many label errors.**
For partitions $p:D\to F$ and $q:D\to G$ with finite $F$, fix every old point and send
label $i$ to $g(i)$. This marked map is continuous exactly when $q(d)=g(p(d))$ outside a
finite subset of $D$. The label map need not be injective or onto.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19x, 19.Kx, p. 102. The exercise does not give a criterion for maps between finite remainders. -/
theorem continuous_iff [Finite F] (p : D → F) (q : D → G) (g : F → G) :
    Continuous[partitionTopology p, partitionTopology q] (Sum.map id g) ↔
      {d | q d ≠ g (p d)}.Finite := by
  classical
  constructor
  · intro h
    have each (i : F) : {d | p d = i ∧ q d ≠ g i}.Finite := by
      let U := {z : D ⊕ G | Sum.elim q id z = g i}
      have ho : IsOpen[partitionTopology q] U := by
        apply (open_iff q U).mpr
        intro j hj; change j = g i at hj
        refine finite_empty.subset fun d hd ↦ ?_; exact (hd.2 (hd.1.trans hj)).elim
      have pre := (@_root_.continuous_def _ _ (partitionTopology p) (partitionTopology q) _).mp h
        U ho
      have key := (open_iff p _).mp pre i (show g i = g i from rfl)
      exact key
    apply (Set.finite_iUnion each).subset
    intro d h; exact mem_iUnion.mpr ⟨p d, rfl, h⟩
  · intro h
    apply _root_.continuous_def.mpr
    intro U ho
    apply (open_iff p _).mpr
    intro i hi
    apply (h.union ((open_iff q _).mp ho (g i) hi)).subset
    intro d hd
    by_cases e : q d = g (p d)
    · exact Or.inr ⟨(congrArg g hd.1) ▸ e, hd.2⟩
    · exact Or.inl e

/-- **Equality of marked partition compactifications.**
For two partitions of the same discrete core with the same finite label set, the marked
topologies are equal exactly when the two partitions agree outside a finite set. Equality
here keeps the labels as well as the old points fixed.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19x, 19.Kx, p. 102, which poses uniqueness with a one-point complement only. -/
theorem marked_eq_iff [Finite F] (p q : D → F) :
    partitionTopology p = partitionTopology q ↔ {d | p d ≠ q d}.Finite := by
  have ident : (Sum.map id id : D ⊕ F → D ⊕ F) = id := by ext (x | i) <;> rfl
  have pq := continuous_iff p q id
  have qp := continuous_iff q p id
  rw [ident, continuous_id_iff_le] at pq qp
  have sym : {d | p d ≠ q d} = {d | q d ≠ p d} := by ext; exact ne_comm
  exact ⟨fun e ↦ qp.mp e.ge, fun h ↦ le_antisymm (pq.mpr (sym ▸ h)) (qp.mpr h)⟩

section Recognition

variable {K : Type*} [TopologicalSpace K] [T2Space K] [Finite F] [Nonempty F]

-- Extend the labels of the finite remainder to a locally constant map on the whole space.
private lemma split_labels (e : D ⊕ F ≃ K) (he : IsEmbedding (fun d ↦ e (.inl d))) :
    ∃ r : K → F, (∀ i, r (e (.inr i)) = i) ∧ ∀ i, IsClopen (r ⁻¹' {i}) := by
  classical
  let b (i : F) := e (.inr i)
  have bi : Injective b := e.injective.comp Sum.inr_injective
  obtain ⟨U, hu, dis⟩ := (finite_range b).t2_separation
  let r (x : K) := if h : ∃ i, x ∈ U (b i) then h.choose else Classical.arbitrary F
  have agree {i : F} {x : K} (hx : x ∈ U (b i)) : r x = i := by
    have exists' : ∃ j, x ∈ U (b j) := ⟨i, hx⟩
    rw [show r x = exists'.choose from dite_eq_left exists']
    by_contra hne
    exact disjoint_left.mp (dis (mem_range_self _) (mem_range_self _) (bi.ne hne))
      exists'.choose_spec hx
  have ran : range (fun d : D ↦ e (.inl d)) = (range b)ᶜ := by
    ext x; obtain ⟨d | i, rfl⟩ := e.surjective x <;> simp [b, e.injective.eq_iff]
  have op := (isOpenEmbedding_iff _).mpr ⟨he, ran ▸ (finite_range b).isClosed.isOpen_compl⟩
  have loc : IsLocallyConstant r := by
    intro S
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨d | i, rfl⟩ := e.surjective x
    · have ho := op.isOpenMap _ (isOpen_discrete ({d} : Set D))
      rw [image_singleton] at ho
      exact mem_of_superset (ho.mem_nhds rfl) (singleton_subset_iff.mpr hx)
    · refine mem_of_superset ((hu (b i)).2.mem_nhds (hu (b i)).1) fun x h ↦ ?_
      change r x ∈ S; rwa [agree h, ← agree (hu (b i)).1]
  exact ⟨r, fun i ↦ agree (hu (b i)).1, fun i ↦ ⟨isOpen_compl_iff.mp (loc {i}ᶜ), loc {i}⟩⟩

/-- **All compact Hausdorff finite remainders of a discrete space come from partitions.**
Suppose a discrete space $D$ embeds densely in a compact Hausdorff space $K$ and the remaining
points are bijectively labeled by a finite nonempty set $F$. There is a partition of $D$ into
infinite classes indexed by $F$ whose partition compactification is homeomorphic to $K$ by the
specified marking on every old point and every label.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19x, 19.Kx, p. 102. The exercise poses uniqueness for one added point, not the partition
classification for a finite remainder. -/
theorem exists_partition [CompactSpace K] (e : D ⊕ F ≃ K)
    (he : IsEmbedding (fun d ↦ e (.inl d))) (hd : DenseRange (fun d ↦ e (.inl d))) :
    ∃ p : D → F, (∀ i, (p ⁻¹' {i}).Infinite) ∧
      ∃ H : @Homeomorph (D ⊕ F) K (partitionTopology p) _, (H : D ⊕ F → K) = e := by
  classical
  obtain ⟨r, hr, hrc⟩ := split_labels e he
  let p (d : D) := r (e (.inl d))
  let B (i : F) := r ⁻¹' {i}
  have hc (i : F) : Continuous (fun t : OnePoint {d // p d = i} ↦
      e (assemble p ⟨i, t⟩)) := by
    let : CompactSpace (B i) := isCompact_iff_compactSpace.mp (hrc i).isClosed.isCompact
    let b : B i := ⟨e (.inr i), hr i⟩
    let j (x : {d // p d = i}) : B i := ⟨e (.inl x.val), x.prop⟩
    have emb : IsEmbedding j := IsEmbedding.of_comp_iff IsEmbedding.subtypeVal |>.mp
      (he.comp (IsEmbedding.subtypeVal (p := fun d ↦ p d = i)))
    have ran : range j = {b}ᶜ := by
      ext z; constructor
      · rintro ⟨a, rfl⟩ eq; exact Sum.inl_ne_inr (e.injective (congrArg Subtype.val eq))
      · intro hz
        obtain ⟨d | k, hv⟩ := e.surjective z.val
        · refine ⟨⟨d, ?_⟩, Subtype.ext hv⟩; exact (congrArg r hv).trans z.prop
        · have ki : k = i := (hr k).symm.trans ((congrArg r hv).trans z.prop)
          subst k; exact (hz (Subtype.ext hv.symm)).elim
    let H := OnePoint.equivOfIsEmbeddingOfRangeEq b j emb ran
    have eq : (fun t : OnePoint {d // p d = i} ↦ e (assemble p ⟨i, t⟩)) = Subtype.val ∘ H := by
      funext t; cases t with
      | infty => rfl
      | coe d => rfl
    rw [eq]; exact continuous_subtype_val.comp H.continuous
  let : TopologicalSpace (D ⊕ F) := partitionTopology p
  let : CompactSpace (D ⊕ F) := (model_properties p).1
  let H : (D ⊕ F) ≃ₜ K := Continuous.homeoOfEquivCompactToT2 (f := e) (by
    exact continuous_coinduced_dom.mpr (continuous_sigma_iff.mpr hc))
  have old : DenseRange (Sum.inl : D → D ⊕ F) := by
    have := H.symm.surjective.denseRange.comp hd H.symm.continuous
    simpa [Function.comp_def, show ∀ x, H.symm (e x) = x from H.symm_apply_apply] using this
  exact ⟨p, (model_properties p).2.2.2.mp old, H, rfl⟩

end Recognition

end FiniteRemainder
