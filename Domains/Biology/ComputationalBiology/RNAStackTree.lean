/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.EulerTourTree
public import CSLibExt.Bioinformatics.RNA.Nussinov
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Set.Card

/-!
# Stack trees of RNA secondary structures and compatible stack pairs

Ge and Zhang (2015) align two RNA 3D structures `A` and `B` by matching their stacks, runs of
stacked base pairs. Positions are natural numbers and a secondary structure is a finite set of
base pairs, `Cslib.Bioinformatics.RNA.Nussinov.IsStructure`: a pseudoknot-free structure. A
`Stack` of `len ≥ 1` base pairs is the run `(left + t, right - t)`, `t < len`, read from its
outermost pair `(left, right)` inwards; a helix of `l` stacked pairs is a stack with `len = l`.

Two stacks of one structure either share a base pair (`Stack.Overlaps`), or one encloses the
other (`Stack.Encloses`, `q ≺_E q'`: the innermost pair of `q` encloses the outermost pair of
`q'`), or one lies before the other (`Stack.Before`, `q ≺_J q'`: `q` ends before `q'` begins).
A finite family of stacks `q i`, `i ∈ I`, is arranged in an ordered tree, `stackTree`, whose
nodes are labelled by `Option ι`: the root `none` stands for the pseudo stack enclosing
everything, the children of a node (`children`) are the stacks of the family that it directly
encloses, and they are listed from left to right, which for pairwise non-overlapping stacks of
one structure is the order `≺_J`. Two
stack pairs `s = (q^A, q^B)` and `t` are `Compatible` when their stacks in `A` and in `B` are
related by the same relation among `≺_E`, `≻_E`, `≺_J` and `≻_J`.

## Main definitions

* `Stack`, `Stack.pairs`, `Stack.IsStackOf`: stacks, their base pairs, stacks of a structure.
* `Stack.Overlaps`, `Stack.Encloses`, `Stack.Before`: the relations between two stacks.
* `children`, `stackTree`: the ordered tree of a finite family of stacks.
* `Compatible`: compatibility of two stack pairs.

## Main results

* `stackTree_eq_of_pairwise_compatible`: for pseudoknot-free structures `A` and `B`, a helix
  of `l ≥ k ≥ 1` stacked pairs of `A` contains exactly `l - k + 1` stacks of `k` pairs; two
  stacks of `A` that share no base pair are related by `≺_E` or `≺_J` in one order or the
  other; `≺_E` and `≺_J` are strict partial orders on the stacks of `A`; in the tree of a
  family of pairwise non-overlapping stacks of `A`, the children of each node are ordered by
  `≺_J`, and each stack is a child of exactly one node, the root or the one stack of the
  family that directly encloses it; and (Lemma 1 of the source) for a non-empty finite family
  of pairs of a stack of `A` and a stack of `B` that are pairwise compatible, the trees of the
  stacks of `A` and of the stacks of `B`, labelled by the pairs, are equal.

## References

* P. Ge and S. Zhang, *STAR3D: a stack-based RNA 3D structural alignment tool*, Nucleic Acids
  Research 43(20) (2015), e137, Materials and Methods ("Stack decomposition", "Assembling the
  consensus of stacks", Lemma 1).
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.RNAStackTree

open Cslib.Algorithms.Lean.EulerTourTree Cslib.Bioinformatics.RNA.Nussinov

/-- **Stack of base pairs.** A stack with outermost base pair $(\ell, r)$ and $k \ge 1$ base
pairs consists of the stacked pairs $(\ell + t, r - t)$ for $0 \le t < k$; its innermost pair is
$(\ell + k - 1, r - k + 1)$ (Ge and Zhang, *Nucleic Acids Res.* 43(20) (2015) e137, Materials and
Methods, "Stack decomposition": $b(q)$, $e(q)$ and $l(q)$ are `left`, `right` and `len`). -/
structure Stack where
  /-- The left position $\ell$ of the outermost base pair. -/
  left : ℕ
  /-- The right position $r$ of the outermost base pair. -/
  right : ℕ
  /-- The number $k$ of base pairs. -/
  len : ℕ
  /-- A stack has at least one base pair. -/
  len_pos : 0 < len
  deriving DecidableEq

namespace Stack

/-- **Base pairs of a stack.** The base pairs of a stack with outermost pair $(\ell, r)$ and
$k$ pairs are $(\ell + t, r - t)$ for $0 \le t < k$. -/
def pairs (q : Stack) : Finset (ℕ × ℕ) :=
  (Finset.range q.len).image fun t => (q.left + t, q.right - t)

/-- **Stack of a secondary structure.** A stack $q$ is a stack of the secondary structure $P$,
a finite set of base pairs, when every base pair of $q$ belongs to $P$. -/
def IsStackOf (P : Finset (ℕ × ℕ)) (q : Stack) : Prop :=
  q.pairs ⊆ P

/-- **Overlapping stacks.** Two stacks overlap when they share a base pair. -/
def Overlaps (q q' : Stack) : Prop :=
  (q.pairs ∩ q'.pairs).Nonempty

/-- **Enclosure of stacks.** A stack $q$ with outermost pair $(\ell, r)$ and $k$ pairs encloses
a stack $q'$ with outermost pair $(\ell', r')$, written $q \prec_E q'$, when the innermost pair
$(\ell + k - 1, r - k + 1)$ of $q$ encloses $(\ell', r')$: $\ell + k - 1 < \ell'$ and
$r' < r - k + 1$ (Ge and Zhang (2015), "Assembling the consensus of stacks"). -/
def Encloses (q q' : Stack) : Prop :=
  q.left + q.len ≤ q'.left ∧ q'.right + q.len ≤ q.right

/-- **Juxtaposition of stacks.** A stack $q$ with outermost pair $(\ell, r)$ lies before a stack
$q'$ with outermost pair $(\ell', r')$, written $q \prec_J q'$, when $r < \ell'$ (Ge and Zhang
(2015), "Assembling the consensus of stacks"). -/
def Before (q q' : Stack) : Prop :=
  q.right < q'.left

instance (P : Finset (ℕ × ℕ)) : DecidablePred (IsStackOf P) := fun q => by
  unfold IsStackOf; infer_instance

instance : DecidableRel Overlaps := fun q q' => by unfold Overlaps; infer_instance

instance : DecidableRel Encloses := fun q q' => by unfold Encloses; infer_instance

instance : DecidableRel Before := fun q q' => by unfold Before; infer_instance

private theorem mem_pairs {q : Stack} {p : ℕ × ℕ} :
    p ∈ q.pairs ↔ ∃ t < q.len, (q.left + t, q.right - t) = p := by
  simp [pairs]

private theorem outer_mem_pairs (q : Stack) : (q.left, q.right) ∈ q.pairs :=
  mem_pairs.2 ⟨0, q.len_pos, by simp⟩

private theorem not_encloses_self (q : Stack) : ¬ q.Encloses q := by
  have := q.len_pos
  unfold Encloses
  omega

private theorem Encloses.trans {a b c : Stack} (h₁ : a.Encloses b) (h₂ : b.Encloses c) :
    a.Encloses c := by
  unfold Encloses at *
  omega

end Stack

open Stack

/-- **Compatible stack pairs.** Two pairs $s = (q^A, q^B)$ and $t = (p^A, p^B)$ of a stack of
$A$ and a stack of $B$ are compatible when $q^A \mathrel{R} p^A$ and $q^B \mathrel{R} p^B$ for
the same relation $R \in \{\prec_E, \succ_E, \prec_J, \succ_J\}$ (Ge and Zhang, *Nucleic Acids
Res.* 43(20) (2015) e137, "Assembling the consensus of stacks"). -/
def Compatible (s t : Stack × Stack) : Prop :=
  (s.1.Encloses t.1 ∧ s.2.Encloses t.2) ∨ (t.1.Encloses s.1 ∧ t.2.Encloses s.2) ∨
    (s.1.Before t.1 ∧ s.2.Before t.2) ∨ (t.1.Before s.1 ∧ t.2.Before s.2)

instance : DecidableRel Compatible := fun s t => by unfold Compatible; infer_instance

variable {ι : Type*} [LinearOrder ι]

/-- **Children in the stack tree.** For a finite family of stacks $q_i$, $i \in I$, the children
of the root, the pseudo stack `none`, are the indices $j \in I$ whose stack no stack $q_k$,
$k \in I$, encloses; the children of `some i` are the indices $j \in I$ whose stack $q_i$
directly encloses: $q_i \prec_E q_j$ and there is no $k \in I$ with
$q_i \prec_E q_k \prec_E q_j$. They are listed by increasing left position of their stacks
(ties, which do not occur among pairwise juxtaposed stacks, are broken by the order of
$\iota$); for siblings that are pairwise juxtaposed this is the order $\prec_J$ (Ge and Zhang,
*Nucleic Acids Res.* 43(20) (2015) e137, "Assembling the consensus of stacks"). -/
def children (I : Finset ι) (q : ι → Stack) : Option ι → List ι
  | none => ((I.filter fun j => ∀ k ∈ I, ¬ (q k).Encloses (q j)).sort (· ≤ ·)).mergeSort
      fun a b => (q a).left ≤ (q b).left
  | some i => ((I.filter fun j => (q i).Encloses (q j) ∧
      ∀ k ∈ I, ¬ ((q i).Encloses (q k) ∧ (q k).Encloses (q j))).sort (· ≤ ·)).mergeSort
      fun a b => (q a).left ≤ (q b).left

private theorem mem_children_none {I : Finset ι} {q : ι → Stack} {j : ι} :
    j ∈ children I q none ↔ j ∈ I ∧ ∀ k ∈ I, ¬ (q k).Encloses (q j) := by
  simp [children]

private theorem mem_children_some {I : Finset ι} {q : ι → Stack} {i j : ι} :
    j ∈ children I q (some i) ↔ j ∈ I ∧ (q i).Encloses (q j) ∧
      ∀ k ∈ I, ¬ ((q i).Encloses (q k) ∧ (q k).Encloses (q j)) := by
  simp [children]

omit [LinearOrder ι] in
private theorem card_filter_encloses_lt {I : Finset ι} {q : ι → Stack} {i j : ι} (hj : j ∈ I)
    (hij : (q i).Encloses (q j)) :
    (I.filter fun k => (q j).Encloses (q k)).card <
      (I.filter fun k => (q i).Encloses (q k)).card := by
  refine Finset.card_lt_card ⟨fun k hk => ?_, fun h => ?_⟩
  · rw [Finset.mem_filter] at hk ⊢
    exact ⟨hk.1, hij.trans hk.2⟩
  · exact not_encloses_self (q j) (Finset.mem_filter.1 (h (Finset.mem_filter.2 ⟨hj, hij⟩))).2

private theorem rank_lt_of_mem_children {I : Finset ι} {q : ι → Stack} {x : Option ι} {j : ι}
    (hj : j ∈ children I q x) :
    (I.filter fun k => (q j).Encloses (q k)).card <
      x.elim (I.card + 1) fun i => (I.filter fun k => (q i).Encloses (q k)).card := by
  cases x with
  | none =>
    exact Nat.lt_succ_of_le (Finset.card_filter_le _ _)
  | some i =>
    obtain ⟨hjI, hij, -⟩ := mem_children_some.1 hj
    exact card_filter_encloses_lt hjI hij

/-- **Stack tree.** The ordered tree of a finite family of stacks $q_i$, $i \in I$, below a node
$x$: the node $x$ (the pseudo stack `none` at the root, or an index `some i`) with, in order, the
trees below its `children`, the stacks of the family that $x$ directly encloses. For pairwise
non-overlapping stacks of one secondary structure, siblings are ordered by $\prec_J$ (Ge and
Zhang, *Nucleic Acids Res.* 43(20) (2015) e137, "Assembling the consensus of stacks"). -/
def stackTree (I : Finset ι) (q : ι → Stack) (x : Option ι) : Tree (Option ι) :=
  .node x ((children I q x).attach.map fun j => stackTree I q (some j.1))
termination_by x.elim (I.card + 1) fun i => (I.filter fun k => (q i).Encloses (q k)).card
decreasing_by exact rank_lt_of_mem_children j.2

/-! ### Proofs -/

section Proofs

variable {BA : Type*} {pairA : BA → BA → Prop} {mA : ℕ} {sA : List BA} {PA : Finset (ℕ × ℕ)}

omit [LinearOrder ι] in
private theorem left_lt_right (hP : IsStructure pairA mA sA PA) {q : Stack}
    (hq : q.IsStackOf PA) : q.left < q.right := by
  have := hP.loop _ (hq q.outer_mem_pairs)
  simp only at this
  omega

omit [LinearOrder ι] in
private theorem encloses_of_nested (hP : IsStructure pairA mA sA PA) {q q' : Stack}
    (hq : q.IsStackOf PA) (hq' : q'.IsStackOf PA) (hno : ¬ q.Overlaps q')
    (h₁ : q.left < q'.left) (h₂ : q'.right < q.right) : q.Encloses q' := by
  have key : ∀ t < q.len, q.left + t < q'.left ∧ q'.right < q.right - t := by
    intro t
    induction t with
    | zero => intro _; simpa using ⟨h₁, h₂⟩
    | succ t ih =>
      intro ht
      obtain ⟨ih₁, ih₂⟩ := ih (by omega)
      have hp : (q.left + (t + 1), q.right - (t + 1)) ∈ q.pairs := mem_pairs.2 ⟨t + 1, ht, rfl⟩
      have hne : (q.left + (t + 1), q.right - (t + 1)) ≠ (q'.left, q'.right) := by
        intro h
        rw [h] at hp
        exact hno ⟨_, Finset.mem_inter.2 ⟨hp, q'.outer_mem_pairs⟩⟩
      have := hP.disjoint _ (hq hp) _ (hq' q'.outer_mem_pairs) hne
      simp only at this
      omega
  obtain ⟨k₁, k₂⟩ := key (q.len - 1) (by have := q.len_pos; omega)
  unfold Encloses
  omega

omit [LinearOrder ι] in
private theorem trichotomy (hP : IsStructure pairA mA sA PA) {q q' : Stack}
    (hq : q.IsStackOf PA) (hq' : q'.IsStackOf PA) (hno : ¬ q.Overlaps q') :
    q.Encloses q' ∨ q'.Encloses q ∨ q.Before q' ∨ q'.Before q := by
  have ho := hq q.outer_mem_pairs
  have ho' := hq' q'.outer_mem_pairs
  have hne : (q.left, q.right) ≠ (q'.left, q'.right) := by
    intro h
    have h' := q.outer_mem_pairs
    rw [h] at h'
    exact hno ⟨_, Finset.mem_inter.2 ⟨h', q'.outer_mem_pairs⟩⟩
  have hd := hP.disjoint _ ho _ ho' hne
  have hc := hP.noncrossing _ ho _ ho'
  have hc' := hP.noncrossing _ ho' _ ho
  have hl := left_lt_right hP hq
  have hl' := left_lt_right hP hq'
  simp only at hd hc hc'
  by_cases h₁ : q.left < q'.left
  · by_cases h₂ : q'.right < q.right
    · exact Or.inl (encloses_of_nested hP hq hq' hno h₁ h₂)
    · right; right; left
      unfold Before
      omega
  · by_cases h₂ : q.right < q'.right
    · right; left
      refine encloses_of_nested hP hq' hq (fun h => hno ?_) (by omega) h₂
      rwa [Overlaps, Finset.inter_comm]
    · right; right; right
      unfold Before
      omega

private theorem existsUnique_parent (hP : IsStructure pairA mA sA PA) {I : Finset ι}
    {q : ι → Stack} (hq : ∀ i ∈ I, (q i).IsStackOf PA)
    (hno : (I : Set ι).Pairwise (fun i j => ¬ (q i).Overlaps (q j))) {j : ι} (hj : j ∈ I) :
    ∃! x : Option ι, (∀ i, x = some i → i ∈ I) ∧ j ∈ children I q x := by
  by_cases h : ∃ k ∈ I, (q k).Encloses (q j)
  · have hne : (I.filter fun k => (q k).Encloses (q j)).Nonempty := by
      obtain ⟨k, hk, hkj⟩ := h
      exact ⟨k, Finset.mem_filter.2 ⟨hk, hkj⟩⟩
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image _ (fun k => (q k).left) hne
    rw [Finset.mem_filter] at hi
    have hdir : ∀ k ∈ I, ¬ ((q i).Encloses (q k) ∧ (q k).Encloses (q j)) := by
      rintro k hk ⟨hik, hkj⟩
      have := hmax k (Finset.mem_filter.2 ⟨hk, hkj⟩)
      unfold Encloses at hik
      have := (q i).len_pos
      omega
    refine ⟨some i, ⟨(fun k hk => by cases hk; exact hi.1),
      mem_children_some.2 ⟨hj, hi.2, hdir⟩⟩, ?_⟩
    rintro y ⟨hy, hjy⟩
    cases y with
    | none => exact ((mem_children_none.1 hjy).2 i hi.1 hi.2).elim
    | some k =>
      have hk := hy k rfl
      obtain ⟨-, hkj, hdk⟩ := mem_children_some.1 hjy
      by_contra hki
      have hne' : k ≠ i := fun e => hki (by rw [e])
      have hj' := left_lt_right hP (hq j hj)
      have hij := hi.2
      rcases trichotomy hP (hq k hk) (hq i hi.1) (hno hk hi.1 hne') with h' | h' | h' | h'
      · exact hdk i hi.1 ⟨h', hij⟩
      · exact hdir k hk ⟨h', hkj⟩
      · unfold Encloses at hkj hij
        unfold Before at h'
        omega
      · unfold Encloses at hkj hij
        unfold Before at h'
        omega
  · refine ⟨none, ⟨(fun i hi => by cases hi),
      mem_children_none.2 ⟨hj, fun k hk hkj => h ⟨k, hk, hkj⟩⟩⟩, ?_⟩
    rintro y ⟨hy, hjy⟩
    cases y with
    | none => rfl
    | some k => exact (h ⟨k, hy k rfl, (mem_children_some.1 hjy).2.1⟩).elim

omit [LinearOrder ι] in
private theorem rel_iff_of_compatible {s t : Stack × Stack} (h₁ : s.1.left < s.1.right)
    (h₂ : s.2.left < s.2.right) (h₃ : t.1.left < t.1.right) (h₄ : t.2.left < t.2.right)
    (hc : Compatible s t) :
    (s.1.Encloses t.1 ↔ s.2.Encloses t.2) ∧ (s.1.Before t.1 ↔ s.2.Before t.2) := by
  have := s.1.len_pos
  have := s.2.len_pos
  have := t.1.len_pos
  have := t.2.len_pos
  unfold Compatible Encloses Before at *
  omega

private theorem not_encloses_of_mem_children {I : Finset ι} {q : ι → Stack} {x : Option ι}
    {a b : ι} (ha : a ∈ children I q x) (hb : b ∈ children I q x) : ¬ (q a).Encloses (q b) := by
  cases x with
  | none => exact (mem_children_none.1 hb).2 a (mem_children_none.1 ha).1
  | some i =>
    obtain ⟨haI, hia, -⟩ := mem_children_some.1 ha
    exact fun hab => (mem_children_some.1 hb).2.2 a haI ⟨hia, hab⟩

private theorem mem_of_mem_children {I : Finset ι} {q : ι → Stack} {x : Option ι} {a : ι}
    (ha : a ∈ children I q x) : a ∈ I := by
  cases x with
  | none => exact (mem_children_none.1 ha).1
  | some i => exact (mem_children_some.1 ha).1

private theorem children_perm (I : Finset ι) (q : ι → Stack) (x : Option ι) :
    (children I q x).Perm (x.elim ((I.filter fun j => ∀ k ∈ I, ¬ (q k).Encloses (q j)).sort
      (· ≤ ·)) fun i => (I.filter fun j => (q i).Encloses (q j) ∧
        ∀ k ∈ I, ¬ ((q i).Encloses (q k) ∧ (q k).Encloses (q j))).sort (· ≤ ·)) := by
  cases x <;> exact List.mergeSort_perm _ _

private theorem pairwise_before_children (I : Finset ι) (q : ι → Stack) (x : Option ι)
    (hval : ∀ i ∈ I, (q i).left ≤ (q i).right)
    (hsib : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ (q i).Encloses (q j) → ¬ (q j).Encloses (q i) →
      (q i).Before (q j) ∨ (q j).Before (q i)) :
    (children I q x).Pairwise fun a b => (q a).Before (q b) := by
  have hle : (children I q x).Pairwise fun a b => (q a).left ≤ (q b).left := by
    cases x <;>
    · refine (List.pairwise_mergeSort (fun a b c hab hbc => ?_) (fun a b => ?_) _).imp ?_
      · simp only [decide_eq_true_eq] at *
        omega
      · simp only [Bool.or_eq_true, decide_eq_true_eq]
        omega
      · simp
  have hnd : (children I q x).Nodup :=
    (children_perm I q x).nodup_iff.2 (by cases x <;> exact Finset.sort_nodup _ _)
  refine (hle.and hnd).imp_of_mem fun {a b} ha hb ⟨hab, hne⟩ => ?_
  have haI := mem_of_mem_children ha
  have hbI := mem_of_mem_children hb
  rcases hsib a haI b hbI hne (not_encloses_of_mem_children ha hb)
    (not_encloses_of_mem_children hb ha) with h | h
  · exact h
  · have := hval b hbI
    unfold Before at h
    omega

private theorem children_eq (I : Finset ι) (qA qB : ι → Stack)
    (hE : ∀ i ∈ I, ∀ j ∈ I, ((qA i).Encloses (qA j) ↔ (qB i).Encloses (qB j)))
    (hJ : ∀ i ∈ I, ∀ j ∈ I, ((qA i).Before (qA j) ↔ (qB i).Before (qB j)))
    (hvalA : ∀ i ∈ I, (qA i).left ≤ (qA i).right) (hvalB : ∀ i ∈ I, (qB i).left ≤ (qB i).right)
    (hsib : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ (qA i).Encloses (qA j) → ¬ (qA j).Encloses (qA i) →
      (qA i).Before (qA j) ∨ (qA j).Before (qA i))
    (x : Option ι) (hx : ∀ i, x = some i → i ∈ I) : children I qA x = children I qB x := by
  have hsibB : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ (qB i).Encloses (qB j) →
      ¬ (qB j).Encloses (qB i) → (qB i).Before (qB j) ∨ (qB j).Before (qB i) := by
    intro i hi j hj hij h₁ h₂
    rw [← hJ i hi j hj, ← hJ j hj i hi]
    rw [← hE i hi j hj] at h₁
    rw [← hE j hj i hi] at h₂
    exact hsib i hi j hj hij h₁ h₂
  have hmem : ∀ a, a ∈ children I qA x ↔ a ∈ children I qB x := by
    intro a
    cases x with
    | none =>
      simp only [mem_children_none]
      refine and_congr_right fun haI => forall₂_congr fun k hk => ?_
      rw [hE k hk a haI]
    | some i =>
      have hi := hx i rfl
      simp only [mem_children_some]
      refine and_congr_right fun haI => and_congr (hE i hi a haI) (forall₂_congr fun k hk => ?_)
      rw [hE i hi k hk, hE k hk a haI]
  have hpA := pairwise_before_children I qA x hvalA hsib
  have hpB := (pairwise_before_children I qB x hvalB hsibB).imp_of_mem
    fun {a b} ha hb h => (hJ a (mem_of_mem_children ha) b (mem_of_mem_children hb)).2 h
  refine List.Perm.eq_of_pairwise (le := fun a b => (qA a).Before (qA b))
    (fun a b ha hb h₁ h₂ => ?_) hpA hpB ?_
  · have := hvalA a (mem_of_mem_children ha)
    have := hvalA b (mem_of_mem_children hb)
    unfold Before at h₁ h₂
    omega
  · refine (List.perm_ext_iff_of_nodup ?_ ?_).2 hmem
    · exact (children_perm I qA x).nodup_iff.2 (by cases x <;> exact Finset.sort_nodup _ _)
    · exact (children_perm I qB x).nodup_iff.2 (by cases x <;> exact Finset.sort_nodup _ _)

private theorem stackTree_eq_of_children_eq (I : Finset ι) (qA qB : ι → Stack)
    (hch : ∀ x : Option ι, (∀ i, x = some i → i ∈ I) → children I qA x = children I qB x)
    (x : Option ι) (hx : ∀ i, x = some i → i ∈ I) : stackTree I qA x = stackTree I qB x := by
  induction x using (measure fun x : Option ι =>
      x.elim (I.card + 1) fun i => (I.filter fun k => (qA i).Encloses (qA k)).card).wf.induction
    with
  | h x ih =>
    rw [stackTree.eq_1 I qA x, stackTree.eq_1 I qB x,
      List.attach_map_val (f := fun a => stackTree I qA (some a)),
      List.attach_map_val (f := fun a => stackTree I qB (some a)), ← hch x hx]
    congr 1
    refine List.map_congr_left fun j hj => ?_
    exact ih (some j) (rank_lt_of_mem_children hj)
      (fun i h => by cases h; exact mem_of_mem_children hj)

/-- **Compatible stack pairs induce identical stack trees** (Ge and Zhang, *Nucleic Acids Res.*
43(20) (2015) e137, Materials and Methods, "Stack decomposition", "Assembling the consensus of
stacks" and Lemma 1). Let $A$ and $B$ be pseudoknot-free secondary structures.

1. A helix of $A$ with $l$ stacked base pairs, $l \ge k \ge 1$, contains exactly $l - k + 1$
stacks of $k$ base pairs: the stacks whose base pairs are all pairs of the helix.
2. Two stacks of $A$ that share no base pair are related by enclosure or by juxtaposition:
$q \prec_E q'$, $q' \prec_E q$, $q \prec_J q'$ or $q' \prec_J q$.
3. Enclosure $\prec_E$ and juxtaposition $\prec_J$ are strict partial orders on the stacks of
$A$.
4. In the ordered tree of a finite family of pairwise non-overlapping stacks of $A$, in which
each stack is a child of the stack that directly encloses it or of the root pseudo stack, the
children of every node are listed in the order $\prec_J$.
5. In that tree each stack of the family is a child of exactly one node: of the root when no
stack of the family encloses it, and otherwise of the one stack of the family that directly
encloses it.
6. (Lemma 1.) For a non-empty finite family of pairs $s_i = (q_i^A, q_i^B)$ of a stack of $A$
and a stack of $B$, any two of which are compatible, the ordered trees of the stacks $q_i^A$ and
of the stacks $q_i^B$, each node labelled by its index $i$, are equal. -/
theorem stackTree_eq_of_pairwise_compatible {BB : Type*} {pairB : BB → BB → Prop} {mB : ℕ}
    {sB : List BB} {PB : Finset (ℕ × ℕ)} (hA : IsStructure pairA mA sA PA)
    (hB : IsStructure pairB mB sB PB) :
    (∀ h : Stack, h.IsStackOf PA → ∀ k, 0 < k → k ≤ h.len →
      {q : Stack | q.len = k ∧ q.pairs ⊆ h.pairs}.ncard = h.len - k + 1) ∧
    (∀ q q' : Stack, q.IsStackOf PA → q'.IsStackOf PA → ¬ q.Overlaps q' →
      q.Encloses q' ∨ q'.Encloses q ∨ q.Before q' ∨ q'.Before q) ∧
    IsStrictOrder {q : Stack // q.IsStackOf PA} (fun q q' => q.1.Encloses q'.1) ∧
    IsStrictOrder {q : Stack // q.IsStackOf PA} (fun q q' => q.1.Before q'.1) ∧
    (∀ (I : Finset ι) (q : ι → Stack), (∀ i ∈ I, (q i).IsStackOf PA) →
      (I : Set ι).Pairwise (fun i j => ¬ (q i).Overlaps (q j)) →
      ∀ x, (children I q x).Pairwise fun i j => (q i).Before (q j)) ∧
    (∀ (I : Finset ι) (q : ι → Stack), (∀ i ∈ I, (q i).IsStackOf PA) →
      (I : Set ι).Pairwise (fun i j => ¬ (q i).Overlaps (q j)) →
      ∀ j ∈ I, ∃! x : Option ι, (∀ i, x = some i → i ∈ I) ∧ j ∈ children I q x) ∧
    (∀ (I : Finset ι) (s : ι → Stack × Stack), I.Nonempty →
      (∀ i ∈ I, (s i).1.IsStackOf PA ∧ (s i).2.IsStackOf PB) →
      (I : Set ι).Pairwise (fun i j => Compatible (s i) (s j)) →
      stackTree I (fun i => (s i).1) none = stackTree I (fun i => (s i).2) none) := by
  refine ⟨?_, fun q q' hq hq' hno => trichotomy hA hq hq' hno, ?_, ?_, ?_,
    fun I q hq hno j hj => existsUnique_parent hA hq hno hj, ?_⟩
  · intro h _ k hk hkl
    have hset : {q : Stack | q.len = k ∧ q.pairs ⊆ h.pairs} =
        ((Finset.range (h.len - k + 1)).image
          fun t => (⟨h.left + t, h.right - t, k, hk⟩ : Stack) : Set Stack) := by
      ext q
      simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_range, Set.mem_image,
        Set.mem_Iio]
      constructor
      · rintro ⟨hlen, hsub⟩
        obtain ⟨t, ht, hto⟩ := mem_pairs.1 (hsub q.outer_mem_pairs)
        obtain ⟨t', ht', hti⟩ := mem_pairs.1 (hsub (mem_pairs.2 ⟨k - 1, by omega, rfl⟩))
        simp only [Prod.mk.injEq] at hto hti
        refine ⟨t, by omega, ?_⟩
        obtain ⟨l, r, n, hn⟩ := q
        simp only at hlen hto ⊢
        rw [Stack.mk.injEq]
        omega
      · rintro ⟨t, ht, rfl⟩
        refine ⟨rfl, fun p hp => ?_⟩
        obtain ⟨u, hu, rfl⟩ := mem_pairs.1 hp
        have hu' : u < k := hu
        exact mem_pairs.2 ⟨t + u, by omega, by simp [Nat.sub_sub, add_assoc]⟩
    rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ fun a b hab => by
      simpa using congrArg Stack.left hab, Finset.card_range]
  · exact { irrefl := fun q => not_encloses_self q.1, trans := fun _ _ _ h₁ h₂ => h₁.trans h₂ }
  · refine { irrefl := fun q h => ?_, trans := fun a b c h₁ h₂ => ?_ }
    · have := left_lt_right hA q.2
      unfold Before at h
      omega
    · have := left_lt_right hA b.2
      unfold Before at *
      omega
  · intro I q hq hno x
    refine pairwise_before_children I q x (fun i hi => (left_lt_right hA (hq i hi)).le) ?_
    intro i hi j hj hij h₁ h₂
    rcases trichotomy hA (hq i hi) (hq j hj) (hno hi hj hij) with h | h | h | h
    · exact absurd h h₁
    · exact absurd h h₂
    · exact Or.inl h
    · exact Or.inr h
  · intro I s _ hs hc
    have hvA := fun i (hi : i ∈ I) => left_lt_right hA (hs i hi).1
    have hvB := fun i (hi : i ∈ I) => left_lt_right hB (hs i hi).2
    have hrel : ∀ i ∈ I, ∀ j ∈ I,
        ((s i).1.Encloses (s j).1 ↔ (s i).2.Encloses (s j).2) ∧
          ((s i).1.Before (s j).1 ↔ (s i).2.Before (s j).2) := by
      intro i hi j hj
      by_cases hij : i = j
      · subst hij
        have := hvA i hi
        have := hvB i hi
        refine ⟨iff_of_false (not_encloses_self _) (not_encloses_self _), ?_⟩
        unfold Before
        omega
      · exact rel_iff_of_compatible (hvA i hi) (hvB i hi) (hvA j hj) (hvB j hj) (hc hi hj hij)
    refine stackTree_eq_of_children_eq I _ _ (fun x hx => children_eq I _ _
      (fun i hi j hj => (hrel i hi j hj).1) (fun i hi j hj => (hrel i hi j hj).2)
      (fun i hi => (hvA i hi).le) (fun i hi => (hvB i hi).le) ?_ x hx) none (by simp)
    intro i hi j hj hij h₁ h₂
    have := hc hi hj hij
    unfold Compatible at this
    tauto

end Proofs

end Domains.Biology.ComputationalBiology.RNAStackTree
