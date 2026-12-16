/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Logic.Relation
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Set.Image
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.TFAE

/-!
# Safe sequences for path covers of DAGs via dominator trees

In RNA transcript assembly a splice graph is an `s`-`t` DAG and transcripts are recovered as
`s`-`t` paths covering it. Sena, Rizzi and Tomescu call a sequence of nodes *safe* when in every
path cover some path contains it as a (not necessarily contiguous) subsequence, and characterize
safe and maximal safe sequences through cutnodes, that is, through the `s`- and `t`-dominator
trees.

Here a digraph is a `Digraph V`, an `s`-`t` DAG is `IsSTDAG` (no directed cycle, every node
reachable from `s`, every node reaching `t`), paths are lists of nodes joined by arcs, a sequence
is a list of nodes, and containment of a sequence in a path is `List.Sublist`. The extension of
a node `v` is the sequence of `s`-`v` cutnodes followed by the sequence of `v`-`t` cutnodes. A
leaf of the `s`-dominator tree is a node that `s`-dominates no other node, and dually for `t`.
Compression is the property of compressed graphs used by the source: no arc `uv` has `v` as the
only out-neighbour of `u` and `u` as the only in-neighbour of `v`.

## Main results

* `isSafe_tfae`: for a list `X` of nodes of an `s`-`t` DAG, `X` is safe for path covers iff some
  node `u` has every `s`-`t` path through `u` containing `X`, iff `X` is contained in the
  extension of some node `v`.
* `isSafeFor_tfae`: the same characterization for path covers of a node set `C`, with `u` and
  `v` taken in `C`.
* `isMaximalSafe_extension_of_leaf`: in an `s`-`t` DAG the extension of a node that is a leaf of
  both dominator trees is a maximal safe sequence.
* `isMaximalSafe_extension_iff`: in a compressed `s`-`t` DAG the extension of `u` is a maximal
  safe sequence iff `u` is a leaf of both dominator trees.
* `isMaximalSafe_iff_exists_leaf` and `extension_injective_of_leaf`: in a compressed `s`-`t` DAG
  the maximal safe sequences are exactly the extensions of the common leaves of the two
  dominator trees, and distinct common leaves have distinct extensions.

The running-time bounds of the source (`O(nm)` and `O(m + o)` enumeration, linear-size
representation), its results for covers of arcs, its enumeration results for covers of a node
set, and its experiments are not stated here.

## References

* F. Sena, R. Rizzi and A. I. Tomescu, *Safe Sequences via Dominators in DAGs for
  Path-Covering Problems*, ESA 2025, LIPIcs 351, paper 55; preprint arXiv:2411.03871v4
  (2025), Sections 1.1, 2 and 3 (Theorems 1 and 4, Remark 1, Lemmas 3 and 4) and Appendix A
  (Theorem 5), <https://doi.org/10.48550/arXiv.2411.03871>; conference version
  <https://doi.org/10.4230/LIPIcs.ESA.2025.55>.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Digraph.SafeSequences

open Relation
open scoped List

variable {V : Type*}

/-- **s-t DAG.** A digraph `G` with nodes `s` and `t` is an `s`-`t` DAG when it has no directed
cycle (`Digraph.IsAcyclic`), every node is reachable from `s` and every node reaches `t`;
reachability is the reflexive-transitive closure of adjacency.

Source: F. Sena, R. Rizzi and A. I. Tomescu, *Safe Sequences via Dominators in DAGs for
Path-Covering Problems*, ESA 2025, LIPIcs 351, paper 55; preprint arXiv:2411.03871v4,
Section 1, footnote 3. -/
structure IsSTDAG (G : Digraph V) (s t : V) : Prop where
  /-- `G` has no directed cycle. -/
  isAcyclic : G.IsAcyclic
  /-- Every node is reachable from `s`. -/
  reach_source : ∀ v, ReflTransGen G.Adj s v
  /-- Every node reaches `t`. -/
  reach_sink : ∀ v, ReflTransGen G.Adj v t

/-- **Path between two nodes.** An `a`-`b` path of `G` is a list of nodes whose consecutive
entries are joined by arcs, whose first entry is `a` and whose last entry is `b`. The list
`[a]` is an `a`-`a` path and the empty list is no path.

Source: F. Sena, R. Rizzi and A. I. Tomescu, *Safe Sequences via Dominators in DAGs for
Path-Covering Problems*, ESA 2025; arXiv:2411.03871v4, Section 2 (Graphs). -/
def IsPath (G : Digraph V) (a b : V) (p : List V) : Prop :=
  p.IsChain G.Adj ∧ p.head? = some a ∧ p.getLast? = some b

/-- **Cutnode.** A node `x` is an `a`-`b` cutnode of `G` when it lies on every `a`-`b` path;
when there is no `a`-`b` path every node is an `a`-`b` cutnode. An `s`-`v` cutnode is a node
that `s`-dominates `v`, and a `v`-`t` cutnode is a node that `t`-dominates `v`.

Source: F. Sena, R. Rizzi and A. I. Tomescu, *Safe Sequences via Dominators in DAGs for
Path-Covering Problems*, ESA 2025; arXiv:2411.03871v4, Section 1.1 and Section 2
(Cutnodes and dominators). -/
def IsCutnode (G : Digraph V) (a b x : V) : Prop :=
  ∀ p, IsPath G a b p → x ∈ p

open Classical in
/-- **Sequence of cutnodes.** The `a`-`b` cutnodes of `G` in the order in which they occur on
an `a`-`b` path chosen with `Classical.choose`; the empty list when there is no `a`-`b` path.

Source: F. Sena, R. Rizzi and A. I. Tomescu, *Safe Sequences via Dominators in DAGs for
Path-Covering Problems*, ESA 2025; arXiv:2411.03871v4, Section 1.1, Theorem 1. -/
noncomputable def cutnodeSeq (G : Digraph V) (a b : V) : List V :=
  if h : ∃ p, IsPath G a b p then
    (Classical.choose h).filter fun x => decide (IsCutnode G a b x)
  else []

/-- **Extension of a node.** The concatenation of the sequence of `s`-`v` cutnodes with the
sequence of `v`-`t` cutnodes, where the first entry of the second sequence is dropped:
`cutnodeSeq G s v ++ (cutnodeSeq G v t).tail`.

Source: F. Sena, R. Rizzi and A. I. Tomescu, *Safe Sequences via Dominators in DAGs for
Path-Covering Problems*, ESA 2025; arXiv:2411.03871v4, Section 3.1 (extension) and
Section 2 (concatenation). -/
noncomputable def extension (G : Digraph V) (s t v : V) : List V :=
  cutnodeSeq G s v ++ (cutnodeSeq G v t).tail

/-- **Path cover of a node set.** A set `P` of lists is a `C`-path cover of `G` when each
member of `P` is an `s`-`t` path and each node of `C` lies on some member of `P`. The path
covers of all nodes are the `Set.univ`-path covers.

Source: F. Sena, R. Rizzi and A. I. Tomescu, *Safe Sequences via Dominators in DAGs for
Path-Covering Problems*, ESA 2025; arXiv:2411.03871v4, Section 2 (Safety) and Appendix A. -/
def IsPathCoverOf (G : Digraph V) (s t : V) (C : Set V) (P : Set (List V)) : Prop :=
  (∀ p ∈ P, IsPath G s t p) ∧ ∀ v ∈ C, ∃ p ∈ P, v ∈ p

/-- **Safe sequence for covers of a node set.** A list `X` of nodes is safe for `C`-path covers
of `G` when every `C`-path cover has a member containing `X` as a sublist (`List.Sublist`:
order kept, entries counted with multiplicity, not necessarily contiguous).

Source: F. Sena, R. Rizzi and A. I. Tomescu, *Safe Sequences via Dominators in DAGs for
Path-Covering Problems*, ESA 2025; arXiv:2411.03871v4, Section 2 (Safety) and Appendix A. -/
def IsSafeFor (G : Digraph V) (s t : V) (C : Set V) (X : List V) : Prop :=
  ∀ P, IsPathCoverOf G s t C P → ∃ p ∈ P, X <+ p

/-- **Safe sequence.** A list `X` of nodes is safe for path covers of `G` when it is safe for
`Set.univ`-path covers.

Source: F. Sena, R. Rizzi and A. I. Tomescu, *Safe Sequences via Dominators in DAGs for
Path-Covering Problems*, ESA 2025; arXiv:2411.03871v4, Section 2 (Safety). -/
def IsSafe (G : Digraph V) (s t : V) (X : List V) : Prop :=
  IsSafeFor G s t Set.univ X

/-- **Maximal safe sequence.** A list `X` is a maximal safe sequence of `G` when it is safe and
every safe list `Y` with `X` a sublist of `Y` equals `X`.

Source: F. Sena, R. Rizzi and A. I. Tomescu, *Safe Sequences via Dominators in DAGs for
Path-Covering Problems*, ESA 2025; arXiv:2411.03871v4, Section 2 (Safety). -/
def IsMaximalSafe (G : Digraph V) (s t : V) (X : List V) : Prop :=
  IsSafe G s t X ∧ ∀ Y, IsSafe G s t Y → X <+ Y → Y = X

/-- **Leaf of the `s`-dominator tree.** The node `u` `s`-dominates no node other than itself:
whenever `u` is an `s`-`v` cutnode, `v = u`.

Source: F. Sena, R. Rizzi and A. I. Tomescu, *Safe Sequences via Dominators in DAGs for
Path-Covering Problems*, ESA 2025; arXiv:2411.03871v4, Section 2 (Cutnodes and dominators)
and Section 3.3, Theorem 4. -/
def IsSourceDomLeaf (G : Digraph V) (s u : V) : Prop :=
  ∀ v, IsCutnode G s v u → v = u

/-- **Leaf of the `t`-dominator tree.** The node `u` `t`-dominates no node other than itself:
whenever `u` is a `v`-`t` cutnode, `v = u`.

Source: F. Sena, R. Rizzi and A. I. Tomescu, *Safe Sequences via Dominators in DAGs for
Path-Covering Problems*, ESA 2025; arXiv:2411.03871v4, Section 2 (Cutnodes and dominators)
and Section 3.3, Theorem 4. -/
def IsSinkDomLeaf (G : Digraph V) (t u : V) : Prop :=
  ∀ v, IsCutnode G v t u → v = u

/-- **Compressed digraph.** No arc `uv` of `G` has `v` as the only out-neighbour of `u` while
`u` is the only in-neighbour of `v`.

Source: F. Sena, R. Rizzi and A. I. Tomescu, *Safe Sequences via Dominators in DAGs for
Path-Covering Problems*, ESA 2025; arXiv:2411.03871v4, Section 2 (Graph compression),
Lemma 1. -/
def IsCompressed (G : Digraph V) : Prop :=
  ∀ u v, G.Adj u v → ¬ ((∀ w, G.Adj u w ↔ w = v) ∧ ∀ w, G.Adj w v ↔ w = u)

section Lemmas

variable {G : Digraph V}

private theorem IsPath.cons_eq {a b : V} {p : List V} (hp : IsPath G a b p) :
    p = a :: p.tail := by
  obtain ⟨_, h, _⟩ := hp
  cases p with
  | nil => simp at h
  | cons c r => simp only [List.head?_cons, Option.some.injEq] at h; simp [h]

private theorem IsPath.head_mem {a b : V} {p : List V} (hp : IsPath G a b p) : a ∈ p := by
  rw [hp.cons_eq]; exact List.mem_cons_self

private theorem IsPath.last_mem {a b : V} {p : List V} (hp : IsPath G a b p) : b ∈ p :=
  List.mem_of_getLast? hp.2.2

private theorem isPath_pair {a b : V} (h : G.Adj a b) : IsPath G a b [a, b] :=
  ⟨List.IsChain.cons_cons h (List.IsChain.singleton b), rfl, rfl⟩

private theorem IsPath.append {a b c : V} {p q : List V} (hp : IsPath G a b p)
    (hq : IsPath G b c q) : IsPath G a c (p ++ q.tail) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = b :: r := ⟨q.tail, hq.cons_eq⟩
  obtain ⟨hqc, -, hql⟩ := hq
  obtain ⟨hpc, hph, hpl⟩ := hp
  simp only [List.tail_cons]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.isChain_append]
    refine ⟨hpc, (List.isChain_cons.mp hqc).2, ?_⟩
    intro x hx y hy
    rw [hpl, Option.mem_some_iff] at hx
    subst hx
    exact (List.isChain_cons.mp hqc).1 y hy
  · simp [List.head?_append, hph]
  · cases r with
    | nil => simpa [hpl] using hql
    | cons d r => simpa [List.getLast?_append] using hql

private theorem IsPath.of_append {a b x : V} {l₁ l₂ : List V}
    (hp : IsPath G a b (l₁ ++ x :: l₂)) :
    IsPath G a x (l₁ ++ [x]) ∧ IsPath G x b (x :: l₂) := by
  obtain ⟨hc, hh, hl⟩ := hp
  have hc' : ((l₁ ++ [x]) ++ l₂).IsChain G.Adj := by simpa using hc
  refine ⟨⟨hc'.left_of_append, ?_, by simp⟩, ⟨hc.right_of_append, by simp, ?_⟩⟩
  · simpa [List.head?_append] using hh
  · simpa [List.getLast?_append] using hl

private theorem IsPath.reflTransGen {a b : V} {p : List V} (hp : IsPath G a b p) :
    ReflTransGen G.Adj a b := by
  obtain ⟨r, rfl⟩ : ∃ r, p = a :: r := ⟨p.tail, hp.cons_eq⟩
  refine List.relationReflTransGen_of_exists_isChain_cons r hp.1 ?_
  have h := hp.2.2
  rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a r)] at h
  exact Option.some.inj h

private theorem IsPath.reach {a b x : V} {p : List V} (hp : IsPath G a b p) (hx : x ∈ p) :
    ReflTransGen G.Adj a x ∧ ReflTransGen G.Adj x b := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx
  exact ⟨hp.of_append.1.reflTransGen, hp.of_append.2.reflTransGen⟩

private theorem exists_isPath {a b : V} (h : ReflTransGen G.Adj a b) :
    ∃ p, IsPath G a b p := by
  obtain ⟨l, hl, hlast⟩ := List.exists_isChain_cons_of_relationReflTransGen h
  refine ⟨a :: l, hl, rfl, ?_⟩
  rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a l), hlast]

private theorem eq_of_reach (hG : G.IsAcyclic) {a b : V} (hab : ReflTransGen G.Adj a b)
    (hba : ReflTransGen G.Adj b a) : a = b := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hab with h | h
  · exact h.symm
  · exact (hG a (h.trans_left hba)).elim

private theorem chain_transGen {l : List V} (h : l.IsChain G.Adj) :
    l.Pairwise (TransGen G.Adj) := by
  induction l with
  | nil => simp
  | cons a r ih =>
    rw [List.isChain_cons] at h
    refine List.pairwise_cons.mpr ⟨?_, ih h.2⟩
    intro y hy
    cases r with
    | nil => simp at hy
    | cons b r' =>
      have hab : G.Adj a b := h.1 b rfl
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact TransGen.single hab
      · exact TransGen.head hab (List.rel_of_pairwise_cons (ih h.2) hy')

private theorem IsPath.pairwise {a b : V} {p : List V} (hp : IsPath G a b p) :
    p.Pairwise (TransGen G.Adj) :=
  chain_transGen hp.1

private theorem nodup_of_pairwise (hG : G.IsAcyclic) {l : List V}
    (hl : l.Pairwise (TransGen G.Adj)) : l.Nodup :=
  hl.imp fun {_ _} h e => by subst e; exact hG _ h

private theorem sublist_of_subset (hG : G.IsAcyclic) {l p : List V}
    (hl : l.Pairwise (TransGen G.Adj)) (hp : p.Pairwise (TransGen G.Adj)) (h : l ⊆ p) :
    l <+ p := by
  classical
  have hf : l = p.filter (fun x => decide (x ∈ l)) := by
    refine List.Perm.eq_of_pairwise (le := TransGen G.Adj) ?_ hl (hp.filter _) ?_
    · intro x y _ _ hxy hyx
      exact (hG x (hxy.trans hyx)).elim
    · rw [List.perm_ext_iff_of_nodup (nodup_of_pairwise hG hl)
        ((nodup_of_pairwise hG hp).filter _)]
      intro x
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨fun hx => ⟨h hx, hx⟩, fun hx => hx.2⟩
  have hs := List.filter_sublist (p := fun x => decide (x ∈ l)) (l := p)
  rwa [← hf] at hs

private theorem isCutnode_left {a b : V} : IsCutnode G a b a := fun _ hp => hp.head_mem

private theorem isCutnode_right {a b : V} : IsCutnode G a b b := fun _ hp => hp.last_mem

private theorem exists_avoid {a b x : V} (h : ¬ IsCutnode G a b x) :
    ∃ p, IsPath G a b p ∧ x ∉ p := by
  by_contra h'
  exact h fun p hp => by
    by_contra hx
    exact h' ⟨p, hp, hx⟩

private theorem IsCutnode.trans_source {s z u x : V} (hzu : IsCutnode G s z u)
    (hux : IsCutnode G s u x) : IsCutnode G s z x := by
  intro p hp
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem (hzu p hp)
  have h := hux _ hp.of_append.1
  simp only [List.mem_append, List.mem_cons] at h ⊢
  tauto

private theorem IsCutnode.trans_sink {z w t y : V} (hzw : IsCutnode G z t w)
    (hwy : IsCutnode G w t y) : IsCutnode G z t y := by
  intro p hp
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem (hzw p hp)
  have h := hwy _ hp.of_append.2
  simp only [List.mem_append, List.mem_cons] at h ⊢
  tauto

private theorem IsCutnode.reach {a b x : V} (h : IsCutnode G a b x)
    (hab : ReflTransGen G.Adj a b) : ReflTransGen G.Adj a x ∧ ReflTransGen G.Adj x b := by
  obtain ⟨p, hp⟩ := exists_isPath hab
  exact hp.reach (h p hp)

private theorem exists_first (S : V → Prop) {p : List V} {x : V} (hx : x ∈ p) (hS : S x) :
    ∃ l₁ y l₂, p = l₁ ++ y :: l₂ ∧ S y ∧ ∀ z ∈ l₁, ¬ S z := by
  classical
  induction p with
  | nil => simp at hx
  | cons a r ih =>
    by_cases ha : S a
    · exact ⟨[], a, r, rfl, ha, by simp⟩
    · have hxr : x ∈ r := by
        rcases List.mem_cons.mp hx with rfl | h
        · exact (ha hS).elim
        · exact h
      obtain ⟨l₁, y, l₂, rfl, hy, hl⟩ := ih hxr
      refine ⟨a :: l₁, y, l₂, rfl, hy, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ha
      · exact hl z hz

private theorem exists_pred {a b x : V} {p : List V} (hp : IsPath G a b p) (hx : x ∈ p)
    (hxa : x ≠ a) : ∃ c ∈ p, G.Adj c x := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx
  cases l₁ using List.reverseRecOn with
  | nil =>
    have := hp.2.1
    simp only [List.nil_append, List.head?_cons, Option.some.injEq] at this
    exact (hxa this).elim
  | append_singleton m c _ =>
    refine ⟨c, by simp, ?_⟩
    have hc := hp.1
    rw [List.append_assoc, List.singleton_append] at hc
    have h2 : (c :: x :: l₂).IsChain G.Adj := hc.right_of_append
    exact (List.isChain_cons.mp h2).1 x rfl

end Lemmas

section Extension

variable {G : Digraph V} {s t : V}

open Classical in
/-- **Cutnode sequences along any path.** Let `G` be a digraph with no directed cycle and `p`
an `a`-`b` path of `G`. Then the sequence of `a`-`b` cutnodes is the sublist of `p` formed by
the `a`-`b` cutnodes.

Source: F. Sena, R. Rizzi and A. I. Tomescu, *Safe Sequences via Dominators in DAGs for
Path-Covering Problems*, ESA 2025; arXiv:2411.03871v4, Section 2 (Graphs: the nodes of a
sequence contained in a path appear in the order of the path). -/
theorem cutnodeSeq_eq_filter (hG : G.IsAcyclic) {a b : V} {p : List V}
    (hp : IsPath G a b p) :
    cutnodeSeq G a b = p.filter fun x => decide (IsCutnode G a b x) := by
  unfold cutnodeSeq
  split_ifs with h
  · have hq := Classical.choose_spec h
    refine List.Perm.eq_of_pairwise (le := TransGen G.Adj) ?_ (hq.pairwise.filter _)
      (hp.pairwise.filter _) ?_
    · intro x y _ _ hxy hyx
      exact (hG x (hxy.trans hyx)).elim
    · rw [List.perm_ext_iff_of_nodup ((nodup_of_pairwise hG hq.pairwise).filter _)
        ((nodup_of_pairwise hG hp.pairwise).filter _)]
      intro x
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h' => ⟨h'.2 p hp, h'.2⟩, fun h' => ⟨h'.2 _ hq, h'.2⟩⟩
  · exact (h ⟨p, hp⟩).elim

open Classical in
/-- **Extensions along any path.** Let `G` be an `s`-`t` DAG, `p` an `s`-`t` path of `G` and
`v` a node on `p`. Then the extension of `v` is the sublist of `p` formed by the nodes that are
`s`-`v` cutnodes or `v`-`t` cutnodes.

Source: F. Sena, R. Rizzi and A. I. Tomescu, *Safe Sequences via Dominators in DAGs for
Path-Covering Problems*, ESA 2025; arXiv:2411.03871v4, Section 3.1 (extension) and
Remark 1. -/
theorem extension_eq_filter (hG : IsSTDAG G s t) {p : List V} {v : V}
    (hp : IsPath G s t p) (hv : v ∈ p) :
    extension G s t v =
      p.filter fun x => decide (IsCutnode G s v x ∨ IsCutnode G v t x) := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hv
  have h1 := hp.of_append.1
  have h2 := hp.of_append.2
  have hpw := hp.pairwise
  rw [extension, cutnodeSeq_eq_filter hG.isAcyclic h1, cutnodeSeq_eq_filter hG.isAcyclic h2]
  have hvv : IsCutnode G s v v := isCutnode_right
  have hvv' : IsCutnode G v t v := isCutnode_left
  rw [List.filter_append, List.filter_append, List.filter_cons, List.filter_cons,
    List.filter_cons]
  simp only [hvv, hvv', true_or, decide_true, ↓reduceIte, List.filter_nil, List.tail_cons,
    List.append_assoc, List.singleton_append]
  congr 1
  · refine List.filter_congr fun x hx => ?_
    have hxv : TransGen G.Adj x v :=
      (List.pairwise_append.mp hpw).2.2 x hx v List.mem_cons_self
    have : ¬ IsCutnode G v t x := fun hc =>
      hG.isAcyclic x (hxv.trans_left (hc.reach (hG.reach_sink v)).1)
    simp [this]
  · congr 1
    refine List.filter_congr fun x hx => ?_
    have hvx : TransGen G.Adj v x :=
      List.rel_of_pairwise_cons (List.pairwise_append.mp hpw).2.1 hx
    have : ¬ IsCutnode G s v x := fun hc =>
      hG.isAcyclic v (hvx.trans_left (hc.reach (hG.reach_source v)).2)
    simp [this]

private theorem exists_path_through (hG : IsSTDAG G s t) (v : V) :
    ∃ p, IsPath G s t p ∧ v ∈ p := by
  obtain ⟨a, ha⟩ := exists_isPath (hG.reach_source v)
  obtain ⟨b, hb⟩ := exists_isPath (hG.reach_sink v)
  exact ⟨a ++ b.tail, ha.append hb, List.mem_append_left _ ha.last_mem⟩

/-- **Members of an extension.** Let `G` be an `s`-`t` DAG and `v` a node. Then a node `x` lies
in the extension of `v` exactly when `x` is an `s`-`v` cutnode or a `v`-`t` cutnode.

Source: F. Sena, R. Rizzi and A. I. Tomescu, *Safe Sequences via Dominators in DAGs for
Path-Covering Problems*, ESA 2025; arXiv:2411.03871v4, Section 3.1 (extension). -/
theorem mem_extension (hG : IsSTDAG G s t) {v x : V} :
    x ∈ extension G s t v ↔ IsCutnode G s v x ∨ IsCutnode G v t x := by
  classical
  obtain ⟨p, hp, hv⟩ := exists_path_through hG v
  rw [extension_eq_filter hG hp hv, List.mem_filter, decide_eq_true_eq]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hv
  rcases h with h | h
  · have := h _ hp.of_append.1
    simp only [List.mem_append, List.mem_cons] at this ⊢
    tauto
  · have := h _ hp.of_append.2
    simp only [List.mem_append, List.mem_cons] at this ⊢
    tauto

private theorem extension_sublist (hG : IsSTDAG G s t) {p : List V} {v : V}
    (hp : IsPath G s t p) (hv : v ∈ p) : extension G s t v <+ p := by
  classical
  rw [extension_eq_filter hG hp hv]
  exact List.filter_sublist

private theorem extension_pairwise (hG : IsSTDAG G s t) (v : V) :
    (extension G s t v).Pairwise (TransGen G.Adj) := by
  obtain ⟨p, hp, hv⟩ := exists_path_through hG v
  exact hp.pairwise.sublist (extension_sublist hG hp hv)

end Extension

section Safety

variable {G : Digraph V} {s t : V}

/-- **Characterization of safe sequences for covers of a node set.** Let `G` be an `s`-`t` DAG,
`C` a set of nodes and `X` a list of nodes. The following are equivalent: `X` is safe for
`C`-path covers; some node `u ∈ C` has every `s`-`t` path through `u` containing `X` as a
sublist; `X` is a sublist of the extension of some node `v ∈ C`.

Source: F. Sena, R. Rizzi and A. I. Tomescu, *Safe Sequences via Dominators in DAGs for
Path-Covering Problems*, ESA 2025; arXiv:2411.03871v4, Appendix A, Theorem 5. -/
theorem isSafeFor_tfae (hG : IsSTDAG G s t) (C : Set V) (X : List V) :
    List.TFAE [IsSafeFor G s t C X,
      ∃ u ∈ C, ∀ p, IsPath G s t p → u ∈ p → X <+ p,
      ∃ v ∈ C, X <+ extension G s t v] := by
  tfae_have 1 → 2 := by
    intro hX
    by_contra h
    push Not at h
    choose f hf using h
    classical
    let g : V → List V := fun u => if hu : u ∈ C then f u hu else []
    have hcover : IsPathCoverOf G s t C (g '' C) := by
      refine ⟨?_, fun v hv => ⟨g v, ⟨v, hv, rfl⟩, ?_⟩⟩
      · rintro p ⟨u, hu, rfl⟩
        simpa [g, hu] using (hf u hu).1
      · simpa [g, hv] using (hf v hv).2.1
    obtain ⟨p, ⟨u, hu, rfl⟩, hXp⟩ := hX _ hcover
    exact (hf u hu).2.2 (by simpa [g, hu] using hXp)
  tfae_have 2 → 3 := by
    rintro ⟨u, hu, hX⟩
    refine ⟨u, hu, ?_⟩
    obtain ⟨p, hp, hup⟩ := exists_path_through hG u
    have hXp := hX p hp hup
    refine sublist_of_subset hG.isAcyclic (hp.pairwise.sublist hXp)
      (extension_pairwise hG u) ?_
    intro x hx
    rw [mem_extension hG]
    by_contra hn
    push Not at hn
    obtain ⟨a, ha, hxa⟩ := exists_avoid hn.1
    obtain ⟨b, hb, hxb⟩ := exists_avoid hn.2
    have hab := ha.append hb
    have hx' := (hX _ hab (List.mem_append_left _ ha.last_mem)).subset hx
    rcases List.mem_append.mp hx' with h | h
    · exact hxa h
    · exact hxb (List.mem_of_mem_tail h)
  tfae_have 3 → 1 := by
    rintro ⟨v, hv, hX⟩ P hP
    obtain ⟨p, hpP, hvp⟩ := hP.2 v hv
    exact ⟨p, hpP, hX.trans (extension_sublist hG (hP.1 p hpP) hvp)⟩
  tfae_finish

/-- **Characterization of safe sequences.** Let `G` be an `s`-`t` DAG and `X` a list of nodes.
The following are equivalent: `X` is safe for path covers; some node `u` has every `s`-`t`
path through `u` containing `X` as a sublist; `X` is a sublist of the extension of some node
`v`: the sequence of `s`-`v` cutnodes followed by the sequence of `v`-`t` cutnodes without
its first entry, which repeats `v`, so that `v` is kept once.

Source: F. Sena, R. Rizzi and A. I. Tomescu, *Safe Sequences via Dominators in DAGs for
Path-Covering Problems*, ESA 2025; arXiv:2411.03871v4, Section 1.1, Theorem 1 (proof in
Section 3.1). -/
theorem isSafe_tfae (hG : IsSTDAG G s t) (X : List V) :
    List.TFAE [IsSafe G s t X,
      ∃ u, ∀ p, IsPath G s t p → u ∈ p → X <+ p,
      ∃ v, X <+ extension G s t v] := by
  simpa [IsSafe] using isSafeFor_tfae hG Set.univ X

private theorem isSafe_extension (hG : IsSTDAG G s t) (v : V) :
    IsSafe G s t (extension G s t v) :=
  ((isSafe_tfae hG (extension G s t v)).out 1 3).mpr
    (⟨v, List.Sublist.refl _⟩ : ∃ w, extension G s t v <+ extension G s t w)

/-- **Extensions of common leaves are maximal safe.** Let `G` be an `s`-`t` DAG and `u` a node
that is a leaf of both the `s`-dominator tree and the `t`-dominator tree. Then the extension of
`u` is a maximal safe sequence.

Source: F. Sena, R. Rizzi and A. I. Tomescu, *Safe Sequences via Dominators in DAGs for
Path-Covering Problems*, ESA 2025; arXiv:2411.03871v4, Section 3.3, Theorem 4, proof of the
implication from leaves to maximality. -/
theorem isMaximalSafe_extension_of_leaf (hG : IsSTDAG G s t) {u : V}
    (hs : IsSourceDomLeaf G s u) (ht : IsSinkDomLeaf G t u) :
    IsMaximalSafe G s t (extension G s t u) := by
  refine ⟨isSafe_extension hG u, fun Y hY hsub => ?_⟩
  obtain ⟨v, hYv⟩ := ((isSafe_tfae hG Y).out 1 3).mp hY
  have hu : u ∈ extension G s t v :=
    hYv.subset (hsub.subset ((mem_extension hG).mpr (Or.inl isCutnode_right)))
  have hvu : v = u := by
    rcases (mem_extension hG).mp hu with h | h
    · exact hs v h
    · exact ht v h
  subst hvu
  exact hYv.antisymm hsub

private theorem exists_child (hG : IsSTDAG G s t) {u x : V} (hxu : IsCutnode G s x u)
    (hne : x ≠ u) :
    ∃ z, IsCutnode G s z u ∧ z ≠ u ∧ (∀ y, IsCutnode G s z y → y ≠ z → IsCutnode G s u y) ∧
      ReflTransGen G.Adj z x := by
  obtain ⟨p, hp⟩ := exists_isPath (hxu.reach (hG.reach_source x)).2
  obtain ⟨l₁, z, l₂, rfl, ⟨hz, hzu⟩, hfirst⟩ :=
    exists_first (fun y => IsCutnode G s y u ∧ y ≠ u) hp.last_mem ⟨hxu, hne⟩
  have hp1 := hp.of_append.1
  have hp2 := hp.of_append.2
  refine ⟨z, hz, hzu, ?_, hp2.reflTransGen⟩
  intro y hzy hyz
  by_contra hsu
  obtain ⟨a, ha, hya⟩ := exists_avoid hsu
  have hb := ha.append hp1
  have hyb := hzy _ hb
  rcases List.mem_append.mp hyb with h | h
  · exact hya h
  have hy1 : y ∈ l₁ ++ [z] := List.mem_of_mem_tail h
  have hyl : y ∈ l₁ := by
    rcases List.mem_append.mp hy1 with h' | h'
    · exact h'
    · exact (hyz (List.mem_singleton.mp h')).elim
  apply hfirst y hyl
  refine ⟨fun c hc => ?_, fun e => hya (by rw [e]; exact ha.last_mem)⟩
  by_contra huc
  obtain ⟨m₁, m₂, hm⟩ := List.append_of_mem hy1
  rw [hm] at hp1
  have hyz' := hp1.of_append.2
  have hd := hc.append hyz'
  have hud := hz _ hd
  rcases List.mem_append.mp hud with h' | h'
  · exact huc h'
  · have hyu := (hyz'.reach (List.mem_of_mem_tail h')).1
    have huy := (hp1.reach (x := y) (by simp)).1
    exact hya (by rw [eq_of_reach hG.isAcyclic hyu huy]; exact ha.last_mem)

private theorem cut_of_child (hG : IsSTDAG G s t) {u z w : V} (hzu : IsCutnode G s z u)
    (himm : ∀ y, IsCutnode G s z y → y ≠ z → IsCutnode G s u y)
    (hw : IsCutnode G u t w) (hwu : w ≠ u) : IsCutnode G z t w := by
  intro q hq
  by_contra hwq
  have hnot : ¬ IsCutnode G u z w := by
    intro huzw
    have hszw : IsCutnode G s z w := by
      intro b hb
      obtain ⟨b₁, b₂, rfl⟩ := List.append_of_mem (hzu b hb)
      have := huzw _ hb.of_append.2
      simp only [List.mem_append, List.mem_cons] at this ⊢
      tauto
    have hwz : w ≠ z := fun e => hwq (e ▸ hq.head_mem)
    have hsuw := himm w hszw hwz
    exact hwu (eq_of_reach hG.isAcyclic (hsuw.reach (hG.reach_source u)).2
      (hw.reach (hG.reach_sink u)).1)
  obtain ⟨r, hr, hwr⟩ := exists_avoid hnot
  rcases List.mem_append.mp (hw _ (hr.append hq)) with h | h
  · exact hwr h
  · exact hwq (List.mem_of_mem_tail h)

private theorem sourceLeaf_of_isMaximalSafe (hG : IsSTDAG G s t) (hc : IsCompressed G) {u : V}
    (hmax : IsMaximalSafe G s t (extension G s t u)) : IsSourceDomLeaf G s u := by
  intro v hvu
  by_contra hne
  have hA := hG.isAcyclic
  have hut : u ≠ t := by
    rintro rfl
    exact hne (eq_of_reach hA (hG.reach_sink v) (hvu.reach (hG.reach_source v)).2)
  -- the immediate `t`-dominator `w` of `u`
  obtain ⟨p₀, hp₀⟩ := exists_isPath (hG.reach_sink u)
  obtain ⟨l₁, w, l₂, rfl, ⟨hwc, hwu⟩, hfirst⟩ :=
    exists_first (fun y => IsCutnode G u t y ∧ y ≠ u) hp₀.last_mem
      ⟨isCutnode_right, fun e => hut e.symm⟩
  have hpw := hp₀.of_append.1
  have hw : ∀ y, IsCutnode G u t y → y ≠ u → IsCutnode G w t y := by
    intro y hy hyu q hq
    by_contra hyq
    rcases List.mem_append.mp (hy _ (hpw.append hq)) with h | h
    · rcases List.mem_append.mp h with h' | h'
      · exact hfirst y h' ⟨hy, hyu⟩
      · exact hyq ((List.mem_singleton.mp h') ▸ hq.head_mem)
    · exact hyq (List.mem_of_mem_tail h)
  have hwreach : ReflTransGen G.Adj u w := (hwc.reach (hG.reach_sink u)).1
  -- a child `z` of `u` in the `s`-dominator tree other than `w`
  obtain ⟨z₁, hz₁u, hz₁ne, hz₁imm, -⟩ := exists_child hG hvu hne
  have hz : ∃ z, IsCutnode G s z u ∧ z ≠ u ∧
      (∀ y, IsCutnode G s z y → y ≠ z → IsCutnode G s u y) ∧ z ≠ w := by
    by_cases hz₁w : z₁ = w
    · subst hz₁w
      by_contra hall
      push Not at hall
      have hin : ∀ x, G.Adj x z₁ → x = u := by
        intro x hxw
        by_contra hxu
        have hDx : IsCutnode G s x u := by
          intro b hb
          have := hz₁u _ (hb.append (isPath_pair hxw))
          simp only [List.tail_cons, List.mem_append, List.mem_singleton] at this
          rcases this with h | h
          · exact h
          · exact (hz₁ne h.symm).elim
        obtain ⟨z, hzu', hzne, hzimm, hzx⟩ := exists_child hG hDx hxu
        have := hall z hzu' hzne hzimm
        subst this
        exact hA _ (TransGen.tail' hzx hxw)
      have huw : G.Adj u z₁ := by
        rcases Relation.ReflTransGen.cases_tail (hG.reach_source z₁) with h | ⟨c, -, hcw⟩
        · exact (hwu (h.trans (eq_of_reach hA (h ▸ hwreach) (hG.reach_source u)).symm)).elim
        · exact hin c hcw ▸ hcw
      have hout : ∀ y, G.Adj u y → y = z₁ := by
        intro y huy
        by_contra hyw
        obtain ⟨q, hq⟩ := exists_isPath (hG.reach_sink y)
        have hm := hwc _ ((isPath_pair huy).append hq)
        simp only [List.cons_append, List.mem_cons] at hm
        have hwq : z₁ ∈ q := by
          rcases hm with h | h | h
          · exact (hwu h).elim
          · exact (hyw h.symm).elim
          · exact List.mem_of_mem_tail h
        obtain ⟨c, hcq, hcw⟩ := exists_pred hq hwq (fun e => hyw e.symm)
        have hcu := hin c hcw
        subst hcu
        exact hA _ (TransGen.head' huy (hq.reach hcq).1)
      exact hc u z₁ huw ⟨fun y => ⟨hout y, fun e => e ▸ huw⟩,
        fun x => ⟨hin x, fun e => e ▸ huw⟩⟩
    · exact ⟨z₁, hz₁u, hz₁ne, hz₁imm, hz₁w⟩
  obtain ⟨z, hzu, hzne, hzimm, hzw⟩ := hz
  have hztw : IsCutnode G z t w := cut_of_child hG hzu hzimm hwc hwu
  have hsub : extension G s t u ⊆ extension G s t z := by
    intro x hx
    rw [mem_extension hG] at hx ⊢
    rcases hx with h | h
    · exact Or.inl (hzu.trans_source h)
    · by_cases hxu : x = u
      · subst hxu; exact Or.inl hzu
      · exact Or.inr (hztw.trans_sink (hw x h hxu))
  have hzz : z ∈ extension G s t z := (mem_extension hG).mpr (Or.inl isCutnode_right)
  have hzn : z ∉ extension G s t u := by
    rw [mem_extension hG]
    rintro (h | h)
    · exact hzne (eq_of_reach hA (h.reach (hG.reach_source u)).2
        (hzu.reach (hG.reach_source z)).2)
    · have hwz := hw z h hzne
      exact hzw (eq_of_reach hA (hztw.reach (hG.reach_sink z)).1
        (hwz.reach (hG.reach_sink w)).1)
  have hsl := sublist_of_subset hA (extension_pairwise hG u) (extension_pairwise hG z) hsub
  have heq := hmax.2 _ (isSafe_extension hG z) hsl
  exact hzn (heq ▸ hzz)

/-- The digraph with every arc reversed. -/
private def rev (G : Digraph V) : Digraph V where
  Adj a b := G.Adj b a

private theorem IsPath.rev {a b : V} {p : List V} (hp : IsPath G a b p) :
    IsPath (rev G) b a p.reverse := by
  refine ⟨?_, by simpa using hp.2.2, by simpa using hp.2.1⟩
  rw [List.isChain_reverse]
  exact hp.1

private theorem rev_rev : rev (rev G) = G := rfl

private theorem isCutnode_rev {a b x : V} : IsCutnode (rev G) b a x ↔ IsCutnode G a b x := by
  constructor
  · intro h p hp
    simpa using h _ hp.rev
  · intro h p hp
    have := h _ (rev_rev (G := G) ▸ hp.rev)
    simpa using this

private theorem isSTDAG_rev (hG : IsSTDAG G s t) : IsSTDAG (rev G) t s where
  isAcyclic v hv := hG.isAcyclic v (Relation.transGen_swap.mp hv)
  reach_source v := Relation.reflTransGen_swap.mpr (hG.reach_sink v)
  reach_sink v := Relation.reflTransGen_swap.mpr (hG.reach_source v)

private theorem isCompressed_rev (hc : IsCompressed G) : IsCompressed (rev G) := by
  intro u v huv ⟨h1, h2⟩
  exact hc v u huv ⟨fun w => h2 w, fun w => h1 w⟩

private theorem isSafe_rev {X : List V} (hX : IsSafe G s t X) :
    IsSafe (rev G) t s X.reverse := by
  intro P hP
  have hP' : IsPathCoverOf G s t Set.univ (List.reverse '' P) := by
    refine ⟨?_, fun v _ => ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact rev_rev (G := G) ▸ (hP.1 p hp).rev
    · obtain ⟨p, hp, hvp⟩ := hP.2 v trivial
      exact ⟨p.reverse, ⟨p, hp, rfl⟩, List.mem_reverse.mpr hvp⟩
  obtain ⟨_, ⟨p, hp, rfl⟩, hXp⟩ := hX _ hP'
  exact ⟨p, hp, by simpa using List.reverse_sublist.mpr hXp⟩

private theorem extension_rev (hG : IsSTDAG G s t) (u : V) :
    extension (rev G) t s u = (extension G s t u).reverse := by
  classical
  obtain ⟨p, hp, hu⟩ := exists_path_through hG u
  rw [extension_eq_filter (isSTDAG_rev hG) hp.rev (List.mem_reverse.mpr hu),
    extension_eq_filter hG hp hu, ← List.filter_reverse]
  refine List.filter_congr fun x _ => ?_
  simp only [isCutnode_rev, or_comm]

private theorem sinkLeaf_of_isMaximalSafe (hG : IsSTDAG G s t) (hc : IsCompressed G) {u : V}
    (hmax : IsMaximalSafe G s t (extension G s t u)) : IsSinkDomLeaf G t u := by
  have hG' := isSTDAG_rev hG
  have hmax' : IsMaximalSafe (rev G) t s (extension (rev G) t s u) := by
    rw [extension_rev hG]
    refine ⟨isSafe_rev hmax.1, fun Y hY hsub => ?_⟩
    have hY' : IsSafe G s t Y.reverse := by
      exact isSafe_rev (G := rev G) hY
    have := hmax.2 _ hY' (by simpa using List.reverse_sublist.mpr hsub)
    simpa using congrArg List.reverse this
  intro v hv
  exact sourceLeaf_of_isMaximalSafe hG' (isCompressed_rev hc) hmax' v (isCutnode_rev.mpr hv)

/-- **Characterization of maximal safe sequences.** Let `G` be an `s`-`t` DAG with no arc `uv`
such that `v` is the only out-neighbour of `u` and `u` the only in-neighbour of `v`, and let
`u` be a node. Then the extension of `u` is a maximal safe sequence if and only if `u` is a
leaf of both the `s`-dominator tree and the `t`-dominator tree.

Source: F. Sena, R. Rizzi and A. I. Tomescu, *Safe Sequences via Dominators in DAGs for
Path-Covering Problems*, ESA 2025; arXiv:2411.03871v4, Section 3.3, Theorem 4. -/
theorem isMaximalSafe_extension_iff (hG : IsSTDAG G s t) (hc : IsCompressed G) (u : V) :
    IsMaximalSafe G s t (extension G s t u) ↔
      IsSourceDomLeaf G s u ∧ IsSinkDomLeaf G t u :=
  ⟨fun h => ⟨sourceLeaf_of_isMaximalSafe hG hc h, sinkLeaf_of_isMaximalSafe hG hc h⟩,
    fun h => isMaximalSafe_extension_of_leaf hG h.1 h.2⟩

/-- **Distinct common leaves have distinct extensions.** Let `G` be an `s`-`t` DAG and `u`, `u'`
nodes such that `u'` is a leaf of both the `s`-dominator tree and the `t`-dominator tree. If
the extensions of `u` and `u'` are equal, then `u = u'`.

Source: F. Sena, R. Rizzi and A. I. Tomescu, *Safe Sequences via Dominators in DAGs for
Path-Covering Problems*, ESA 2025; arXiv:2411.03871v4, Section 3.3, proof of Theorem 3. -/
theorem extension_injective_of_leaf (hG : IsSTDAG G s t) {u u' : V}
    (hs : IsSourceDomLeaf G s u') (ht : IsSinkDomLeaf G t u')
    (h : extension G s t u = extension G s t u') : u = u' := by
  have hu' : u' ∈ extension G s t u :=
    h ▸ (mem_extension hG).mpr (Or.inl isCutnode_right)
  rcases (mem_extension hG).mp hu' with h' | h'
  · exact hs u h'
  · exact ht u h'

/-- **Maximal safe sequences are the extensions of common leaves.** Let `G` be an `s`-`t` DAG
with no arc `uv` such that `v` is the only out-neighbour of `u` and `u` the only in-neighbour
of `v`. Then a list `X` is a maximal safe sequence if and only if `X` is the extension of a
node that is a leaf of both the `s`-dominator tree and the `t`-dominator tree.

Source: F. Sena, R. Rizzi and A. I. Tomescu, *Safe Sequences via Dominators in DAGs for
Path-Covering Problems*, ESA 2025; arXiv:2411.03871v4, Section 3.3, Theorem 4 and proof of
Theorem 3. -/
theorem isMaximalSafe_iff_exists_leaf (hG : IsSTDAG G s t) (hc : IsCompressed G)
    (X : List V) :
    IsMaximalSafe G s t X ↔
      ∃ u, IsSourceDomLeaf G s u ∧ IsSinkDomLeaf G t u ∧ X = extension G s t u := by
  constructor
  · intro hX
    obtain ⟨v, hXv⟩ := ((isSafe_tfae hG X).out 1 3).mp hX.1
    have heq := hX.2 _ (isSafe_extension hG v) hXv
    subst heq
    exact ⟨v, ((isMaximalSafe_extension_iff hG hc v).mp hX).1,
      ((isMaximalSafe_extension_iff hG hc v).mp hX).2, rfl⟩
  · rintro ⟨u, hs, ht, rfl⟩
    exact isMaximalSafe_extension_of_leaf hG hs ht

end Safety

end MathlibExt.Combinatorics.Digraph.SafeSequences
