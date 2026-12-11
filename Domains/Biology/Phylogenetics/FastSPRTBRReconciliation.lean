/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.LCAReconciliationLcaOptimal
public import MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount
public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Lean.Elab.Tactic.Omega

/-!
# Regrafting, rerooting, and reconciliation scores

A fixed cut leaves two nonempty components. Regraft positions, including the edge above the
remaining root, are indexed by the remaining tree itself. Its parent–child links are NNI moves;
they are not *all* the NNI links. `fourLeaf_triangle` separates these notions using four distinct
gene leaves. The scoring walk needs only the parent–child links.

Gene identifiers need not be species identifiers. A species node can be represented by the set
of species edges on its root path: intersection gives the LCA and cardinality gives depth.
The algorithms take this meet and depth as queries, so they also work with a preprocessed LCA
index. Operation counts are vertex visits, not costs of an arbitrary implementation of a query.

Sources: R. Chaudhary, J. G. Burleigh and O. Eulenstein, *Efficient error correction algorithms
for gene tree reconciliation based on duplication, duplication and loss, and deep coalescence*,
BMC Bioinformatics 13 (Suppl 10), S11 (2012), doi:10.1186/1471-2105-13-S10-S11.
-/

@[expose] public section

namespace Phylogenetics.ReconciliationSearch

open MathlibExt.Biology.Phylogenetics.TreeCount
open MathlibExt.Biology.Phylogenetics.TreeCount.PlaneTree (leaf node)

/-- A full binary tree with a result at *every* vertex, including internal vertices.
Hypotheses: the entries have any common type.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Algorithm 1, preorder traversal. -/
inductive Survey (α : Type*) where
  /-- A terminal result.
  Hypotheses: one value at a leaf.
  Sources: Chaudhary–Burleigh–Eulenstein (2012), Algorithm 1. -/
  | tip (value : α)
  /-- A result at an internal vertex and its two child surveys.
  Hypotheses: one value and exactly two child surveys.
  Sources: Chaudhary–Burleigh–Eulenstein (2012), Algorithm 1. -/
  | fork (value : α) (left right : Survey α)
  deriving DecidableEq

namespace Survey

/-- Read the result at the root, whether a tip or a fork.
Hypotheses: any nonempty survey.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Algorithm 1. -/
def value {α : Type*} : Survey α → α
  | .tip a | .fork a _ _ => a

/-- Apply a function to all results without changing any parent–child links.
Hypotheses: any survey and a function on its entries.
Sources: traversal representation of Algorithm 1 of Chaudhary–Burleigh–Eulenstein (2012). -/
def map {α β : Type*} (f : α → β) : Survey α → Survey β
  | .tip x => .tip (f x)
  | .fork x l r => .fork (f x) (l.map f) (r.map f)

/-- The list of results in root, left, right order.
Hypotheses: any survey.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Algorithm 1, line 6. -/
def preorder {α : Type*} : Survey α → List α
  | .tip x => [x]
  | .fork x l r => x :: (l.preorder ++ r.preorder)

/-- The number of candidate visits: one per vertex, counting repeated scores or candidates.
Hypotheses: any survey.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Lemma 7; exact count derived here. -/
def visits {α : Type*} : Survey α → ℕ
  | .tip _ => 1
  | .fork _ l r => 1 + l.visits + r.visits

/-- Minimum of the nonempty collection of scores, including the score at each internal vertex.
Hypotheses: integer scores, which may be negative.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Problems 1 and 2. -/
def best : Survey ℤ → ℤ
  | .tip x => x
  | .fork x l r => min x (min l.best r.best)

private theorem best_spec (t : Survey ℤ) : t.best ∈ t.preorder ∧ ∀ z ∈ t.preorder, t.best ≤ z := by
  induction t with
  | tip x => simp [best, preorder]
  | fork x l r il ir =>
    simp only [best, preorder, List.mem_cons, List.mem_append]
    constructor
    · rcases le_total l.best r.best with h | h
      · rw [min_eq_left h]
        rcases le_total x l.best with h' | h'
        · exact Or.inl (min_eq_left h')
        · exact Or.inr (Or.inl (by simpa only [min_eq_right h'] using il.1))
      · rw [min_eq_right h]
        rcases le_total x r.best with h' | h'
        · exact Or.inl (min_eq_left h')
        · exact Or.inr (Or.inr (by simpa only [min_eq_right h'] using ir.1))
    · rintro z (rfl | hl | hr)
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans ((min_le_left _ _).trans (il.2 _ hl))
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans (ir.2 _ hr))

/-- Select a child (right for `true`, left for `false`); a tip has none.
Hypotheses: a survey and one direction.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Figure 2(b). -/
def child {α : Type*} (b : Bool) : Survey α → Option (Survey α)
  | .tip _ => none
  | .fork _ l r => some (if b then r else l)

/-- Follow a reversed address: `[]` is the root, and `b :: p` takes one step below `p`,
left for `false` and right for `true`. Descending below a tip returns `none`.
Hypotheses: a survey and a finite list of directions.
Sources: traversal representation of Chaudhary–Burleigh–Eulenstein (2012), Algorithm 1. -/
def atSite {α : Type*} (t : Survey α) : List Bool → Option (Survey α)
  | [] => some t
  | b :: p => (t.atSite p).bind (child b)

/-- The digraph on valid addresses, with an arc precisely when one child step is prepended.
Hypotheses: any survey; invalid addresses are excluded from its vertex type.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Algorithm 1, not Definition 10. -/
def siteGraph {α : Type*} (t : Survey α) : Digraph {p : List Bool // (t.atSite p).isSome} where
  Adj p q := ∃ b : Bool, q.val = b :: p.val

/-- Parent–child regraft positions form a spanning rooted tree: every valid address is
reachable from the root, no arc enters it, and each other address has a unique predecessor.
Hypotheses: any full binary survey, including a single position.
Sources: derived here for the parent–child traversal of Chaudhary–Burleigh–Eulenstein (2012),
Algorithm 1. -/
theorem siteGraph_isRootedTree {α : Type*} (t : Survey α) :
    (siteGraph t).IsRootedTree ⟨[], rfl⟩ := by
  have parent {p : List Bool} {b : Bool} (h : (t.atSite (b :: p)).isSome) :
      (t.atSite p).isSome := by
    cases e : t.atSite p with
    | none => simp [atSite, e] at h
    | some s => rfl
  apply Digraph.isRootedTree_iff.mpr
  refine ⟨?_, ?_, ?_⟩
  · rintro p ⟨b, h⟩
    change ([] : List Bool) = b :: p.val at h
    cases h
  · rintro ⟨p, hp⟩ hn
    cases p with
    | nil => exact (hn rfl).elim
    | cons b p =>
      refine ⟨⟨p, parent hp⟩, ⟨b, rfl⟩, ?_⟩
      rintro q ⟨d, hd⟩
      exact Subtype.ext (List.cons.inj hd).2.symm
  · rintro ⟨p, hp⟩
    induction p with
    | nil => exact .refl
    | cons b p ih => exact (ih (parent hp)).tail ⟨b, rfl⟩

private theorem atSite_append {α : Type*} (t : Survey α) (p q : List Bool) :
    t.atSite (p ++ q) = (t.atSite q).bind (fun s => s.atSite p) := by
  induction p with
  | nil => simp [atSite]
  | cons b p ih => simp only [List.cons_append, atSite, ih, Option.bind_assoc]

private theorem site_of_entry {α : Type*} (t : Survey α) (x : α) (hx : x ∈ t.preorder) :
    ∃ p s, t.atSite p = some s ∧ s.value = x := by
  induction t with
  | tip a =>
    obtain rfl : x = a := by simpa [preorder] using hx
    exact ⟨[], _, rfl, rfl⟩
  | fork a l r il ir =>
    simp only [preorder, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hl | hr
    · exact ⟨[], _, rfl, rfl⟩
    · obtain ⟨p, s, hp, hs⟩ := il hl
      exact ⟨p ++ [false], s, by rw [atSite_append]; exact hp, hs⟩
    · obtain ⟨p, s, hp, hs⟩ := ir hr
      exact ⟨p ++ [true], s, by rw [atSite_append]; exact hp, hs⟩

private theorem preorder_map {α β : Type*} (s : Survey α) (f : α → β) :
    (s.map f).preorder = s.preorder.map f := by
  induction s <;> simp_all [map, preorder]

end Survey

/-- Plug a subtree into a path of sibling frames, innermost first. `false` puts the hole
on the left, `true` on the right. An empty context returns the supplied tree.
Hypotheses: sibling trees and the plugged tree have the same leaf-label type.
Sources: context form of Chaudhary–Burleigh–Eulenstein (2012), Definitions 6–8. -/
def plug {α : Type*} : List (Bool × PlaneTree α) → PlaneTree α → PlaneTree α
  | [], t => t
  | (b, s) :: c, t => plug c (if b then node s t else node t s)

/-- Regraft `v` above every vertex of the residual `t`. The root entry puts `v` above `t`;
the two recursive calls put it inside either child. The surrounding context is unchanged.
Hypotheses: two nonempty gene-tree components and a (possibly empty) sibling context.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Definition 7 and Algorithm 1. -/
def grafts {α : Type*}
    (v : PlaneTree α) (c : List (Bool × PlaneTree α)) : PlaneTree α → Survey (PlaneTree α)
  | leaf a => .tip (plug c (node v (leaf a)))
  | node l r => .fork (plug c (node v (node l r)))
      (grafts v ((false, r) :: c) l) (grafts v ((true, l) :: c) r)

/-- Root-preserving, unordered labelled topology recorded by its vertex clusters. Each cluster
retains its multiset of gene identifiers; ordering the children has no effect.
Hypotheses: equality of gene labels is decidable; labels identify leaves when comparing
phylogenetic topologies (species labels may repeat in the separate reconciliation map).
Sources: Chaudhary–Burleigh–Eulenstein (2012), basic notation, tree isomorphism. -/
def clades {α : Type*} [DecidableEq α] : PlaneTree α → Finset (Multiset α)
  | leaf a => {{a}}
  | node l r => insert (l.leaves + r.leaves) (clades l ∪ clades r)

/-- One rooted NNI in any context, modulo unordered topology: `u,(l,r)` becomes `(u,l),r`
or `l,(u,r)`. The result graph also permits the reverse move.
Hypotheses: equality of gene labels is decidable; the vertices are clade sets.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Definitions 8–10. -/
def Lift {α : Type*} [DecidableEq α] (x y : Finset (Multiset α)) : Prop :=
  ∃ (c : List (Bool × PlaneTree α)) (u l r : PlaneTree α),
    x = clades (plug c (node u (node l r))) ∧
      (y = clades (plug c (node (node u l) r)) ∨ y = clades (plug c (node l (node u r))))

/-- The full, undirected NNI graph on the distinct unordered topologies in a candidate survey.
Hypotheses: decidable equality of gene identifiers; use distinct identifiers for distinct leaves.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Definitions 8–10. -/
def nniGraph {α : Type*} [DecidableEq α] (s : Survey (PlaneTree α)) :
    SimpleGraph {x // x ∈ (s.map clades).preorder} :=
  SimpleGraph.fromRel fun x y => Lift x.val y.val

/-- Each parent–child edge of the regraft traversal is a single NNI lift (before removing
self-loops for indistinguishable labels). The condition recurses through both child surveys.
Hypotheses: a survey of labelled trees and decidable gene identifiers.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Figure 2(b) and Algorithm 1. -/
def NniTraversal {α : Type*} [DecidableEq α] : Survey (PlaneTree α) → Prop
  | .tip _ => True
  | .fork t l r => Lift (clades t) (clades l.value) ∧ Lift (clades t) (clades r.value) ∧
      NniTraversal l ∧ NniTraversal r

private theorem grafts_value {α : Type*} (v t : PlaneTree α) (c : List (Bool × PlaneTree α)) :
    (grafts v c t).value = plug c (node v t) := by cases t <;> rfl

/-- Every edge used by the spanning traversal is an NNI lift.
Hypotheses: any nonempty components `v,t`, a surrounding context `c`, and decidable labels.
Sources: derived from Chaudhary–Burleigh–Eulenstein (2012), Definitions 7–8 and Figure 2(b). -/
theorem grafts_nniTraversal {α : Type*}
    [DecidableEq α] (v t : PlaneTree α) (c : List (Bool × PlaneTree α)) :
    NniTraversal (grafts v c t) := by
  induction t generalizing c with
  | leaf a => trivial
  | node l r il ir =>
    simp only [grafts, NniTraversal, grafts_value]
    exact ⟨⟨c, v, l, r, rfl, Or.inl rfl⟩, ⟨c, v, l, r, rfl, Or.inr rfl⟩, il _, ir _⟩

/-- The parent–child tree spans the complete fixed-cut neighborhood: every unordered topology
in that neighborhood is the value of a valid site, and every traversal edge is an NNI lift.
The tree is on regraft *positions*, not on every pair of topologies at distance one.
Hypotheses: full binary components `v,t` and decidable gene identifiers.
Sources: corrected traversal statement derived from Chaudhary–Burleigh–Eulenstein (2012),
Definitions 7–10 and Algorithm 1. -/
theorem regraft_spanning {α : Type*} [DecidableEq α] (v t : PlaneTree α) :
    let s := grafts v [] t
    s.siteGraph.IsRootedTree ⟨[], rfl⟩ ∧ NniTraversal s ∧
      ∀ x ∈ (s.map clades).preorder, ∃ p u, s.atSite p = some u ∧ clades u.value = x := by
  refine ⟨Survey.siteGraph_isRootedTree _, grafts_nniTraversal _ _ _, ?_⟩
  intro x hx
  rw [Survey.preorder_map, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨p, u, hp, hu⟩ := Survey.site_of_entry _ _ hy
  exact ⟨p, u, hp, congrArg clades hu⟩

private theorem clade_le {α : Type*} [DecidableEq α] (t : PlaneTree α) {q : Multiset α}
    (hq : q ∈ clades t) : q ≤ t.leaves := by
  induction t with
  | leaf a => exact (Finset.mem_singleton.mp hq).le
  | node l r il ir =>
    rcases Finset.mem_insert.mp hq with h | h
    · exact h.le
    · rcases Finset.mem_union.mp h with h | h
      · exact (il h).trans (Multiset.le_add_right _ _)
      · exact (ir h).trans (Multiset.le_add_left _ _)

-- The least clade strictly above the entire pruned clade remembers its sister subtree.
private def FirstClade {α : Type*} (m q : Multiset α) (h : Finset (Multiset α)) : Prop :=
  m < q ∧ q ∈ h ∧ ∀ w ∈ h, m < w → q ≤ w

private noncomputable def sisterKey {α : Type*} (m : Multiset α) (h : Finset (Multiset α)) :
    Multiset α := by
  classical
  exact if e : ∃ u, FirstClade m (m + u) h then e.choose else 0

private theorem sisterKey_eq {α : Type*} (m u : Multiset α) (h : Finset (Multiset α))
    (hu : FirstClade m (m + u) h) : sisterKey m h = u := by
  classical
  have ex : ∃ a, FirstClade m (m + a) h := ⟨u, hu⟩
  rw [sisterKey, dite_eq_left ex]
  have hc := ex.choose_spec
  exact add_left_cancel (le_antisymm (hc.2.2 _ hu.2.1 hu.1) (hu.2.2 _ hc.2.1 hc.1))

private theorem first_at_graft {α : Type*} [DecidableEq α] (v t : PlaneTree α) {x : α}
    (hx : x ∈ v.leaves) (ht : x ∉ t.leaves) :
    FirstClade v.leaves (v.leaves + t.leaves) (clades (node v t)) := by
  refine ⟨lt_of_le_of_ne (Multiset.le_add_right _ _) ?_, Finset.mem_insert_self _ _, ?_⟩
  · intro he
    have he' := congrArg Multiset.card he
    have hn := t.leaves_ne_zero
    simp only [Multiset.card_add] at he'
    exact hn (Multiset.card_eq_zero.mp (by omega))
  · intro w hw hlt
    rcases Finset.mem_insert.mp hw with rfl | h
    · rfl
    · rcases Finset.mem_union.mp h with hv | hr
      · exact ((hlt.not_ge) (clade_le v hv)).elim
      · exact (ht (Multiset.mem_of_le (hlt.le.trans (clade_le t hr)) hx)).elim

private theorem first_plug {α : Type*} [DecidableEq α] {m q : Multiset α} {x : α} (hm : x ∈ m)
    (c : List (Bool × PlaneTree α)) (hc : ∀ s ∈ c, x ∉ s.2.leaves) (t : PlaneTree α)
    (hq : FirstClade m q (clades t)) : FirstClade m q (clades (plug c t)) := by
  induction c generalizing t with
  | nil => exact hq
  | cons a c ih =>
    obtain ⟨b, s⟩ := a
    have hs := hc (b, s) (by simp)
    apply ih (fun _ h => hc _ (List.mem_cons_of_mem _ h))
    have imposs (w : Multiset α) (hw : w ∈ clades s) (h : m < w) : q ≤ w :=
      (hs (Multiset.mem_of_le (h.le.trans (clade_le s hw)) hm)).elim
    have hle := clade_le t hq.2.1
    cases b with
    | false =>
      refine ⟨hq.1, Finset.mem_insert_of_mem (Finset.mem_union_left _ hq.2.1), ?_⟩
      intro w hw hw'
      rcases Finset.mem_insert.mp hw with rfl | h
      · exact hle.trans (Multiset.le_add_right _ _)
      · exact (Finset.mem_union.mp h).elim (fun hh => hq.2.2 _ hh hw') (fun hh => imposs _ hh hw')
    | true =>
      refine ⟨hq.1, Finset.mem_insert_of_mem (Finset.mem_union_right _ hq.2.1), ?_⟩
      intro w hw hw'
      rcases Finset.mem_insert.mp hw with rfl | h
      · exact hle.trans (Multiset.le_add_left _ _)
      · exact (Finset.mem_union.mp h).elim (fun hh => imposs _ hh hw') (fun hh => hq.2.2 _ hh hw')

private def siteKeys {α : Type*} : PlaneTree α → List (Multiset α)
  | leaf a => [{a}]
  | node l r => (l.leaves + r.leaves) :: (siteKeys l ++ siteKeys r)

private theorem siteKeys_spec {α : Type*} (t : PlaneTree α) {q : Multiset α} (h : q ∈ siteKeys t) :
    q ≤ t.leaves ∧ q ≠ 0 := by
  induction t with
  | leaf a =>
    obtain rfl : q = {a} := by simpa [siteKeys] using h
    exact ⟨le_rfl, Multiset.singleton_ne_zero _⟩
  | node l r il ir =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨le_rfl, (node l r).leaves_ne_zero⟩
    · rcases List.mem_append.mp h with hl | hr
      · exact ⟨(il hl).1.trans (Multiset.le_add_right _ _), (il hl).2⟩
      · exact ⟨(ir hr).1.trans (Multiset.le_add_left _ _), (ir hr).2⟩

private theorem siteKeys_nodup {α : Type*} (t : PlaneTree α) (h : t.leaves.Nodup) :
    (siteKeys t).Nodup := by
  induction t with
  | leaf a => simp [siteKeys]
  | node l r il ir =>
    obtain ⟨hl, hr, hd⟩ := Multiset.nodup_add.mp h
    apply List.nodup_cons.mpr
    refine ⟨?_, List.nodup_append'.mpr ⟨il hl, ir hr, ?_⟩⟩
    · intro he
      have H (s : PlaneTree α) (hh : l.leaves + r.leaves ∈ siteKeys s) :=
        Multiset.card_le_card (siteKeys_spec s hh).1
      have hlp := Nat.pos_of_ne_zero (fun h => l.leaves_ne_zero (Multiset.card_eq_zero.mp h))
      have hrp := Nat.pos_of_ne_zero (fun h => r.leaves_ne_zero (Multiset.card_eq_zero.mp h))
      rcases List.mem_append.mp he with le | ri
      · have := H l le; simp only [Multiset.card_add] at this; omega
      · have := H r ri; simp only [Multiset.card_add] at this; omega
    · intro q hq hrq
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero (siteKeys_spec l hq).2
      exact Multiset.disjoint_left.mp hd (Multiset.mem_of_le (siteKeys_spec l hq).1 hx)
        (Multiset.mem_of_le (siteKeys_spec r hrq).1 hx)

private theorem keys_recover {α : Type*} [DecidableEq α] (v t : PlaneTree α) {x : α}
    (hv : x ∈ v.leaves) (ht : x ∉ t.leaves) (c : List (Bool × PlaneTree α))
    (hc : ∀ s ∈ c, x ∉ s.2.leaves) :
    (((grafts v c t).map clades).preorder.map (sisterKey v.leaves)) = siteKeys t := by
  have top (w : PlaneTree α) (hw : x ∉ w.leaves) (ct : List (Bool × PlaneTree α))
      (hh : ∀ s ∈ ct, x ∉ s.2.leaves) :=
    sisterKey_eq _ _ _ (first_plug hv ct hh _ (first_at_graft v w hv hw))
  induction t generalizing c with
  | leaf a =>
    simp only [grafts, Survey.map, Survey.preorder, List.map_cons, List.map_nil, siteKeys,
      List.cons.injEq, and_true]
    exact top _ ht _ hc
  | node l r il ir =>
    have hl : x ∉ l.leaves := fun h => ht (Multiset.mem_add.mpr (Or.inl h))
    have hr : x ∉ r.leaves := fun h => ht (Multiset.mem_add.mpr (Or.inr h))
    simp only [grafts, Survey.map, Survey.preorder, List.map_cons, List.map_append, siteKeys]
    congr 1
    · exact top _ ht _ hc
    · congr 1
      · apply il hl
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · exact hr
        · exact hc _ hs
      · apply ir hr
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · exact hl
        · exact hc _ hs

/-- Distinct regraft positions represent distinct unordered gene-tree topologies. Combined
with `regraft_spanning`, this rules out a traversal that merely surjects onto its vertices.
Hypotheses: full binary pruned and residual components and decidable gene identifiers; the
combined multiset of identifiers has no repeats. The species labels need not be distinct.
Sources: derived here for Definition 7 of Chaudhary–Burleigh–Eulenstein (2012). -/
theorem regraft_topologies_nodup {α : Type*} [DecidableEq α] (v t : PlaneTree α)
    (h : (v.leaves + t.leaves).Nodup) : (((grafts v [] t).map clades).preorder).Nodup := by
  obtain ⟨_, ht, hd⟩ := Multiset.nodup_add.mp h
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero v.leaves_ne_zero
  apply List.Nodup.of_map (sisterKey v.leaves)
  rw [keys_recover v t hx (Multiset.disjoint_left.mp hd hx) [] (by simp)]
  exact siteKeys_nodup t ht

/-- For `G=(v,(c,(a,b)))`, pruning `v` and regrafting above `(a,b)`, `a`, or `b` gives
three strict neighbors pairwise at graph distance one. Consequently the full NNI graph is
not a tree. The four distinct gene identifiers `0,1,2,3` denote `v,c,a,b`, respectively.
Hypotheses: none beyond these explicit labelled trees; the species tree and scores play no role.
Sources: counterexample derived here using Definitions 7–10 of Chaudhary–Burleigh–Eulenstein
(2012), distinguishing the graph of Definition 10 from the traversal in Algorithm 1. -/
theorem fourLeaf_triangle :
    let v : PlaneTree ℕ := leaf 0
    let c : PlaneTree ℕ := leaf 1
    let a : PlaneTree ℕ := leaf 2
    let b : PlaneTree ℕ := leaf 3
    let r := node c (node a b)
    let s := grafts v [] r
    let g := nniGraph s
    ∃ x y z, x.val = clades (node c (node v (node a b))) ∧
      y.val = clades (node c (node (node v a) b)) ∧ z.val = clades (node c (node a (node v b))) ∧
      clades (node v r) ∉ [x.val, y.val, z.val] ∧
      g.dist x y = 1 ∧ g.dist x z = 1 ∧ g.dist y z = 1 ∧ ¬ g.IsTree := by
  let v : PlaneTree ℕ := leaf 0
  let c : PlaneTree ℕ := leaf 1
  let a : PlaneTree ℕ := leaf 2
  let b : PlaneTree ℕ := leaf 3
  let s := grafts v [] (node c (node a b))
  let x : {k // k ∈ (s.map clades).preorder} := ⟨clades (node c (node v (node a b))), by decide⟩
  let y : {k // k ∈ (s.map clades).preorder} := ⟨clades (node c (node (node v a) b)), by decide⟩
  let z : {k // k ∈ (s.map clades).preorder} := ⟨clades (node c (node a (node v b))), by decide⟩
  have xy : (nniGraph s).Adj x y :=
    ⟨by decide, Or.inl ⟨[(true, c)], v, a, b, rfl, Or.inl rfl⟩⟩
  have xz : (nniGraph s).Adj x z :=
    ⟨by decide, Or.inl ⟨[(true, c)], v, a, b, rfl, Or.inr rfl⟩⟩
  have yz : (nniGraph s).Adj y z :=
    ⟨by decide, Or.inl ⟨[(true, c)], b, v, a, by decide, Or.inl (by decide)⟩⟩
  have dxy := SimpleGraph.dist_eq_one_iff_adj.mpr xy
  have dxz := SimpleGraph.dist_eq_one_iff_adj.mpr xz
  exact ⟨x, y, z, rfl, rfl, rfl, by decide, dxy, dxz, SimpleGraph.dist_eq_one_iff_adj.mpr yz,
    fun h => h.dist_ne_of_adj x yz (dxy.trans dxz.symm)⟩

/-- The three objectives: duplications, duplications plus losses, or deep coalescences.
Hypotheses: comparison with one fixed species tree.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Definitions 3–5. -/
inductive Model where
  /-- Count duplication events.
  Hypotheses: the child and parent LCA images determine an event.
  Sources: Chaudhary–Burleigh–Eulenstein (2012), Definition 3. -/
  | duplication
  /-- Count duplications plus losses.
  Hypotheses: distances count species-tree edges.
  Sources: Chaudhary–Burleigh–Eulenstein (2012), Definition 4. -/
  | duplicationLoss
  /-- Count extra lineages.
  Hypotheses: covered species leaves; subtract the species edge count from the lineage total.
  Sources: Chaudhary–Burleigh–Eulenstein (2012), Definition 5. -/
  | deepCoalescence
  deriving DecidableEq

/-- Local reconciliation cost for children with images `a,b` and parent `p = a ⊓ b`.
Duplication tests equality with either child. Loss is zero if both equal the parent and
otherwise sums the absolute deviations of the two edge distances from one. The local
deep-coalescence contribution is the sum of the distances, before the global offset.
Hypotheses: for species-tree use, meet is LCA (ancestry ordered by root-path inclusion) and
`depth` counts root-path edges. The formula itself is defined on any decidable meet semilattice.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Definitions 1 and 3–5. -/
def localCost {σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (depth : σ → ℕ) (a b : σ) : ℤ :=
  let p := a ⊓ b
  let d : ℤ := if p = a ∨ p = b then 1 else 0
  let da : ℤ := (depth a : ℤ) - depth p
  let db : ℤ := (depth b : ℤ) - depth p
  match k with
  | .duplication => d
  | .duplicationLoss => d + if p = a ∧ p = b then 0 else |da - 1| + |db - 1|
  | .deepCoalescence => da + db

/-- Join two cached components: take the LCA of their images and add their internal costs
and the local cost of their new parent.
Hypotheses: an objective, species depth query and child (image, score) pairs.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Definitions 1 and 3–5. -/
def join {σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (depth : σ → ℕ) (a b : σ × ℤ) : σ × ℤ :=
  (a.1 ⊓ b.1, a.2 + b.2 + localCost k depth a.1 b.1)

/-- Bottom-up LCA image and unnormalized score: leaves have their mapped species and zero
cost, and every internal vertex joins the summaries of its children.
Hypotheses: any full binary gene tree and leaf map `lab`; in a reconciliation, `lab` maps to
species leaves, meet is species LCA, and `depth` counts species-tree edges from the root.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Definitions 1–5 and Algorithm 2. -/
def summary {α σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (depth : σ → ℕ) (lab : α → σ) : PlaneTree α → σ × ℤ
  | leaf a => (lab a, 0)
  | node l r => join k depth (summary k depth lab l) (summary k depth lab r)

/-- Total reconciliation score. Subtract the number of species-tree *edges* for DC only.
Hypotheses: for biological interpretation the leaf map covers the species leaves, `e` is
the species edge count, and meet/depth are the species LCA/root depth queries.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Definitions 1–5, in particular Definition 5. -/
def score {α σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (depth : σ → ℕ) (lab : α → σ) (e : ℕ) (t : PlaneTree α) : ℤ :=
  (summary k depth lab t).2 - (if k = .deepCoalescence then (e : ℤ) else 0)

/-- Cache the image and internal score of every subtree in one bottom-up pass.
Hypotheses: an objective, a species depth query, and a leaf map into a decidable meet semilattice.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Algorithm 1, initialization. -/
def cache {α σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (depth : σ → ℕ) (lab : α → σ) : PlaneTree α → Survey (σ × ℤ)
  | leaf a => .tip (lab a, 0)
  | node l r =>
    let a := cache k depth lab l
    let b := cache k depth lab r
    .fork (join k depth a.value b.value) a b

private theorem cache_value {α σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (f : α → σ) (t : PlaneTree α) :
    (cache k d f t).value = summary k d f t := by
  induction t with
  | leaf a => rfl
  | node l r il ir => exact congrArg₂ (join k d) il ir

private theorem plug_diff {α σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (f : α → σ) (c : List (Bool × PlaneTree α))
    (t u : PlaneTree α) (h : (summary k d f t).1 = (summary k d f u).1) :
    (summary k d f (plug c t)).2 - (summary k d f (plug c u)).2 =
      (summary k d f t).2 - (summary k d f u).2 := by
  induction c generalizing t u with
  | nil => rfl
  | cons a c ih =>
    obtain ⟨b, s⟩ := a
    cases b
    · simp only [plug, Bool.false_eq_true, ↓reduceIte]
      rw [ih (node t s) (node u s) (by simp only [summary, join, h])]
      simp only [summary, join, h]
      omega
    · simp only [plug, ↓reduceIte]
      rw [ih (node s t) (node s u) (by simp only [summary, join, h])]
      simp only [summary, join, h]
      omega

/-- The signed two-vertex update for moving a graft down to child `b` (`false`: left).
With moved image `m` and child images `l,r`, subtract the old two local costs and add
the new two; every term uses only cached images, LCA and depth queries.
Hypotheses: one of the three models, a species depth query and three cached LCA images.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Lemmas 2–5 and Theorem 2. -/
def edgeDelta {σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (b : Bool) (m l r : σ) : ℤ :=
  (if b then localCost k d m r + localCost k d l (m ⊓ r)
   else localCost k d m l + localCost k d (m ⊓ l) r) -
    (localCost k d l r + localCost k d m (l ⊓ r))

/-- For either child, the total score difference in any surrounding context equals the
signed two-vertex update; normalization (including the DC offset) cancels.
Hypotheses: same species index, objective, leaf map, edge count and context before and after
moving `v` one position down the fork `l,r`.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Theorem 2 and Figure 2(b). -/
theorem score_down {α σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (f : α → σ) (e : ℕ) (c : List (Bool × PlaneTree α))
    (b : Bool) (v l r : PlaneTree α) :
    score k d f e (plug c (if b then node l (node v r) else node (node v l) r)) -
        score k d f e (plug c (node v (node l r))) =
      edgeDelta k d b (summary k d f v).1 (summary k d f l).1 (summary k d f r).1 := by
  unfold score
  rw [show ∀ a b z : ℤ, a - z - (b - z) = a - b by omega]
  rw [plug_diff k d f c _ _ (by cases b <;> simp [summary, join, inf_assoc, inf_left_comm])]
  cases b <;> simp only [edgeDelta, summary, join, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Preorder scoring from cached images: retain the starting score `z` at this position
and add the appropriate signed edge update before each recursive descent.
Hypotheses: cached residual tree, moved image `m`, objective and species depth; exactness
requires a consistent cache and a correct initial score, as in `regraftScores_correct`.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Algorithm 1 and Theorems 2–3. -/
def regraftScores {σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (m : σ) (z : ℤ) : Survey (σ × ℤ) → Survey ℤ
  | .tip _ => .tip z
  | .fork _ l r => .fork z
      (regraftScores k d m (z + edgeDelta k d false m l.value.1 r.value.1) l)
      (regraftScores k d m (z + edgeDelta k d true m l.value.1 r.value.1) r)

/-- Every entry computed by incremental regrafting equals the score from rescoring the
corresponding complete candidate. The root candidate regrafts above the residual root.
Hypotheses: same model, species index, gene leaf map and edge count throughout, any two
nonempty components `v,t` and any surrounding sibling context `c`.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Algorithm 1, Theorems 2–3 and Lemma 6. -/
theorem regraftScores_correct {α σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (f : α → σ) (e : ℕ) (v t : PlaneTree α)
    (c : List (Bool × PlaneTree α)) :
    regraftScores k d (summary k d f v).1 (score k d f e (plug c (node v t))) (cache k d f t) =
      (grafts v c t).map (score k d f e) := by
  induction t generalizing c with
  | leaf a => rfl
  | node l r il ir =>
    simp only [cache, regraftScores, cache_value, grafts, Survey.map]
    congr 1
    · rw [← il ((false, r) :: c)]
      congr 1
      have h := score_down k d f e c false v l r
      simp only [plug, Bool.false_eq_true, ↓reduceIte] at h ⊢
      omega
    · rw [← ir ((true, l) :: c)]
      congr 1
      have h := score_down k d f e c true v l r
      simp only [plug, ↓reduceIte] at h ⊢
      omega

/-- Enumerate all rootings on the side `t` of a root edge. Its opposite side is `out`.
Moving the root down to `l` makes `(r,out)` the opposite side, and conversely for `r`.
Hypotheses: both sides are nonempty rooted binary trees on the same label type.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Definition 12 and Lemma 8. -/
def orient {α : Type*} (out : PlaneTree α) : PlaneTree α → Survey (PlaneTree α)
  | leaf a => .tip (node (leaf a) out)
  | node l r => .fork (node (node l r) out) (orient (node r out) l) (orient (node l out) r)

/-- All permitted rerootings of a pruned tree: the original root, then every incident
edge in either original root branch. Both original child edges reproduce the original
unordered topology, so repetitions are retained; a singleton has just one rooting.
Hypotheses: any nonempty rooted full binary pruned tree.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Definition 12. -/
def rootings {α : Type*} : PlaneTree α → Survey (PlaneTree α)
  | leaf a => .tip (leaf a)
  | node l r => .fork (node l r) (orient r l) (orient l r)

/-- Top-down rerooting with a cached opposite component: both child calls build their
new opposite summary by a single join.
Hypotheses: fixed cost model and depth query, summaries for the focus and opposite side.
Sources: derived from Chaudhary–Burleigh–Eulenstein (2012), Definition 12 and Lemma 8. -/
def orientCache {σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (out : σ × ℤ) : Survey (σ × ℤ) → Survey (σ × ℤ)
  | .tip v => .tip (join k d v out)
  | .fork v l r => .fork (join k d v out)
      (orientCache k d (join k d r.value out) l) (orientCache k d (join k d l.value out) r)

/-- Summaries for all rerootings from a bottom-up cache. A top-down pass carries the
opposite-side summary, performing a bounded number of joins per visited vertex.
Hypotheses: one objective, a depth query and a consistent cache for the pruned component.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Definition 12 and Lemma 8. -/
def rootingScores {σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) : Survey (σ × ℤ) → Survey (σ × ℤ)
  | .tip a => .tip a
  | .fork v l r => .fork v (orientCache k d r.value l) (orientCache k d l.value r)

private theorem orient_correct {α σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (f : α → σ) (out t : PlaneTree α) :
    orientCache k d (summary k d f out) (cache k d f t) = (orient out t).map (summary k d f) := by
  induction t generalizing out with
  | leaf a => rfl
  | node l r il ir =>
    simp only [cache, orientCache, cache_value, orient, Survey.map, summary]
    exact congrArg₂ (Survey.fork _) (il (node r out)) (ir (node l out))

/-- The cached rerooting pass returns exactly the image and internal score obtained by
rescoring every rooting from scratch, including the singleton and repeated original rootings.
Hypotheses: the same objective, depth query, leaf map and pruned tree in both evaluations.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Definition 12 and the analysis after Lemma 8. -/
theorem rootingScores_correct {α σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (f : α → σ) (v : PlaneTree α) :
    rootingScores k d (cache k d f v) = (rootings v).map (summary k d f) := by
  cases v with
  | leaf a => rfl
  | node l r => simp only [cache, rootingScores, cache_value, rootings, Survey.map, summary,
      orient_correct]

private theorem orient_image {α σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (f : α → σ) (out t : PlaneTree α) :
    ∀ w ∈ (orient out t).preorder,
      (summary k d f w).1 = (summary k d f t).1 ⊓ (summary k d f out).1 := by
  induction t generalizing out with
  | leaf a => simp [orient, Survey.preorder, summary, join]
  | node l r il ir =>
    simp only [orient, Survey.preorder, List.mem_cons, List.mem_append]
    rintro w (rfl | hl | hr)
    · rfl
    · rw [il (node r out) w hl]
      simp [summary, join, inf_assoc]
    · rw [ir (node l out) w hr]
      simp [summary, join, inf_assoc, inf_left_comm]

private theorem rooting_image {α σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (f : α → σ) (v : PlaneTree α) :
    ∀ w ∈ (rootings v).preorder, (summary k d f w).1 = (summary k d f v).1 := by
  cases v with
  | leaf a => simp [rootings, Survey.preorder]
  | node l r =>
    simp only [rootings, Survey.preorder, List.mem_cons, List.mem_append]
    rintro w (rfl | hl | hr)
    · rfl
    · exact orient_image k d f r l _ hl
    · exact (orient_image k d f l r _ hr).trans (inf_comm _ _)

private theorem regraft_shift {α σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (f : α → σ) (e : ℕ)
    (c : List (Bool × PlaneTree α)) (v w t : PlaneTree α)
    (h : (summary k d f w).1 = (summary k d f v).1) :
    ((grafts w c t).map (score k d f e)).best =
      ((grafts v c t).map (score k d f e)).best + ((summary k d f w).2 - (summary k d f v).2) := by
  have root (c : List (Bool × PlaneTree α)) (t : PlaneTree α) :
      score k d f e (plug c (node w t)) = score k d f e (plug c (node v t)) +
        ((summary k d f w).2 - (summary k d f v).2) := by
    have hh := plug_diff k d f c (node w t) (node v t) (by simp only [summary, join, h])
    simp only [summary, join, h] at hh
    unfold score
    omega
  induction t generalizing c with
  | leaf a => exact root c (leaf a)
  | node l r il ir =>
    simp only [grafts, Survey.map, Survey.best, root, il, ir]
    omega

private theorem best_pointwise {α : Type*} (s : Survey α) (f g : α → ℤ) (z : ℤ)
    (h : ∀ x ∈ s.preorder, f x = g x + z) : (s.map f).best = (s.map g).best + z := by
  induction s with
  | tip x => exact h x (by simp [Survey.preorder])
  | fork x l r il ir =>
    have hx := h x (by simp [Survey.preorder])
    have hl := il (fun a ha => h a (by simp [Survey.preorder, ha]))
    have hr := ir (fun a ha => h a (by simp [Survey.preorder, ha]))
    simp only [Survey.map, Survey.best]
    omega

private theorem map_map {α β γ : Type*} (s : Survey α) (f : α → β) (g : β → γ) :
    (s.map f).map g = s.map (fun x => g (f x)) := by
  induction s <;> simp_all [Survey.map]

/-- The best TBR score for a fixed cut: initialize both component caches once. Add the
best unnormalized internal rooting score to the best regraft score and subtract the original
internal score, which was already included in that regraft score.
Hypotheses: two nonempty cut components, a common leaf map, objective, LCA/depth queries and
species edge count; repeated root positions do not affect the minimum.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Lemma 8 and Theorem 4. -/
def bestTBR {α σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (f : α → σ) (e : ℕ) (v t : PlaneTree α) : ℤ :=
  let a := cache k d f v
  let b := cache k d f t
  let z := (join k d a.value b.value).2 - (if k = .deepCoalescence then (e : ℤ) else 0)
  ((rootingScores k d a).map Prod.snd).best + (regraftScores k d a.value.1 z b).best - a.value.2

/-- Two separate linear surveys attain the minimum of the entire product of legal rerootings
and regraft positions. No minimum is assumed: the right side rescores the actual TBR candidates.
Hypotheses: any full binary pruned and residual components; one leaf map, model, species
LCA/depth index and edge count used on every tree.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Lemma 8 and Theorem 4. -/
theorem bestTBR_correct {α σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (f : α → σ) (e : ℕ) (v t : PlaneTree α) :
    bestTBR k d f e v t =
      ((rootings v).map fun w => ((grafts w [] t).map (score k d f e)).best).best := by
  unfold bestTBR
  simp only [cache_value, rootingScores_correct, map_map]
  rw [show regraftScores k d (summary k d f v).1
      ((join k d (summary k d f v) (summary k d f t)).2 -
        (if k = .deepCoalescence then (e : ℤ) else 0)) (cache k d f t) = _ from
    regraftScores_correct k d f e v t []]
  have hh := best_pointwise (rootings v) (fun w => ((grafts w [] t).map (score k d f e)).best)
    (fun w => (summary k d f w).2)
    (((grafts v [] t).map (score k d f e)).best - (summary k d f v).2) (by
      intro w hw
      rw [regraft_shift k d f e [] v w t (rooting_image k d f v w hw)]
      omega)
  omega

/-- The exhaustive fixed-cut SPR minimum is attained and is returned by the incremental scan.
Hypotheses: nonempty cut components, a common reconciliation model, leaf map, species index
and species edge count. The unchanged tree is allowed, as in Definition 7.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Problem 2 and Theorem 3. -/
theorem regraftScores_minimum {α σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (f : α → σ) (e : ℕ) (v t : PlaneTree α) :
    let s := regraftScores k d (summary k d f v).1 (score k d f e (node v t)) (cache k d f t)
    let costs := ((grafts v [] t).map (score k d f e)).preorder
    s.best ∈ costs ∧ ∀ z ∈ costs, s.best ≤ z := by
  dsimp only
  have he := regraftScores_correct k d f e v t []
  simp only [plug] at he
  rw [he]
  exact Survey.best_spec _

private theorem best_entry {α : Type*} (s : Survey α) (f : α → ℤ) :
    (∃ x ∈ s.preorder, f x = (s.map f).best) ∧ ∀ x ∈ s.preorder, (s.map f).best ≤ f x := by
  have h := Survey.best_spec (s.map f)
  rw [Survey.preorder_map] at h
  exact ⟨List.mem_map.mp h.1, fun _ hx => h.2 _ (List.mem_map.mpr ⟨_, hx, rfl⟩)⟩

/-- A legal rooting and a legal regraft realize the computed TBR score, and that tree is
no more costly than any other tree obtainable at the same cut.
Hypotheses: any two nonempty cut components, common objective, species index, leaf map and
species edge count. Rootings and regrafts range over the concrete rearranged trees.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Lemma 8 and the restricted TEC problem. -/
theorem bestTBR_attained {α σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (f : α → σ) (e : ℕ) (v t : PlaneTree α) :
    ∃ w ∈ (rootings v).preorder, ∃ g ∈ (grafts w [] t).preorder,
      score k d f e g = bestTBR k d f e v t ∧
        ∀ u ∈ (rootings v).preorder, ∀ h ∈ (grafts u [] t).preorder,
          score k d f e g ≤ score k d f e h := by
  let c := score k d f e
  let m := fun u => ((grafts u [] t).map c).best
  obtain ⟨⟨w, hw, hm⟩, hmin⟩ := best_entry (rootings v) m
  obtain ⟨g, hg, he⟩ := (best_entry (grafts w [] t) c).1
  refine ⟨w, hw, g, hg, (he.trans hm).trans (bestTBR_correct k d f e v t).symm, ?_⟩
  intro u hu h hh
  exact (he.trans hm).le.trans ((hmin u hu).trans ((best_entry (grafts u [] t) c).2 h hh))

private theorem leaf_pos {α : Type*} (t : PlaneTree α) : 0 < t.leaves.card :=
  Nat.pos_of_ne_zero (fun h => t.leaves_ne_zero (Multiset.card_eq_zero.mp h))

private theorem survey_size {α σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (f : α → σ) (t : PlaneTree α) :
    (cache k d f t).visits + 1 = 2 * t.leaves.card := by
  induction t with
  | leaf a => simp [cache, Survey.visits, PlaneTree.leaves]
  | node l r il ir => simp only [cache, Survey.visits, PlaneTree.leaves, Multiset.card_add]; omega

private theorem regraft_visits {σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (m : σ) (z : ℤ) (s : Survey (σ × ℤ)) :
    (regraftScores k d m z s).visits = s.visits := by
  induction s generalizing z <;> simp_all [regraftScores, Survey.visits]

private theorem orient_visits {σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (out : σ × ℤ) (s : Survey (σ × ℤ)) :
    (orientCache k d out s).visits = s.visits := by
  induction s generalizing out <;> simp_all [orientCache, Survey.visits]

private theorem rooting_visits {σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (s : Survey (σ × ℤ)) :
    (rootingScores k d s).visits = s.visits := by
  cases s <;> simp [rootingScores, Survey.visits, orient_visits]

/-- With `p` pruned leaves and `q` residual leaves, the regraft scan visits exactly `2q−1`
positions and the rooting scan exactly `2p−1` positions, including the duplicate original
rootings. Each descent uses a bounded number of queries to the preprocessed species index.
Hypotheses: both components nonempty, any of the three objectives, depth query, leaf map and
initial score; counts concern vertex evaluations, not the representation cost of one query.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Lemma 7 and Theorem 4; exact counts derived here. -/
theorem fixedCut_visits {α σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (f : α → σ) (v t : PlaneTree α) (z : ℤ) :
    (regraftScores k d (summary k d f v).1 z (cache k d f t)).visits = 2 * t.leaves.card - 1 ∧
      (rootingScores k d (cache k d f v)).visits = 2 * v.leaves.card - 1 := by
  rw [regraft_visits, rooting_visits]
  have := survey_size k d f t
  have := survey_size k d f v
  omega

/-- Enumerate all oriented cuts by their non-root lower endpoint. Cutting either child off a
fork leaves its sibling plugged into the surrounding context. The empty context is the whole tree.
Hypotheses: any full binary gene tree and an enclosing context; a singleton has no cuts.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Definitions 6–7 and Observation 1. -/
def cuts {α : Type*}
    (c : List (Bool × PlaneTree α)) : PlaneTree α → List (PlaneTree α × PlaneTree α)
  | leaf _ => []
  | node l r => (l, plug c r) :: (r, plug c l) ::
      (cuts ((false, r) :: c) l ++ cuts ((true, l) :: c) r)

private def outsideLeaves {α : Type*} : List (Bool × PlaneTree α) → ℕ
  | [] => 0
  | (_, s) :: c => s.leaves.card + outsideLeaves c

private theorem plug_leaves {α : Type*} (c : List (Bool × PlaneTree α)) (t : PlaneTree α) :
    (plug c t).leaves.card = t.leaves.card + outsideLeaves c := by
  induction c generalizing t with
  | nil => simp [plug, outsideLeaves]
  | cons a c ih =>
    obtain ⟨b, s⟩ := a
    cases b <;> simp [plug, outsideLeaves, ih, PlaneTree.leaves, Nat.add_comm,
      Nat.add_left_comm]

private theorem cuts_length {α : Type*} (c : List (Bool × PlaneTree α)) (t : PlaneTree α) :
    (cuts c t).length + 2 = 2 * t.leaves.card := by
  induction t generalizing c with
  | leaf a => simp [cuts, PlaneTree.leaves]
  | node l r il ir =>
    simp only [cuts, List.length_cons, List.length_append, PlaneTree.leaves, Multiset.card_add]
    have := il ((false, r) :: c)
    have := ir ((true, l) :: c)
    omega

private theorem cuts_partition {α : Type*} (c : List (Bool × PlaneTree α)) (t : PlaneTree α) :
    ∀ p ∈ cuts c t, p.1.leaves.card + p.2.leaves.card = t.leaves.card + outsideLeaves c := by
  induction t generalizing c with
  | leaf a => simp [cuts]
  | node l r il ir =>
    simp only [cuts, List.mem_cons, List.mem_append, PlaneTree.leaves, Multiset.card_add]
    rintro p (rfl | rfl | hl | hr)
    · change l.leaves.card + (plug c r).leaves.card = _
      rw [plug_leaves]; omega
    · change r.leaves.card + (plug c l).leaves.card = _
      rw [plug_leaves]; omega
    · have := il ((false, r) :: c) p hl
      simp only [outsideLeaves] at this
      omega
    · have := ir ((true, l) :: c) p hr
      simp only [outsideLeaves] at this
      omega

private def sprCount {α : Type*} (p : PlaneTree α × PlaneTree α) : ℕ := 2 * p.2.leaves.card - 1

private theorem spr_bounds {α : Type*} (n : ℕ) (c : List (Bool × PlaneTree α)) (t : PlaneTree α)
    (h : t.leaves.card + outsideLeaves c = n) :
    (t.leaves.card - 1) * (2 * n - 2) ≤ ((cuts c t).map sprCount).sum ∧
      ((cuts c t).map sprCount).sum ≤ (t.leaves.card - 1) * (4 * n - 6) := by
  induction t generalizing c with
  | leaf a => simp [cuts, PlaneTree.leaves]
  | node l r il ir =>
    simp only [PlaneTree.leaves, Multiset.card_add] at h ⊢
    have hl := leaf_pos l
    have hr := leaf_pos r
    have hL := il ((false, r) :: c) (by simp only [outsideLeaves]; omega)
    have hR := ir ((true, l) :: c) (by simp only [outsideLeaves]; omega)
    rw [show l.leaves.card + r.leaves.card - 1 = 1 + (l.leaves.card - 1) + (r.leaves.card - 1)
      by omega]
    simp only [Nat.add_mul, Nat.one_mul, cuts, List.map_cons, List.map_append, List.sum_cons,
      List.sum_append]
    change _ ≤ (2 * (plug c r).leaves.card - 1) + ((2 * (plug c l).leaves.card - 1) + _) ∧
      (2 * (plug c r).leaves.card - 1) + ((2 * (plug c l).leaves.card - 1) + _) ≤ _
    rw [plug_leaves, plug_leaves]
    omega

/-- Full-neighborhood evaluation counts for `n` gene leaves. There are `2n−2` cuts. The
number of SPR position scores is between `(n−1)(2n−2)` and `(n−1)(4n−6)`. Separate TBR
rooting and placement scans use exactly `(2n−2)²` entries over all cuts. Counts include
repeated candidates, not distinct topologies; all counts are zero when `n=1`.
Hypotheses: any full binary gene tree, one reconciliation objective and fixed species index.
The unit is one position evaluation with cached LCA/depth queries, not a Lean reduction step.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Lemmas 7–8 and Theorem 4. Counts derived here. -/
theorem neighborhood_visits {α σ : Type*} [SemilatticeInf σ] [DecidableEq σ]
    (k : Model) (d : σ → ℕ) (f : α → σ) (t : PlaneTree α) :
    let n := t.leaves.card
    let ps := cuts [] t
    let s := fun p : PlaneTree α × PlaneTree α =>
      (regraftScores k d (summary k d f p.1).1 0 (cache k d f p.2)).visits
    let u := fun p : PlaneTree α × PlaneTree α => (rootingScores k d (cache k d f p.1)).visits
    ps.length = 2 * n - 2 ∧ (n - 1) * (2 * n - 2) ≤ (ps.map s).sum ∧
      (ps.map s).sum ≤ (n - 1) * (4 * n - 6) ∧
      (ps.map (fun p => s p + u p)).sum = (2 * n - 2) ^ 2 := by
  dsimp only
  have hc : (cuts [] t).length = 2 * t.leaves.card - 2 := by
    have := cuts_length [] t
    omega
  have hs := spr_bounds t.leaves.card [] t (by simp [outsideLeaves])
  have eqS (p : PlaneTree α × PlaneTree α) := (fixedCut_visits k d f p.1 p.2 0).1
  simp_rw [eqS]
  refine ⟨hc, hs.1, hs.2, ?_⟩
  have he := List.map_congr_left (l := cuts [] t) (f := fun p => 2 * p.2.leaves.card - 1 +
      (rootingScores k d (cache k d f p.1)).visits) (g := fun _ => 2 * t.leaves.card - 2) (by
    intro p hp
    rw [(fixedCut_visits k d f p.1 p.2 0).2]
    have h := cuts_partition [] t p hp
    have := leaf_pos p.1
    have := leaf_pos p.2
    simp only [outsideLeaves, Nat.add_zero] at h
    omega)
  rw [he]
  simp [hc, pow_two]

open WantedExt.Biology.ComputationalBiology.LCAReconciliationWanted in
/-- In a rooted binary species tree, represent a vertex by the edges on its path from the
root, each edge named by its lower endpoint. The path of the LCA is the intersection of the
child paths. Thus finite-set meet really is the species LCA query, and path cardinality counts
its depth in edges, for the scoring algorithm above.
Hypotheses: a finite species vertex type, a rooted binary tree `T`, and `m` a common ancestor
of `a,b` below every common ancestor (including itself).
Sources: Chaudhary–Burleigh–Eulenstein (2012), Definition 1 and basic notation. -/
theorem rootPath_lca {V : Type*} [Fintype V] [DecidableEq V] (T : RootedBinTree V) (a b m : V)
    (ha : T.Le a m) (hb : T.Le b m) (least : ∀ u, T.Le a u → T.Le b u → T.Le m u) :
    T.pathEdges T.root m = T.pathEdges T.root a ∩ T.pathEdges T.root b := by
  classical
  ext u
  simp only [RootedBinTree.pathEdges, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_inter]
  constructor
  · rintro ⟨h, rest⟩
    exact ⟨⟨le_trans T ha h, rest⟩, le_trans T hb h, rest⟩
  · rintro ⟨⟨h, rest⟩, hb', _⟩
    exact ⟨least u h hb', rest⟩

end Phylogenetics.ReconciliationSearch
