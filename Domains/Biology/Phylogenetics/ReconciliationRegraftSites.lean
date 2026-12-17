/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount
public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Lean.Elab.Tactic.Omega

/-!
# Regraft positions and clade fingerprints

The parent–child tree on positions spans the clade fingerprints reached by a fixed cut. With
distinct gene-leaf identifiers these are the unordered topologies, each visited exactly once.
The full one-NNI graph can also contain sibling edges, as the four-leaf triangle shows.

Sources: Chaudhary, Burleigh and Eulenstein (2012), Definitions 6–10 and Algorithm 1,
doi:10.1186/1471-2105-13-S10-S11.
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

/-- The survey minimum occurs in preorder and bounds every entry from below.
Hypotheses: a nonempty full binary survey of integer scores.
Sources: minimum selection in Chaudhary–Burleigh–Eulenstein (2012), Algorithm 1. -/
theorem best_spec (t : Survey ℤ) : t.best ∈ t.preorder ∧ ∀ z ∈ t.preorder, t.best ≤ z := by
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

/-- Mapping an evaluation over a survey applies it to the same preorder list of candidates.
Hypotheses: an arbitrary survey and a function on its values.
Sources: preorder in Chaudhary–Burleigh–Eulenstein (2012), Algorithm 1. -/
theorem preorder_map {α β : Type*} (s : Survey α) (f : α → β) :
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

/-- The clade fingerprint is the set of vertex clusters, retaining each cluster’s multiset of
gene identifiers. It describes unordered topology when the identifiers are distinct.
Hypotheses: equality of gene labels is decidable; labels identify leaves when comparing
phylogenetic topologies (species labels may repeat in the separate reconciliation map).
Sources: Chaudhary–Burleigh–Eulenstein (2012), basic notation, tree isomorphism. -/
def clades {α : Type*} [DecidableEq α] : PlaneTree α → Finset (Multiset α)
  | leaf a => {{a}}
  | node l r => insert (l.leaves + r.leaves) (clades l ∪ clades r)

/-- One rooted NNI in any context, recorded on clade fingerprints: `u,(l,r)` becomes `(u,l),r`
or `l,(u,r)`. The result graph also permits the reverse move.
Hypotheses: equality of gene labels is decidable; the vertices are clade sets.
Sources: Chaudhary–Burleigh–Eulenstein (2012), Definitions 8–10. -/
def Lift {α : Type*} [DecidableEq α] (x y : Finset (Multiset α)) : Prop :=
  ∃ (c : List (Bool × PlaneTree α)) (u l r : PlaneTree α),
    x = clades (plug c (node u (node l r))) ∧
      (y = clades (plug c (node (node u l) r)) ∨ y = clades (plug c (node l (node u r))))

/-- The full, undirected NNI graph on the distinct clade fingerprints in a candidate survey.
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

/-- The parent–child tree spans every clade fingerprint in the fixed-cut neighborhood, and
every traversal edge is an NNI lift. Without distinct gene identifiers this is a surjection
onto fingerprints, not an identification with unordered topologies.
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

private theorem siteKeys_clusters {α : Type*} (t : PlaneTree α) :
    (siteKeys t : Multiset (Multiset α)) = clusters t := by
  induction t with
  | leaf a => rfl
  | node l r il ir => simp [siteKeys, clusters, ← il, ← ir]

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
  exact Multiset.coe_nodup.mp ((siteKeys_clusters t) ▸ clusters_nodup t ht)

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

end Phylogenetics.ReconciliationSearch
