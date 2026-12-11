/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount
public import MathlibExt.Combinatorics.Digraph.FiniteDAG

/-!
# Cutting a binary agreement forest at named branching vertices

An embedding of a common forest identifies each of its branching vertices with a vertex of
both input trees. Give identified vertices the same name; names outside the forest need not
agree. The order of children is only a drawing convention. Cutting records the surviving
vertex names, even when suppression changes the leaf set below a vertex.

We distinguish cutting the incoming edge of a vertex from deleting the vertex. Only the
latter necessarily removes the named branching vertex. The five-leaf example below distinguishes
acyclicity after either operation from being a feedback vertex set.

Source: L. van Iersel, S. Kelk, N. Lekić and C. Scornavacca, *A practical approximation
algorithm for solving massive instances of hybridization number for binary and nonbinary trees*,
BMC Bioinformatics 15:127 (2014), https://doi.org/10.1186/1471-2105-15-127.
-/

@[expose] public section

namespace Phylogenetics.AgreementForest

open MathlibExt.Biology.Phylogenetics.TreeCount

/-- A drawing of a binary tree with taxa `α` at the leaves and names `ι` at its forks.
A phylogenetic input uses each taxon once and each fork name at most once in that tree.
Sources: van Iersel et al. (2014), Preliminaries, doi:10.1186/1471-2105-15-127;
vertex names record the embeddings used to construct the extended inheritance graph. -/
inductive Tree (ι α : Type*) where
  | leaf (a : α)
  | fork (v : ι) (left right : Tree ι α)
  deriving DecidableEq

variable {ι α : Type*}

/-- Forget the fork names, retaining the planar drawing and its leaf labels.
Sources: `MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount`, `PlaneTree`. -/
def Tree.drawing : Tree ι α → PlaneTree α
  | .leaf a => .leaf a
  | .fork _ l r => .node l.drawing r.drawing

/-- The root is either an internal vertex name (left injection) or a taxon (right injection).
Sources: van Iersel et al. (2014), Preliminaries, doi:10.1186/1471-2105-15-127. -/
def Tree.root : Tree ι α → ι ⊕ α
  | .leaf a => .inr a
  | .fork v _ _ => .inl v

/-- All outdegree-two vertices of the tree, in preorder; leaves are not included.
Sources: van Iersel et al. (2014), construction before Lemma 3, doi:10.1186/1471-2105-15-127. -/
def Tree.forks : Tree ι α → List ι
  | .leaf _ => []
  | .fork v l r => v :: (l.forks ++ r.forks)

private def vertices : Tree ι α → List (ι ⊕ α)
  | .leaf a => [.inr a]
  | .fork v l r => .inl v :: (vertices l ++ vertices r)

private def hasDescendant [DecidableEq ι] [DecidableEq α] (v : ι) (y : ι ⊕ α) : Tree ι α → Bool
  | .leaf _ => false
  | .fork w l r => (w == v && (vertices l ++ vertices r).contains y) || hasDescendant v y l || hasDescendant v y r

/-- Strict ancestry in a named tree: the target is in a child subtree of the source fork.
A leaf is never the source of an arc. With unique vertex names this is a nonempty directed path.
Sources: van Iersel et al. (2014), Preliminaries and Lemma 3, doi:10.1186/1471-2105-15-127. -/
def Tree.above [DecidableEq ι] [DecidableEq α] (t : Tree ι α) : (ι ⊕ α) → (ι ⊕ α) → Bool
  | .inl v, y => hasDescendant v y t
  | .inr _, _ => false

/-- Redraw by interchanging the children of precisely those forks selected by `s`.
Sources: `MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount`, `PlaneTree.Swap`. -/
def Tree.redraw (s : ι → Bool) : Tree ι α → Tree ι α
  | .leaf a => .leaf a
  | .fork v l r => if s v then .fork v (Tree.redraw s r) (Tree.redraw s l) else .fork v (Tree.redraw s l) (Tree.redraw s r)

private abbrev Piece (ι α : Type*) := Option (Tree ι α) × List (Tree ι α)

private def collect (p : Piece ι α) := p.1.toList ++ p.2

private def detach (cut : Bool) (p : Piece ι α) : Piece ι α :=
  if cut then (none, collect p) else p

private def join (v : ι) : Option (Tree ι α) → Option (Tree ι α) → Option (Tree ι α)
  | some l, some r => some (.fork v l r)
  | some l, none => some l
  | none, r => r

private def prune (cut : ι → Bool → Tree ι α → Bool) : Tree ι α → Piece ι α
  | .leaf a => (some (.leaf a), [])
  | .fork v l r =>
    let L := detach (cut v false l) (prune cut l)
    let R := detach (cut v true r) (prune cut r)
    (join v L.1 R.1, L.2 ++ R.2)

/-- Cut the indicated parent-to-child edges in every component of `M` (`false` for a left edge,
`true` for a right one). Suppress unary vertices and discard unlabeled tips. Detached pieces
remain components; an empty piece is not counted. The predicate sees the original child.
Sources: van Iersel et al. (2014), Preliminaries (cleaning up), doi:10.1186/1471-2105-15-127. -/
def cutForest (cut : ι → Bool → Tree ι α → Bool) (M : List (Tree ι α)) : List (Tree ι α) :=
  M.flatMap fun t => collect (prune cut t)

/-- A forest displayed by a named binary tree is obtained by cutting edges and cleaning up,
up to reordering components and redrawing the two children of any forks. Surviving fork names
are retained, i.e. the display includes the embedding of the surviving vertices.
Sources: van Iersel et al. (2014), Preliminaries (forests by edge deletion),
doi:10.1186/1471-2105-15-127. -/
inductive Displays (t : Tree ι α) : List (Tree ι α) → Prop where
  | whole : Displays t [t]
  | cut {M} (h : Displays t M) (c : ι → Bool → Tree ι α → Bool) : Displays t (cutForest c M)
  | perm {M N} (h : Displays t M) (p : M.Perm N) : Displays t N
  | redraw {M} (h : Displays t M) (s : ι → Bool) : Displays t (M.map (Tree.redraw s))

/-- The same named forest is displayed by both input trees. Common names specify which
forks are identified; each display cuts edges, cleans up, and disregards planar ordering.
Sources: van Iersel et al. (2014), Preliminaries, definition of an agreement forest,
doi:10.1186/1471-2105-15-127. -/
def IsAgreement (t₁ t₂ : Tree ι α) (M : List (Tree ι α)) : Prop :=
  Displays t₁ M ∧ Displays t₂ M

variable [DecidableEq ι] [DecidableEq α]

private def graphOn (t₁ t₂ : Tree ι α) (keep : (ι ⊕ α) → Prop) : Digraph (ι ⊕ α) where
  Adj x y := keep x ∧ keep y ∧ (t₁.above x y || t₂.above x y) = true

/-- An arc joins component roots when one is strictly above the other in either input tree.
All names other than component roots are isolated, which does not affect directed cycles.
Sources: van Iersel et al. (2014), Preliminaries, inheritance graph, doi:10.1186/1471-2105-15-127. -/
def inheritanceGraph (t₁ t₂ : Tree ι α) (M : List (Tree ι α)) : Digraph (ι ⊕ α) :=
  graphOn t₁ t₂ (fun x => x ∈ M.map Tree.root)

/-- In the extended inheritance graph keep the names of forks of `M` other than `V`, and
join two kept names by strict ancestry in either input. Other names are isolated.
Sources: van Iersel et al. (2014), construction before Lemma 3, doi:10.1186/1471-2105-15-127. -/
def residualGraph (t₁ t₂ : Tree ι α) (M : List (Tree ι α)) (V : Finset ι) : Digraph (ι ⊕ α) :=
  graphOn t₁ t₂ fun x => match x with
    | .inl v => v ∈ M.flatMap Tree.forks ∧ v ∉ V
    | .inr _ => False

/-- A set of forks of `M` is a feedback vertex set if deleting it leaves no directed cycle.
Sources: van Iersel et al. (2014), Preliminaries and Lemma 3, doi:10.1186/1471-2105-15-127. -/
def IsFeedbackSet (t₁ t₂ : Tree ι α) (M : List (Tree ι α)) (V : Finset ι) : Prop :=
  (∀ v ∈ V, v ∈ M.flatMap Tree.forks) ∧ (residualGraph t₁ t₂ M V).IsAcyclic

/-- Delete all forks named in `V`, with their incident edges, then clean up. Cutting both
child edges leaves a selected fork with no labeled descendants attached, so cleanup also
removes the fork and its incoming edge, including when the fork was a component root.
Sources: van Iersel et al. (2014), Lemma 3, vertex-deletion interpretation,
doi:10.1186/1471-2105-15-127. -/
def deleteVertices (V : Finset ι) (M : List (Tree ι α)) : List (Tree ι α) :=
  cutForest (fun v _ _ => decide (v ∈ V)) M

private def good (P : ι → Prop) (t : Tree ι α) := ∀ v ∈ t.forks, P v
private def goodPiece (P : ι → Prop) (p : Piece ι α) := ∀ t ∈ collect p, good P t

private theorem good_join {P : ι → Prop} {v : ι} (hv : P v) (l r : Piece ι α)
    (hl : goodPiece P l) (hr : goodPiece P r) :
    goodPiece P (join v l.1 r.1, l.2 ++ r.2) := by
  obtain ⟨o, L⟩ := l
  obtain ⟨p, R⟩ := r
  cases o <;> cases p <;>
    simp_all [goodPiece, collect, join, good, Tree.forks, List.mem_append, or_imp, forall_and]

private theorem good_prune {P : ι → Prop} (V : Finset ι) (t : Tree ι α)
    (h : ∀ v ∈ t.forks, v ∉ V → P v) :
    goodPiece P (prune (fun v _ _ => decide (v ∈ V)) t) := by
  induction t with
  | leaf a => simp [goodPiece, collect, prune, good, Tree.forks]
  | fork v l r il ir =>
    have hl := il (fun w hw => h w (by simp [Tree.forks, hw]))
    have hr := ir (fun w hw => h w (by simp [Tree.forks, hw]))
    by_cases hv : v ∈ V
    · simpa [prune, detach, hv, join, goodPiece, collect, List.mem_append, or_imp] using
        And.intro hl hr
    · simpa [prune, detach, hv] using good_join (h v (by simp [Tree.forks]) hv) _ _ hl hr

private theorem keep_root {V : Finset ι} {M : List (Tree ι α)} {v : ι}
    (h : Sum.inl v ∈ (deleteVertices V M).map Tree.root) : v ∈ M.flatMap Tree.forks ∧ v ∉ V := by
  obtain ⟨t, ht, he⟩ := List.mem_map.mp h
  obtain ⟨s, hs, hst⟩ := List.mem_flatMap.mp ht
  have goodT := good_prune (P := fun w => w ∈ M.flatMap Tree.forks ∧ w ∉ V) V s
    (fun w hw hn => ⟨List.mem_flatMap.mpr ⟨s, hs, hw⟩, hn⟩) t hst
  cases t with
  | leaf a => simp [Tree.root] at he
  | fork w l r =>
    have : w = v := Sum.inl.inj he
    exact goodT v (by simp [Tree.forks, this])

/-- If `M` is displayed by both input trees and `V` is a feedback vertex set of its extended
inheritance graph, deleting the selected vertices and their incident edges gives a common
forest whose inheritance graph is acyclic. This implication does not require the converse.
Sources: van Iersel et al. (2014), Lemma 3, forward implication, doi:10.1186/1471-2105-15-127. -/
theorem deleteVertices_acyclic_of_feedback {t₁ t₂ : Tree ι α} {M : List (Tree ι α)}
    {V : Finset ι} (hm : IsAgreement t₁ t₂ M) (hf : IsFeedbackSet t₁ t₂ M V) :
    IsAgreement t₁ t₂ (deleteVertices V M) ∧ (inheritanceGraph t₁ t₂ (deleteVertices V M)).IsAcyclic := by
  refine ⟨⟨hm.1.cut _, hm.2.cut _⟩, ?_⟩
  let H := inheritanceGraph t₁ t₂ (deleteVertices V M)
  let G := residualGraph t₁ t₂ M V
  let kept : (ι ⊕ α) → Prop := fun x => match x with
    | .inl v => v ∈ M.flatMap Tree.forks ∧ v ∉ V
    | .inr _ => False
  have source {x y} (h : H.Adj x y) : kept x := by
    change _ ∧ _ ∧ _ at h
    cases x with
    | inl v => exact keep_root h.1
    | inr a => simpa [Tree.above] using h.2.2
  have edge {x y} (e : H.Adj x y) (hy : kept y) : G.Adj x y := by
    change _ ∧ _ ∧ _ at e ⊢
    exact ⟨source e, hy, e.2.2⟩
  have lift {x y} (p : Relation.TransGen H.Adj x y) : kept y → Relation.TransGen G.Adj x y := by
    induction p with
    | single e => exact fun hy => .single (edge e hy)
    | tail _ e ih => exact fun hy => (ih (source e)).tail (edge e hy)
  intro x p
  obtain ⟨y, e, _⟩ := Relation.TransGen.head'_iff.mp p
  exact hf.2 x (lift p (source e))

/-! ### A five-leaf witness -/

/-- Two trees on `0,1,2,3,4` (respectively `a,b,c,d,e`), drawn as `((a,(d,e)),(b,c))`
and `((d,(a,(b,c))),e)`. Their surviving branch names are `0` for the root of `abc`, `1`
for that of `de`, and `2` for that of `bc`; `3` names the extra graft vertex in each tree.
Sources: example derived here to test Lemma 3 of van Iersel et al. (2014),
doi:10.1186/1471-2105-15-127. -/
def witnessTrees : Tree ℕ (Fin 5) × Tree ℕ (Fin 5) :=
  let a := Tree.leaf (0 : Fin 5)
  let b := Tree.leaf (1 : Fin 5)
  let c := Tree.leaf (2 : Fin 5)
  let d := Tree.leaf (3 : Fin 5)
  let e := Tree.leaf (4 : Fin 5)
  let u := Tree.fork 2 b c
  let q := Tree.fork 1 d e
  let p := Tree.fork 0 a u
  (.fork 0 (.fork 3 a q) u, .fork 1 (.fork 3 d p) e)

/-- The two-component forest `[(a,(b,c)),(d,e)]` on the five witness taxa, with its three
forks named as in `witnessTrees`.
Sources: example derived here for van Iersel et al. (2014), Lemma 3,
doi:10.1186/1471-2105-15-127. -/
def witnessForest : List (Tree ℕ (Fin 5)) :=
  [.fork 0 (.leaf 0) (.fork 2 (.leaf 1) (.leaf 2)), .fork 1 (.leaf 3) (.leaf 4)]

/-- Cut the incoming edge of the fork named `v`, wherever such an edge exists in the forest.
A component root has no incoming edge in that component, so selecting it makes no cut.
Sources: edge-cut convention for comparison with van Iersel et al. (2014), Preliminaries,
doi:10.1186/1471-2105-15-127. -/
def cutAbove (v : ι) (M : List (Tree ι α)) : List (Tree ι α) :=
  cutForest (fun _ _ t => match t with | .leaf _ => false | .fork w _ _ => w == v) M

private theorem witness_display : IsAgreement witnessTrees.1 witnessTrees.2 witnessForest := by
  constructor
  · exact (Displays.whole (t := witnessTrees.1)).cut
      (fun _ _ t => match t with | .leaf _ => false | .fork w _ _ => w == 1)
  · have h := (Displays.whole (t := witnessTrees.2)).cut
      (fun _ _ t => match t with | .leaf _ => false | .fork w _ _ => w == 0)
    exact h.perm (.swap _ _ [])

private theorem witness_acyclic {M : List (Tree ℕ (Fin 5))}
    (h : ∀ x ∈ M.map Tree.root, ∀ y ∈ M.map Tree.root,
      (witnessTrees.1.above x y || witnessTrees.2.above x y) = true →
        x = .inl 1 ∧ y ≠ .inl 1) : (inheritanceGraph witnessTrees.1 witnessTrees.2 M).IsAcyclic := by
  intro x p
  have key {v w} (q : Relation.TransGen (inheritanceGraph witnessTrees.1 witnessTrees.2 M).Adj v w) :
      v = .inl 1 ∧ w ≠ .inl 1 := by
    induction q with
    | single e =>
      change _ ∧ _ ∧ _ at e
      exact h _ e.1 _ e.2.1 e.2.2
    | tail _ e ih =>
      change _ ∧ _ ∧ _ at e
      exact ⟨ih.1, (h _ e.1 _ e.2.1 e.2.2).2⟩
  exact (key p).2 (key p).1

/-- For the two displayed five-taxon trees and their common forest, `{2}` does not hit the
cycle between forks `0` and `1`. Yet both cutting the edge above fork `2` and deleting that
fork with all incident edges yield acyclic agreement forests. Thus neither operation supports
the implication from acyclicity of the resulting forest to the feedback-set property.
Sources: counterexample derived here to the converse of van Iersel et al. (2014), Lemma 3,
doi:10.1186/1471-2105-15-127. -/
theorem fiveLeaf_counterexample :
    let t := witnessTrees
    let M := witnessForest
    let V : Finset ℕ := {2}
    IsAgreement t.1 t.2 M ∧ ¬ IsFeedbackSet t.1 t.2 M V ∧
      (IsAgreement t.1 t.2 (cutAbove 2 M) ∧ (inheritanceGraph t.1 t.2 (cutAbove 2 M)).IsAcyclic) ∧
      (IsAgreement t.1 t.2 (deleteVertices V M) ∧
        (inheritanceGraph t.1 t.2 (deleteVertices V M)).IsAcyclic) := by
  dsimp only
  refine ⟨witness_display, ?_, ⟨⟨witness_display.1.cut _, witness_display.2.cut _⟩, ?_⟩,
    ⟨⟨witness_display.1.cut _, witness_display.2.cut _⟩, ?_⟩⟩
  · intro hf
    let G := residualGraph witnessTrees.1 witnessTrees.2 witnessForest {2}
    have e : G.Adj (.inl 0) (.inl 1) := by
      dsimp [G, residualGraph, graphOn]
      decide
    have f : G.Adj (.inl 1) (.inl 0) := by
      dsimp [G, residualGraph, graphOn]
      decide
    exact hf.2 _ ((Relation.TransGen.single e).tail f)
  · apply witness_acyclic
    change ∀ x ∈ [(Sum.inr 0 : ℕ ⊕ Fin 5), .inl 2, .inl 1], ∀ y ∈ [Sum.inr 0, .inl 2, .inl 1], _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) <;> decide
  · apply witness_acyclic
    change ∀ x ∈ [(Sum.inr 0 : ℕ ⊕ Fin 5), .inr 1, .inr 2, .inl 1], ∀ y ∈ [Sum.inr 0, .inr 1, .inr 2, .inl 1], _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) <;> decide

end Phylogenetics.AgreementForest
