/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Free

/-!
# The CAMUS dynamic program on a constraint tree

A vertex of a leaf-labelled full binary tree is named by its path from the root (`false` for
left). A non-tree arc is specified by two such paths, in donor-to-recipient order. The children
of a cycle vertex in the membership test of equations (4)–(5) are those of the subdivided tree:
if the left edge leads to an attachment point then the left edge goes into the cycle, even when
the original child lies just beyond that point. The off-cycle child is an original tree vertex.

Sources: J. Willson and T. Warnow, “CAMUS: scalable phylogenetic network estimation”,
Bioinformatics 42 (2026), btag245, §2, doi:10.1093/bioinformatics/btag245.
-/

@[expose] public section

namespace Phylogenetics.CAMUS

local notation "Path" => List Bool
local notation "Arc" => (Path × Path)
local notation "Plan" => List Arc
local notation "Row" => (Option Arc × List Path)

/-- Given a full binary tree and the address of its root, list the addresses of all its vertices
in postorder (left subtree, right subtree, root).
Sources: Willson and Warnow, *CAMUS*, Bioinformatics (2026), btag245,
§2.2 (bottom-up ordering). -/
def nodes {α : Type*} (t : FreeMagma α) (v : Path) : List Path :=
  match t with
  | .of _ => [v]
  | .mul l r => nodes l (v ++ [false]) ++ nodes r (v ++ [true]) ++ [v]

/-- Follow a path of left or right branches in a full binary tree; return no subtree if the path
runs beyond a leaf.
Sources: Willson and Warnow, *CAMUS*, Bioinformatics (2026), btag245,
Definition 3 (tree vertices); address representation derived here. -/
def lookup {α : Type*} (t : FreeMagma α) : Path → Option (FreeMagma α)
  | [] => some t
  | b :: p => match t with
    | .of _ => none
    | .mul l r => lookup (if b then r else l) p

/-- The address of the lowest common ancestor of two vertices is the longest common prefix of
their paths from the root.
Sources: Willson and Warnow, *CAMUS*, Bioinformatics (2026), btag245,
Definition 2. -/
def lca : Path → Path → Path
  | a :: u, b :: w => if a = b then a :: lca u w else []
  | _, _ => []

/-- Join two present branches under a new parent; if just one is present, suppress the unary
parent; if neither is present, return no tree.
Sources: Willson and Warnow, *CAMUS*, Bioinformatics (2026), btag245,
Definition 1 (suppressing unary nodes). -/
def joinOptional {α : Type*} : Option (FreeMagma α) → Option (FreeMagma α) →
    Option (FreeMagma α)
  | some l, some r => some (.mul l r)
  | l, none => l
  | none, r => r

/-- In the subtree rooted at address `v`, delete the recipient subtree at `w`, insert a copy of
`moved` as sibling above the donor subtree at `u`, and suppress unary nodes. For a switching,
`moved` is the original subtree at `w` and `w` is not an ancestor of `u`.
Sources: Willson and Warnow, *CAMUS*, Bioinformatics (2026), btag245,
Definitions 1 and 3. -/
def regraft {α : Type*} (u w : Path) (moved : FreeMagma α) (v : Path)
    (t : FreeMagma α) : Option (FreeMagma α) :=
  if v = w then none else
    let rest := match t with
      | .of a => some (.of a)
      | .mul l r => joinOptional (regraft u w moved (v ++ [false]) l)
          (regraft u w moved (v ++ [true]) r)
    if v = u then joinOptional rest (some moved) else rest

/-- List the leaf labels of a full binary tree in left-to-right order, keeping multiplicities.
Sources: Willson and Warnow, *CAMUS*, Bioinformatics (2026), btag245,
Definition 1; list representation derived here. -/
def taxa {α : Type*} : FreeMagma α → List α
  | .of a => [a]
  | .mul l r => taxa l ++ taxa r

/-- The descendant leaf lists of the vertices of a full binary tree, including the root and
leaves. Each nonroot list is one side of the cut at its incoming edge.
Sources: Willson and Warnow, *CAMUS*, Bioinformatics (2026), btag245, Definition 1;
clade representation of edge cuts derived here. -/
def clades {α : Type*} (t : FreeMagma α) : List (List α) :=
  match t with
  | .of a => [[a]]
  | .mul l r => taxa (.mul l r) :: (clades l ++ clades r)

/-- The taxon list is one side of a cut displaying `ab|cd` when it contains both of one
pair and neither of the other. The quartet interpretation uses four distinct taxa.
Sources: Willson and Warnow, *CAMUS*, Bioinformatics (2026), btag245, Definition 1. -/
def separates {α : Type*} [DecidableEq α] (q : α × α × α × α) (xs : List α) : Bool :=
  let (a, b, c, d) := q
  (xs.contains a && xs.contains b && !xs.contains c && !xs.contains d) ||
    (xs.contains c && xs.contains d && !xs.contains a && !xs.contains b)

/-- Test for a separating clade: it contains both of one pair of labels and neither of the
other. On a distinctly leaf-labelled binary tree containing all four distinct taxa, this tests
whether the tree displays the unrooted quartet `ab|cd`.
Sources: Willson and Warnow, *CAMUS*, Bioinformatics (2026), btag245, Definition 1. -/
def shows {α : Type*} [DecidableEq α] (q : α × α × α × α) (t : FreeMagma α) : Bool :=
  (clades t).any (separates q)

private theorem taxa_mem_clades {α : Type*} (t : FreeMagma α) : taxa t ∈ clades t := by
  cases t <;> simp [taxa, clades]

private theorem subclade {α : Type*} (t : FreeMagma α) {c : List α} (hc : c ∈ clades t)
    {a : α} (ha : a ∈ c) : a ∈ taxa t := by
  induction t using FreeMagma.recOn generalizing c with
  | of x => simp_all [clades, taxa]
  | mul l r hl hr =>
    rcases List.mem_cons.mp hc with rfl | h
    · exact ha
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ (hl h ha)
    · exact List.mem_append_right _ (hr h ha)

private theorem separates_iff {α : Type*} [DecidableEq α] (a b c d : α) (xs : List α) :
    separates (a, b, c, d) xs = true ↔
    (a ∈ xs ∧ b ∈ xs ∧ c ∉ xs ∧ d ∉ xs) ∨ (c ∈ xs ∧ d ∈ xs ∧ a ∉ xs ∧ b ∉ xs) := by
  simp [separates, and_assoc]

private theorem displayed_pair {α : Type*} [DecidableEq α] {a b c d : α} {t : FreeMagma α}
    (h : shows (a, b, c, d) t = true) :
    (a ∈ taxa t ∧ b ∈ taxa t) ∨ (c ∈ taxa t ∧ d ∈ taxa t) := by
  obtain ⟨s, hs, sep⟩ := List.any_eq_true.mp h
  rcases (separates_iff a b c d s).mp sep with ⟨ha, hb, _, _⟩ | ⟨hc, hd, _, _⟩
  · exact Or.inl ⟨subclade t hs ha, subclade t hs hb⟩
  · exact Or.inr ⟨subclade t hs hc, subclade t hs hd⟩

/-- Suppose two sibling subtrees of a binary constraint tree have disjoint leaf sets. Replace
each by a tree using only that child’s labels. If the original left subtree has no separating
clade for `ab|cd`, the two replacements cannot both have separating clades for those pairs.
This assertion does not require all four labels to occur in either subtree.
Sources: Willson and Warnow, *CAMUS*, Bioinformatics (2026), btag245, Lemma 1 and Theorem 1;
disjoint-sibling case derived here. -/
theorem not_both_sibling_displays {α : Type*} [DecidableEq α] (a b c d : α)
    (l r l' r' : FreeMagma α) (hd : (taxa l).Disjoint (taxa r))
    (hl : ∀ x ∈ taxa l', x ∈ taxa l) (hr : ∀ x ∈ taxa r', x ∈ taxa r)
    (h₁ : shows (a, b, c, d) l = false) :
    ¬ (shows (a, b, c, d) l' = true ∧ shows (a, b, c, d) r' = true) := by
  rintro ⟨hl', hr'⟩
  have nl : ¬ separates (a, b, c, d) (taxa l) = true := fun h => by
    have hh : shows (a, b, c, d) l = true := List.any_eq_true.mpr ⟨_, taxa_mem_clades l, h⟩
    simp [h₁] at hh
  rcases displayed_pair hl' with ⟨ha, hb⟩ | ⟨hc, he⟩ <;>
    rcases displayed_pair hr' with ⟨ha', hb'⟩ | ⟨hc', he'⟩
  · exact hd (hl a ha) (hr a ha')
  · have nc : c ∉ taxa l := fun h => hd h (hr c hc')
    have nd : d ∉ taxa l := fun h => hd h (hr d he')
    exact nl (by simp [separates, hl a ha, hl b hb, nc, nd])
  · have na : a ∉ taxa l := fun h => hd h (hr a ha')
    have nb : b ∉ taxa l := fun h => hd h (hr b hb')
    exact nl (by simp [separates, hl c hc, hl d he, na, nb])
  · exact hd (hl c hc) (hr c hc')

/-- Let `p` be the leaf set of a subtree attached to a cycle. Suppose the side `s` of a cut
contains all of `p` or is disjoint from `p`, and separates the pairs `ab|cd`, but `p` itself
does not. No tree whose leaves all lie in `p` can have a separating clade for those pairs.
Sources: Willson and Warnow, *CAMUS*, Bioinformatics (2026), btag245, Lemma 1;
separation argument for nested cycles derived here. -/
theorem not_displays_inside_uncut_component {α : Type*} [DecidableEq α] (a b c d : α)
    (s p : List α) (inner : FreeMagma α) (labels : ∀ x ∈ taxa inner, x ∈ p)
    (whole : (∀ x ∈ p, x ∈ s) ∨ p.Disjoint s) (hs : separates (a, b, c, d) s = true)
    (hp : separates (a, b, c, d) p = false) : ¬ shows (a, b, c, d) inner = true := by
  intro hi
  have np : ¬ separates (a, b, c, d) p = true := by simp [hp]
  have n := fun h => np ((separates_iff a b c d p).mpr h)
  have sp := (separates_iff a b c d s).mp hs
  have pairs := displayed_pair hi
  have la := labels a
  have lb := labels b
  have lc := labels c
  have ld := labels d
  rcases whole with ins | dis
  · have ia := ins a
    have ib := ins b
    have ic := ins c
    have id' := ins d
    grind
  · have da := @dis a
    have db := @dis b
    have dc := @dis c
    have dd := @dis d
    grind

/-- Switch the incoming edge of the recipient of the ordered arc `(u,w)` in a binary tree:
prune the subtree at `w` and regraft it above `u`. For a non-tree arc the endpoints are distinct
nonroot addresses and the recipient is not ancestral to the donor. Return no tree when either
address is missing or pruning leaves no tree.
Sources: Willson and Warnow, *CAMUS*, Bioinformatics (2026), btag245, Definitions 1 and 3. -/
def switchTree {α : Type*} (t : FreeMagma α) (e : Arc) : Option (FreeMagma α) := do
  let _ ← lookup t e.1
  let moved ← lookup t e.2
  regraft e.1 e.2 moved [] t

/-- The score of the ordered arc above `(u,w)` counts occurrences of input `ab|cd` displayed
by its switched tree but not by the constraint tree. Switching prunes the subtree at `w`,
regrafts it above `u`, and suppresses unary nodes. Display means an edge separates the two
pairs. The constraint tree has distinct leaf labels, each quartet has four distinct labels in
that tree, and the endpoints for a non-tree arc are distinct nonroot vertices with `w` not an
ancestor of `u`; absent endpoints receive score zero.
Sources: J. Willson and T. Warnow, “CAMUS: scalable phylogenetic network estimation”,
Bioinformatics (2026), btag245, Definitions 1, 3–4 and equation (1). -/
def arcScore {α : Type*} [DecidableEq α] (t : FreeMagma α) (qs : List (α × α × α × α))
    (e : List Bool × List Bool) : Nat :=
  qs.countP fun q => !shows q t && (switchTree t e).any (shows q)

/-- Starting at vertex `v`, list the strict intermediate vertices on the downward route to
`v ++ p`, excluding both `v` and the endpoint. A path of length zero or one has no intermediate
vertices.
Sources: Willson and Warnow, *CAMUS*, Bioinformatics (2026), btag245, Definition 3;
path representation derived here. -/
def intermediates (v : Path) : Path → List Path
  | [] => []
  | [_] => []
  | b :: c :: rest => (v ++ [b]) :: intermediates (v ++ [b]) (c :: rest)

/-- For a valid arc above distinct nonroot vertices, its cycle contains the target (the LCA)
and the strict intermediate tree vertices on each arm; the new subdivision vertices are not
vertices of the constraint tree. The formula also handles a ghost donor at the target.
Sources: Willson and Warnow, *CAMUS*, Bioinformatics (2026), btag245, Definitions 2–3. -/
def cycleVertices (e : Arc) : List Path :=
  let v := lca e.1 e.2
  v :: (intermediates v (e.1.drop v.length) ++ intermediates v (e.2.drop v.length))

/-- For a list of ordered non-tree arcs with pairwise disjoint original-vertex cycle supports,
their targets (LCAs of their ordered pairs) are all distinct. In a level-1 extension the cycles
are vertex-disjoint, so this is the one-edge-per-target property.
Sources: Willson and Warnow, *CAMUS*, Bioinformatics (2026), btag245, Lemma 2. -/
theorem targets_nodup_of_disjoint_cycles (es : Plan)
    (h : es.Pairwise fun e d => (cycleVertices e).Disjoint (cycleVertices d)) :
    (es.map (fun e => lca e.1 e.2)).Nodup := by
  induction es with
  | nil => simp
  | cons e es ih =>
    obtain ⟨hd, ht⟩ := List.pairwise_cons.mp h
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih ht⟩
    intro he
    obtain ⟨d, hm, heq⟩ := List.mem_map.mp he
    have here : lca e.1 e.2 ∈ cycleVertices e := by simp [cycleVertices]
    have there : lca e.1 e.2 ∈ cycleVertices d := by rw [← heq]; simp [cycleVertices]
    exact hd d hm here there

/-- Starting at tree vertex `v`, follow the branch directions to an attachment. Return one child
address at each fork, then the endpoint. The published off-cycle rule takes the opposite child.
Reversing the test may select the subdivision vertex above the endpoint, for which the paper
defines no `M` entry. With `offCycle = false`, use the original child below it instead.
Sources: Willson and Warnow, *CAMUS*, Bioinformatics (2026), btag245,
equations (4)–(5) for the opposite-child choice; path traversal derived here. -/
def arm (offCycle : Bool) (v : Path) : Path → List Path
  | [] => [v]
  | b :: p =>
    (v ++ [if offCycle then !b else b]) :: arm offCycle (v ++ [b]) p

/-- For a valid ordered arc above `(u,w)` with target `v`, list the endpoint and side-subtree
addresses. The ordinary case follows both arms below `v`; a ghost donor at `v` follows only
the recipient arm, beginning at `v`. For `offCycle = true`, take the sibling of each traversed
edge. Reversing `l(x) ∉ γ` to `l(x) ∈ γ` can select a subdivision vertex with no `M` entry;
`false` uses the original child below that vertex, as in `arm`.
Sources: Willson and Warnow, *CAMUS*, Bioinformatics (2026), btag245,
equations (4)–(5) for the off-cycle choice. -/
def hanging (offCycle : Bool) (v u w : Path) : List Path :=
  let tailU := u.drop v.length
  let tailW := w.drop v.length
  match tailU, tailW with
  | [], _ => arm offCycle v tailW
  | b :: p, c :: q => arm offCycle (v ++ [b]) p ++ arm offCycle (v ++ [c]) q
  | _, [] => []

/-- Given all vertex addresses of a rooted full binary tree, list its no-arc and one-arc
transitions at an internal target `v`; a leaf has no transitions. Candidates have target `v`,
nonroot endpoints, and no recipient ancestral to the donor. The Boolean selects the side
subtrees as in `hanging`; the CAMUS recurrence uses `true`.
Sources: Willson and Warnow, *CAMUS*, Bioinformatics (2026), btag245,
§2.2, equations (2)–(5). -/
def rows (offCycle : Bool) (allNodes : List Path) (v : Path) : List Row :=
  if !allNodes.contains (v ++ [false]) then [] else
    (none, [v ++ [false], v ++ [true]]) :: allNodes.flatMap fun u =>
      allNodes.filterMap fun w =>
        if !u.isEmpty && !w.isEmpty && !(w.isPrefixOf u) && lca u w == v then
          some (some (u, w), hanging offCycle v u w)
        else none

/-- Sum a natural-valued single-arc weight over a list of ordered non-tree arcs.
Sources: Willson and Warnow, *CAMUS*, Bioinformatics (2026), btag245,
Lemma 1 and §2.2. -/
def weight (f : Arc → Nat) (es : Plan) : Nat := (es.map f).sum

private theorem weight_append (f : Arc → Nat) (a b : Plan) :
    weight f (a ++ b) = weight f a + weight f b := by simp [weight]

/-- From a list of arc assignments and the empty assignment, choose one of maximal total
natural-valued arc weight; break ties in favor of the later choice.
Sources: Willson and Warnow, *CAMUS*, Bioinformatics (2026), btag245,
§2.2, equations (2)–(3); tie convention derived here. -/
def pick (f : Arc → Nat) : List Plan → Plan
  | [] => []
  | p :: ps =>
    let best := pick f ps
    if weight f best < weight f p then p else best

/-- For an ordered forest of families of arc lists, enumerate every concatenation obtained by
choosing one list from each family. An empty forest has the single empty assignment.
Sources: Willson and Warnow, *CAMUS*, Bioinformatics (2026), btag245,
Theorem 1 (independence of hanging components); exhaustive enumeration derived here. -/
def products : List (List Plan) → List Plan
  | [] => [[]]
  | ps :: sets => ps.flatMap fun p => (products sets).map (p ++ ·)

/-- For a transition with optional new arc and ordered subtree roots, concatenate the arc, if
present, and the chosen assignment for each subtree.
Sources: Willson and Warnow, *CAMUS*, Bioinformatics (2026), btag245,
§2.2 (backtracking). -/
def combine (best : Path → Plan) (r : Row) : Plan :=
  r.1.toList ++ r.2.flatMap best

/-- For a transition, enumerate the optional root arc followed by every joint choice from the
subtree families.
Sources: Willson and Warnow, *CAMUS*, Bioinformatics (2026), btag245,
Theorem 1 (case decomposition); exhaustive enumeration derived here. -/
def expand (all : Path → List Plan) (r : Row) : List Plan :=
  (products (r.2.map all)).map (r.1.toList ++ ·)

/-- Backtrack through a list of vertices in reverse postorder using the supplied transition
rows. At each vertex choose the heaviest of the empty assignment and the combinations of
earlier subtree optima; an absent vertex returns the empty assignment.
Sources: Willson and Warnow, *CAMUS*, Bioinformatics (2026), btag245,
§2.2, equations (2)–(5). -/
def bestTable (f : Arc → Nat) (next : Path → List Row) (vs : List Path) (x : Path) : Plan :=
  ((fill vs).lookup x).getD []
where
  /-- Store the arc assignment at a vertex once so later transitions can look it up.
Sources: Willson and Warnow, *CAMUS*, Bioinformatics (2026), btag245, §2.2. -/
  fill : List Path → List (Path × Plan)
    | [] => []
    | v :: rest =>
      let previous := fill rest
      let get := fun i => (previous.lookup i).getD []
      (v, pick f ((next v).map (combine get))) :: previous

private theorem bestTable_cons (f : Arc → Nat) (next : Path → List Row) (v x : Path)
    (vs : List Path) : bestTable f next (v :: vs) x =
      if x = v then pick f ((next v).map (combine (bestTable f next vs)))
      else bestTable f next vs x := by
  by_cases h : x = v
  · subst x
    simp only [bestTable, bestTable.fill, List.lookup_cons_self, Option.getD_some]
    rfl
  · have hb : (x == v) = false := by
      cases he : x == v with
      | false => rfl
      | true => exact False.elim (h (eq_of_beq he))
    simp [bestTable, bestTable.fill, List.lookup_cons, h, hb]

/-- Enumerate, in reverse postorder, the empty assignment and every combination admitted by
the supplied transition rows; an absent vertex has only the empty assignment.
Sources: Willson and Warnow, *CAMUS*, Bioinformatics (2026), btag245,
Theorem 1 (recursive decomposition); exhaustive enumeration derived here. -/
def allTable (next : Path → List Row) : List Path → Path → List Plan
  | [], _ => [[]]
  | v :: vs, x =>
    let previous := allTable next vs
    if x = v then [] :: (next v).flatMap (expand previous) else previous x

private def Good (f : Arc → Nat) (p : Plan) (ps : List Plan) : Prop :=
  p ∈ ps ∧ ∀ z ∈ ps, weight f z ≤ weight f p

private theorem pick_good (f : Arc → Nat) (ps : List Plan) :
    Good f (pick f ps) ([] :: ps) := by
  induction ps with
  | nil => simp [Good, pick]
  | cons p ps ih =>
    obtain ⟨hm, hu⟩ := ih
    simp only [pick]
    split <;> rename_i h
    · refine ⟨by simp, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact Nat.zero_le _
      rcases List.mem_cons.mp hz with rfl | hz
      · exact Nat.le_refl _
      · exact Nat.le_trans (hu z (List.mem_cons_of_mem _ hz)) (Nat.le_of_lt h)
    · refine ⟨?_, ?_⟩
      · rcases List.mem_cons.mp hm with he | he
        · exact List.mem_cons.mpr (.inl he)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact Nat.zero_le _
      rcases List.mem_cons.mp hz with rfl | hz
      · exact Nat.le_of_not_gt h
      · exact hu z (List.mem_cons_of_mem _ hz)

private theorem products_good (f : Arc → Nat) (best : Path → Plan) (all : Path → List Plan)
    (h : ∀ x, Good f (best x) (all x)) (xs : List Path) :
    Good f (xs.flatMap best) (products (xs.map all)) := by
  induction xs with
  | nil => simp [Good, products]
  | cons x xs ih =>
    obtain ⟨hx, ux⟩ := h x
    obtain ⟨ht, ut⟩ := ih
    simp only [List.flatMap_cons, List.map_cons, products]
    refine ⟨List.mem_flatMap.mpr ⟨_, hx, List.mem_map.mpr ⟨_, ht, rfl⟩⟩, ?_⟩
    intro z hz
    obtain ⟨a, ha, hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz
    rw [weight_append, weight_append]
    exact Nat.add_le_add (ux a ha) (ut b hb)

private theorem combine_good (f : Arc → Nat) (best : Path → Plan) (all : Path → List Plan)
    (h : ∀ x, Good f (best x) (all x)) (r : Row) :
    Good f (combine best r) (expand all r) := by
  obtain ⟨hm, hu⟩ := products_good f best all h r.2
  refine ⟨List.mem_map.mpr ⟨_, hm, rfl⟩, ?_⟩
  intro z hz
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz
  simp only [combine, weight_append]
  exact Nat.add_le_add_left (hu b hb) _

private theorem table_good (f : Arc → Nat) (next : Path → List Row) (vs : List Path) (x : Path) :
    Good f (bestTable f next vs x) (allTable next vs x) := by
  induction vs generalizing x with
  | nil => simp [bestTable, bestTable.fill, allTable, Good]
  | cons v vs ih =>
    simp only [bestTable_cons, allTable]
    split
    · obtain ⟨hm, hu⟩ := pick_good f ((next v).map (combine (bestTable f next vs)))
      refine ⟨?_, ?_⟩
      · rcases List.mem_cons.mp hm with h | hm
        · exact List.mem_cons.mpr (.inl h)
        obtain ⟨r, hr, he⟩ := List.mem_map.mp hm
        rw [← he]
        exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r, hr, (combine_good _ _ _ ih r).1⟩)
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact Nat.zero_le _
      obtain ⟨r, hr, hs⟩ := List.mem_flatMap.mp hz
      exact Nat.le_trans ((combine_good _ _ _ ih r).2 z hs) <|
        hu _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r, hr, rfl⟩))
    · exact ih x

/-- On a rooted binary tree, the empty assignment or a recursively assembled list of non-tree
arcs: at a vertex, either use the two children, or take one ordered pair with that LCA and join
extensions of the subtrees hanging off its cycle. The donor may equal a nonroot target for a
ghost lineage; the recipient is not an ancestor of the donor. No arc attaches above the root.
The list enumerates assignments, not isomorphism classes, and may contain repeated assignments.
Sources: J. Willson and T. Warnow, “CAMUS: scalable phylogenetic network estimation”,
Bioinformatics (2026), btag245, Definitions 2–3 and Theorem 1, recursive decomposition. -/
def extensions {α : Type*} (t : FreeMagma α) : List (List (List Bool × List Bool)) :=
  let vs := nodes t []
  allTable (rows true vs) vs.reverse []

/-- For a rooted binary tree with distinct taxon labels and a list of quartet resolutions on
four distinct leaves each, select an assignment by scoring each candidate ordered arc and
backtracking through the subtree recurrence. The leaf score is zero; the no-arc row sums the
two child scores. The one-arc row adds the arc score and the endpoint and off-cycle subtree
scores, with no donor subtree term for a ghost lineage. Ties may be broken arbitrarily.
Sources: J. Willson and T. Warnow, “CAMUS: scalable phylogenetic network estimation”,
Bioinformatics (2026), btag245, §2.2, equations (1)–(5). -/
def optimize {α : Type*} [DecidableEq α] (t : FreeMagma α) (qs : List (α × α × α × α)) :
    List (List Bool × List Bool) :=
  let vs := nodes t []
  bestTable (arcScore t qs) (rows true vs) vs.reverse []

/-- For any rooted binary leaf-labelled constraint tree and list of quartet observations, the
backtracked arc list is a recursive extension and its sum of single-arc scores is at least
that of every recursive extension. Each observation counts with its multiplicity. This result
concerns the additive objective; it does not assume a score or an optimality oracle.
Sources: J. Willson and T. Warnow, “CAMUS: scalable phylogenetic network estimation”,
Bioinformatics (2026), btag245, §2.2, additive optimization step in Theorem 1. -/
theorem optimize_maximizes_arc_sum {α : Type*} [DecidableEq α] (t : FreeMagma α)
    (qs : List (α × α × α × α)) :
    optimize t qs ∈ extensions t ∧ ∀ es ∈ extensions t,
      (es.map (arcScore t qs)).sum ≤ ((optimize t qs).map (arcScore t qs)).sum :=
  table_good _ _ _ _

/-- Independently enumerate switches of a recursively assembled level-1 arc assignment, in
outer-to-inner order. Choose a displayed tree for the hanging subproblems first. Then either
keep the original incoming edge of the current recipient, or prune its subtree and attach it
to the donor. Missing endpoints contribute no switched tree. Repetitions are immaterial.
Sources: Willson and Warnow, *CAMUS*, Bioinformatics (2026), btag245, Definitions 1 and 3. -/
def displayedTrees {α : Type*} (t : FreeMagma α) : Plan → List (FreeMagma α)
  | [] => [t]
  | e :: es => (displayedTrees t es).flatMap fun tree => tree :: (switchTree tree e).toList

/-- Count input occurrences of `ab|cd` that are absent from the base tree and present in at
least one displayed tree, never summing over the number of witnesses. The input for the
phylogenetic interpretation consists of four distinct taxa per quartet, distinct leaf labels,
and the outer-to-inner list of non-tree arcs of a level-1 extension.
Sources: Willson and Warnow, *CAMUS*, Bioinformatics (2026), btag245, Definition 1. -/
def displayedScore {α : Type*} [DecidableEq α] (t : FreeMagma α) (qs : List (α × α × α × α))
    (es : Plan) : Nat :=
  qs.countP fun q => !shows q t && (displayedTrees t es).any (shows q)

/-- For any constraint tree, input quartet list, and ordered arc, scoring the two incoming-edge
choices of its one-reticulation network is exactly its single-arc score (with multiplicity).
The identity also holds for the stated totalized operations on missing endpoints.
Sources: Willson and Warnow, *CAMUS*, Bioinformatics (2026), btag245, Definitions 1 and 4. -/
theorem displayedScore_singleton {α : Type*} [DecidableEq α] (t : FreeMagma α)
    (qs : List (α × α × α × α)) (e : Arc) : displayedScore t qs [e] = arcScore t qs e := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    unfold displayedScore arcScore at ih ⊢
    simp only [List.countP_cons, ih]
    cases hs : switchTree t e <;> cases hq : shows q t <;> simp [displayedTrees, hs, hq]

/-- For any constraint tree, input list and arc list, the number of input occurrences newly
displayed relative to the base tree is bounded by the length of the input, counting repeats.
Sources: Willson and Warnow, *CAMUS*, Bioinformatics (2026), btag245, Definition 1;
counting bound derived here. -/
theorem displayedScore_le_length {α : Type*} [DecidableEq α] (t : FreeMagma α)
    (qs : List (α × α × α × α)) (es : Plan) : displayedScore t qs es ≤ qs.length :=
  List.countP_le_length

private theorem weight_add_observation {α : Type*} [DecidableEq α] (t : FreeMagma α)
    (q : α × α × α × α) (qs : List (α × α × α × α)) (es : Plan) :
    weight (arcScore t (q :: qs)) es =
      es.countP (fun e => !shows q t && (switchTree t e).any (shows q)) +
        weight (arcScore t qs) es := by
  induction es with
  | nil => simp [weight]
  | cons e es ih =>
    change arcScore t (q :: qs) e + weight (arcScore t (q :: qs)) es = _
    rw [ih]
    simp only [weight, arcScore, List.map_cons, List.sum_cons, List.countP_cons]
    split <;> omega

/-- Suppose that, for every input observation, precisely one arc of the given assignment
satisfies it in isolation if the network newly displays it, and none does otherwise. Then
counting newly displayed input quartets (with multiplicity) equals summing the single-arc
scores. The hypothesis is about individual switches, not about their total scores.
Sources: Willson and Warnow, *CAMUS*, Bioinformatics (2026), btag245, Lemma 1 and equation (1)
(counting consequence of unique credit). -/
theorem displayedScore_eq_sum_of_unique_credit {α : Type*} [DecidableEq α] (t : FreeMagma α)
    (qs : List (α × α × α × α)) (es : Plan)
    (credit : ∀ q ∈ qs, es.countP (fun e => !shows q t && (switchTree t e).any (shows q)) =
      if !shows q t && (displayedTrees t es).any (shows q) then 1 else 0) :
    displayedScore t qs es = (es.map (arcScore t qs)).sum := by
  change displayedScore t qs es = weight (arcScore t qs) es
  induction qs with
  | nil =>
    have h : ∀ xs : Plan, weight (arcScore t []) xs = 0 := by
      intro xs
      induction xs with
      | nil => rfl
      | cons e es ih => simpa [weight, arcScore] using ih
    simp [displayedScore, h]
  | cons q qs ih =>
    rw [weight_add_observation, credit q (by simp)]
    have h := ih (fun x hx => credit x (List.mem_cons_of_mem _ hx))
    simp only [displayedScore, List.countP_cons] at h ⊢
    rw [h]
    split <;> omega

/-- If every recursively assembled extension assigns each newly displayed input quartet to
exactly one individually satisfying arc and every other input quartet to none, the CAMUS
backtrack is feasible and maximizes the count of newly displayed input occurrences over these
extensions. The score is tested by independently choosing the incoming edge at each reticulation.
Sources: Willson and Warnow, *CAMUS*, Bioinformatics (2026), btag245, Theorem 1;
unique-credit hypothesis as in Lemma 1. -/
theorem optimize_displayed_of_unique_credit {α : Type*} [DecidableEq α] (t : FreeMagma α)
    (qs : List (α × α × α × α))
    (credit : ∀ es ∈ extensions t, ∀ q ∈ qs,
      es.countP (fun e => !shows q t && (switchTree t e).any (shows q)) =
        if !shows q t && (displayedTrees t es).any (shows q) then 1 else 0) :
    optimize t qs ∈ extensions t ∧ ∀ es ∈ extensions t,
      displayedScore t qs es ≤ displayedScore t qs (optimize t qs) := by
  obtain ⟨hm, hu⟩ := optimize_maximizes_arc_sum t qs
  refine ⟨hm, fun es he => ?_⟩
  rw [displayedScore_eq_sum_of_unique_credit t qs es (credit es he),
    displayedScore_eq_sum_of_unique_credit t qs _ (credit _ hm)]
  exact hu es he

end Phylogenetics.CAMUS
