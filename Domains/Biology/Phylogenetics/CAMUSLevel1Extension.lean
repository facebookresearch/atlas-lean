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

private abbrev Path := List Bool
private abbrev Arc := Path × Path
private abbrev Plan := List Arc
private abbrev Row := Option Arc × List Path

private def nodes {α : Type*} (t : FreeMagma α) (v : Path) : List Path :=
  match t with
  | .of _ => [v]
  | .mul l r => nodes l (v ++ [false]) ++ nodes r (v ++ [true]) ++ [v]

private def lookup {α : Type*} (t : FreeMagma α) : Path → Option (FreeMagma α)
  | [] => some t
  | b :: p => match t with
    | .of _ => none
    | .mul l r => lookup (if b then r else l) p

private def lca : Path → Path → Path
  | a :: u, b :: w => if a = b then a :: lca u w else []
  | _, _ => []

private def joinOptional {α : Type*} : Option (FreeMagma α) → Option (FreeMagma α) →
    Option (FreeMagma α)
  | some l, some r => some (.mul l r)
  | l, none => l
  | none, r => r

private def regraft {α : Type*} (u w : Path) (moved : FreeMagma α) (v : Path)
    (t : FreeMagma α) : Option (FreeMagma α) :=
  if v = w then none else
    let rest := match t with
      | .of a => some (.of a)
      | .mul l r => joinOptional (regraft u w moved (v ++ [false]) l)
          (regraft u w moved (v ++ [true]) r)
    if v = u then joinOptional rest (some moved) else rest

private def taxa {α : Type*} : FreeMagma α → List α
  | .of a => [a]
  | .mul l r => taxa l ++ taxa r

private def shows {α : Type*} [DecidableEq α] (q : α × α × α × α) (t : FreeMagma α) : Bool :=
  let (a, b, c, d) := q
  let xs := taxa t
  let ab := xs.contains a && xs.contains b && !xs.contains c && !xs.contains d
  let cd := xs.contains c && xs.contains d && !xs.contains a && !xs.contains b
  ab || cd || match t with
    | .of _ => false
    | .mul l r => shows q l || shows q r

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
  match lookup t e.1, lookup t e.2 with
  | some _, some moved => match regraft e.1 e.2 moved [] t with
    | some s => qs.countP fun q => !shows q t && shows q s
    | none => 0
  | _, _ => 0

private def arm (offCycle : Bool) (v : Path) : Path → List Path
  | [] => [v]
  | b :: p =>
    (v ++ [if offCycle then !b else b]) :: arm offCycle (v ++ [b]) p

private def hanging (offCycle : Bool) (v u w : Path) : List Path :=
  let tailU := u.drop v.length
  let tailW := w.drop v.length
  match tailU, tailW with
  | [], _ => arm offCycle v tailW
  | b :: p, c :: q => arm offCycle (v ++ [b]) p ++ arm offCycle (v ++ [c]) q
  | _, [] => []

private def rows (offCycle : Bool) (allNodes : List Path) (v : Path) : List Row :=
  if !allNodes.contains (v ++ [false]) then [] else
    (none, [v ++ [false], v ++ [true]]) :: allNodes.flatMap fun u =>
      allNodes.filterMap fun w =>
        if !u.isEmpty && !w.isEmpty && !(w.isPrefixOf u) && lca u w == v then
          some (some (u, w), hanging offCycle v u w)
        else none

private def weight (f : Arc → Nat) (es : Plan) : Nat := (es.map f).sum

private theorem weight_append (f : Arc → Nat) (a b : Plan) :
    weight f (a ++ b) = weight f a + weight f b := by simp [weight]

private def pick (f : Arc → Nat) : List Plan → Plan
  | [] => []
  | p :: ps =>
    let best := pick f ps
    if weight f best < weight f p then p else best

private def products : List (List Plan) → List Plan
  | [] => [[]]
  | ps :: sets => ps.flatMap fun p => (products sets).map (p ++ ·)

private def combine (best : Path → Plan) (r : Row) : Plan :=
  r.1.toList ++ r.2.flatMap best

private def expand (all : Path → List Plan) (r : Row) : List Plan :=
  (products (r.2.map all)).map (r.1.toList ++ ·)

private def bestTable (f : Arc → Nat) (next : Path → List Row) : List Path → Path → Plan
  | [], _ => []
  | v :: vs, x =>
    let previous := bestTable f next vs
    if x = v then pick f ((next v).map (combine previous)) else previous x

private def allTable (next : Path → List Row) : List Path → Path → List Plan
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
      · exact le_rfl
      · exact (hu z (List.mem_cons_of_mem _ hz)).trans h.le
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
    exact (weight_append f a b).le.trans <| (Nat.add_le_add (ux a ha) (ut b hb)).trans
      (weight_append f _ _).symm.le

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
  | nil => simp [bestTable, allTable, Good]
  | cons v vs ih =>
    simp only [bestTable, allTable]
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
      exact ((combine_good _ _ _ ih r).2 z hs).trans <|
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

end Phylogenetics.CAMUS
