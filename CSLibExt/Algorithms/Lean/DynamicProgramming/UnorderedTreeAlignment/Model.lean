/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.OfFn

/-!
# Common alignments of two unordered rooted trees

Number vertices after their parents; the numbering imposes no order on siblings. A column
contains a gap, a vertex, or two consecutive vertices on each side. Erase gaps separately
on each side, splicing their children upwards. Expand a two-vertex block into a path.
The projected parent edges must then be exactly those of the selected connected induced
subtree, or of the entire input for a global alignment.

A join here consumes two consecutive arcs against one. Its intermediate vertex belongs to
that column alone: this model makes no assertion about variants which reuse an intermediate
arc across several joins. The finite maximum is a specification, not a fast algorithm.

Source: F. Hufsky et al., *Fast alignment of fragmentation trees* (2012), §§2–3,
<https://doi.org/10.1093/bioinformatics/bts207>. Only the abstract tree operations are used.
-/

@[expose] public section

open scoped BigOperators

namespace UnorderedTreeAlignment

/-- A rooted tree on `Fin (n+1)`: the parent of vertex `i+1` is chosen among `0,…,i`.
Each vertex other than `0` has one parent, and following parents strictly decreases the index. -/
abbrev Shape (n : ℕ) := (i : Fin n) → Fin (i.val + 1)

/-- The root has no parent. -/
def parent? {n : ℕ} (p : Shape n) : Fin (n + 1) → Option (Fin (n + 1)) :=
  Fin.cases none fun i ↦ some ⟨(p i).val, by have h := (p i).isLt; have hi := i.isLt; omega⟩

/-- A gap, a single vertex, or the ordered pair (intermediate vertex, end vertex) of a join. -/
abbrev Block (V : Type*) := Option (Option V × V)

/-- A finite code for a common tree and its two projection maps. No valid column is a double
 gap, and each input vertex occurs at most once; thus `n+m+2` columns suffice for trees with
 `n+1` and `m+1` vertices. Different numberings may code the same alignment. -/
abbrev Code (n m : ℕ) := Σ k : Fin (n + m + 2),
  Shape k.val × (Fin (k.val + 1) → Block (Fin (n + 1)) × Block (Fin (m + 1)))

private def visits {V : Type*} : Block V → List V
  | none => []
  | some (none, x) => [x]
  | some (some y, x) => [y, x]

private def isJoin {V : Type*} : Block V → Bool
  | some (some _, _) => true
  | _ => false

-- The first occupied column on a parent chain, ignoring gaps in just this coordinate.
private def nearest {V : Type*} {k : ℕ} (p : Shape k) (f : Fin (k + 1) → Block V) :
    ℕ → Option (Fin (k + 1)) → Option V
  | 0, _ => none
  | _ + 1, none => none
  | fuel + 1, some i =>
    match f i with
    | some (_, x) => some x
    | none => nearest p f fuel (parent? p i)

private def above {V : Type*} {k : ℕ} (p : Shape k) (f : Fin (k + 1) → Block V)
    (i : Fin (k + 1)) : Option V := nearest p f (k + 1) (parent? p i)

private def links {n : ℕ} (t : Shape n) (r : Fin (n + 1)) (a : Option (Fin (n + 1))) :
    Block (Fin (n + 1)) → Bool
  | none => true
  | some (mid, x) =>
    let first := mid.getD x
    (match a with
     | none => first == r
     | some u => parent? t first == some u) &&
    (match mid with
     | none => true
     | some y => parent? t x == some y)

private def projects {n k : ℕ} (whole : Bool) (t : Shape n) (p : Shape k)
    (f : Fin (k + 1) → Block (Fin (n + 1))) : Bool :=
  let rows := List.ofFn (id : Fin (k + 1) → Fin (k + 1))
  let used := rows.flatMap fun i ↦ visits (f i)
  decide used.Nodup &&
    (!whole || (List.ofFn (id : Fin (n + 1) → Fin (n + 1))).all fun x ↦ used.contains x) &&
    used.any fun r ↦ rows.all fun i ↦ links t r (above p f i) (f i)

/-- Test both projections of the *same* common tree. Each has a single top vertex and no
repeated vertex. Global projections must cover all vertices; local ones need only follow
actual parent edges below the chosen top. A joined block must face an ordinary incoming arc,
not a gap, another join, or a projected root. -/
def admissible {n m : ℕ} (whole : Bool) (t : Shape n) (u : Shape m) (c : Code n m) : Bool :=
  let p := c.2.1
  let l := fun i ↦ (c.2.2 i).1
  let r := fun i ↦ (c.2.2 i).2
  projects whole t p l && projects whole u p r &&
    (List.ofFn (id : Fin (c.1.val + 1) → Fin (c.1.val + 1))).all fun i ↦
      ((l i).isSome || (r i).isSome) &&
      (!(isJoin (l i) || isJoin (r i)) ||
        ((l i).isSome && (r i).isSome && !(isJoin (l i) && isJoin (r i)) &&
          (above p l i).isSome && (above p r i).isSome))

/-- Arc similarity with separate gap arguments and a single nonpositive charge per join. -/
structure Scoring (M S : Type*) [Zero S] [LE S] where
  /-- Compare incoming labels, allowing either coordinate to be absent. -/
  similarity : Option M → Option M → S
  /-- The same additive charge for a join on either side. -/
  penalty : S
  /-- A join adds no bonus beyond the comparison of the composed label. -/
  penalty_nonpos : penalty ≤ 0

private def incoming {n : ℕ} {M : Type*} [Monoid M] (arc : Fin n → M)
    (a : Option (Fin (n + 1))) (b : Block (Fin (n + 1))) : Option M := do
  let _ ← a
  let (mid, x) ← b
  let edge : Fin (n + 1) → Option M := Fin.cases none (fun i ↦ some (arc i))
  let last ← edge x
  match mid with
  | none => return last
  | some y => return (← edge y) * last

/-- Sum of arc comparisons. A projected root contributes no incoming arc. A two-arc block
contributes the product in parent-to-child order and incurs the join penalty exactly once. -/
def score {n m : ℕ} {M S : Type*} [Monoid M] [AddCommMonoid S] [LE S]
    (s : Scoring M S) (left : Fin n → M) (right : Fin m → M) (c : Code n m) : S :=
  let l := fun i ↦ (c.2.2 i).1
  let r := fun i ↦ (c.2.2 i).2
  ∑ i : Fin (c.1.val + 1),
    let a := incoming left (above c.2.1 l i) (l i)
    let b := incoming right (above c.2.1 r i) (r i)
    (if a.isSome || b.isSome then s.similarity a b else 0) +
      (if isJoin (l i) || isJoin (r i) then s.penalty else 0)

/-- All valid codes, obtained by filtering a finite type independent of the scoring rule. -/
noncomputable def feasible {n m : ℕ} (whole : Bool) (t : Shape n) (u : Shape m) :
    Finset (Code n m) := by
  classical
  exact Finset.univ.filter fun c ↦ admissible whole t u c = true

/-- The maximum on a nonempty feasible set, without introducing a spurious zero in the
 global case when every feasible score is negative. -/
noncomputable def optimum {n m : ℕ} {M S : Type*} [Monoid M] [AddCommMonoid S] [LinearOrder S]
    (whole : Bool) (t : Shape n) (u : Shape m) (s : Scoring M S) (l : Fin n → M) (r : Fin m → M)
    (h : (feasible whole t u).Nonempty) : S :=
  ((feasible whole t u).image (score s l r)).max' (h.image _)

/-- The optimum is realized by a feasible common tree and dominates every feasible score. -/
theorem optimum_spec {n m : ℕ} {M S : Type*} [Monoid M] [AddCommMonoid S] [LinearOrder S]
    (whole : Bool) (t : Shape n) (u : Shape m) (s : Scoring M S) (l : Fin n → M) (r : Fin m → M)
    (h : (feasible whole t u).Nonempty) :
    (∃ c ∈ feasible whole t u, score s l r c = optimum whole t u s l r h) ∧
      ∀ c ∈ feasible whole t u, score s l r c ≤ optimum whole t u s l r h := by
  constructor
  · exact Finset.mem_image.mp (Finset.max'_mem _ _)
  · intro c hc
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hc)

/-- A local alignment can always consist just of the two selected top vertices. -/
theorem feasible_local_nonempty {n m : ℕ} (t : Shape n) (u : Shape m) :
    (feasible false t u).Nonempty := by
  classical
  let c : Code n m := ⟨⟨0, by omega⟩, fun i ↦ i.elim0, fun _ ↦ (some (none, 0), some (none, 0))⟩
  refine ⟨c, ?_⟩
  simp only [feasible, Finset.mem_filter, Finset.mem_univ, true_and]
  simp [c, admissible, projects, List.ofFn_succ, visits, links, above, parent?, nearest, isJoin]

end UnorderedTreeAlignment
