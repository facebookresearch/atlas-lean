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
Unlike the source's projection, a projection's top may sit below gap columns at the common root
(see `admissible`).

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

/-- The parent map of a shape `p`: `none` at the root `0`, and `some (p i)`, read as a vertex of
`Fin (n + 1)`, at vertex `i + 1`. -/
def parent? {n : ℕ} (p : Shape n) : Fin (n + 1) → Option (Fin (n + 1)) :=
  Fin.cases none fun i ↦ some ⟨(p i).val, by have h := (p i).isLt; have hi := i.isLt; omega⟩

/-- A gap, a single vertex, or the ordered pair (intermediate vertex, end vertex) of a join. -/
abbrev Block (V : Type*) := Option (Option V × V)

/-- A raw code for a common tree and its two projection maps: a number of rows between `1` and
`n + m + 2`, a shape on those rows, and a pair of blocks for each row. A code need not be an
admissible alignment, and different numberings may code the same alignment. -/
abbrev Code (n m : ℕ) := Σ k : Fin (n + m + 2),
  Shape k.val × (Fin (k.val + 1) → Block (Fin (n + 1)) × Block (Fin (m + 1)))

/-- The nearest occupied ancestor in one projection of the common tree. Start strictly above
`i`, skip gap columns and stop after at most the number of vertices. -/
def projectedParent? {V : Type*} {k : ℕ} (p : Shape k) (f : Fin (k + 1) → Block V)
    (i : Fin (k + 1)) : Option V :=
  let step (cursor : Option (Fin (k + 1))) (_ : ℕ) :=
    match cursor with
    | none => none
    | some j => if (f j).isSome then some j else parent? p j
  -- An occupied column is a fixed point. Each other step goes strictly towards the root.
  match (List.range (k + 1)).foldl step (parent? p i) with
  | none => none
  | some j => (f j).map Prod.snd

/-- Test both projections of the *same* common tree. Each has a single top vertex and no
repeated vertex. Global projections must cover all vertices; local ones need only follow
actual parent edges below the chosen top. A joined block must face an ordinary incoming arc,
not a gap, another join, or a projected root.

This is a variant of the source's alignment. Hufsky et al. project by contracting the edges
that end at gap-labelled nodes, so the common root must carry the roots of both inputs. Here
each projection only needs a unique top of its own, so a projection's top may sit below gap
columns at the common root (leading gaps). For example, two single-vertex inputs are aligned
by an edge from the column `(left root, gap)` to the column `(gap, right root)`. The feasible
set, and so its optimum, is therefore larger than the source's. -/
def admissible {n m : ℕ} (whole : Bool) (t : Shape n) (u : Shape m) (c : Code n m) : Bool :=
  let p := c.2.1
  let l := fun i ↦ (c.2.2 i).1
  let r := fun i ↦ (c.2.2 i).2
  let rows := List.ofFn (id : Fin (c.1.val + 1) → Fin (c.1.val + 1))
  let projects (d : ℕ) (tree : Shape d) (f : Fin (c.1.val + 1) → Block (Fin (d + 1))) : Bool :=
    let used := rows.flatMap fun i ↦
      match f i with
      | none => []
      | some (none, x) => [x]
      | some (some y, x) => [y, x]
    decide used.Nodup &&
      (!whole || (List.ofFn (id : Fin (d + 1) → Fin (d + 1))).all fun x ↦ used.contains x) &&
      used.any fun root ↦ rows.all fun i ↦
        match f i with
        | none => true
        | some (mid, x) =>
          let first := mid.getD x
          (match projectedParent? p f i with
           | none => first == root
           | some y => parent? tree first == some y) &&
          (match mid with
           | none => true
           | some y => parent? tree x == some y)
  projects n t l && projects m u r && rows.all fun i ↦
    let jl := ((l i).bind Prod.fst).isSome
    let jr := ((r i).bind Prod.fst).isSome
    ((l i).isSome || (r i).isSome) &&
      (!(jl || jr) || ((l i).isSome && (r i).isSome && !(jl && jr) &&
        (projectedParent? p l i).isSome && (projectedParent? p r i).isSome))

/-- Arc similarity with separate gap arguments, and a join charge with `penalty ≤ 0`. -/
structure Scoring (M : Type*) (S : Type*) [Zero S] [LE S] where
  /-- Compare incoming labels, allowing either coordinate to be absent. -/
  similarity : Option M → Option M → S
  /-- The same additive charge for a join on either side. -/
  penalty : S
  /-- The join charge is nonpositive: `penalty ≤ 0`. -/
  penalty_nonpos : penalty ≤ 0

/-- The score of a code: for each row, the similarity of its two incoming labels when at least
one exists, plus one `penalty` when the row contains at least one joined block. A projected root
contributes no incoming arc, and a two-arc block contributes the product of its arcs in
parent-to-child order. -/
def score {n m : ℕ} {M : Type*} {S : Type*} [Monoid M] [AddCommMonoid S] [LE S]
    (s : Scoring M S) (left : Fin n → M) (right : Fin m → M) (c : Code n m) : S :=
  let l := fun i ↦ (c.2.2 i).1
  let r := fun i ↦ (c.2.2 i).2
  let incoming (d : ℕ) (arc : Fin d → M) (a : Option (Fin (d + 1)))
      (b : Block (Fin (d + 1))) : Option M :=
    let edge : Fin (d + 1) → Option M := Fin.cases none (fun i ↦ some (arc i))
    match a, b with
    | some _, some (none, x) => edge x
    | some _, some (some y, x) =>
      match edge y, edge x with
      | some first, some last => some (first * last)
      | _, _ => none
    | _, _ => none
  ∑ i : Fin (c.1.val + 1),
    let a := incoming n left (projectedParent? c.2.1 l i) (l i)
    let b := incoming m right (projectedParent? c.2.1 r i) (r i)
    (if a.isSome || b.isSome then s.similarity a b else 0) +
      (if ((l i).bind Prod.fst).isSome || ((r i).bind Prod.fst).isSome then s.penalty else 0)

/-- All valid codes, obtained by filtering a finite type independent of the scoring rule. -/
noncomputable def feasible {n m : ℕ} (whole : Bool) (t : Shape n) (u : Shape m) :
    Finset (Code n m) := by
  classical
  exact Finset.univ.filter fun c ↦ admissible whole t u c = true

/-- The maximum on a nonempty feasible set, without introducing a spurious zero in the
 global case when every feasible score is negative. -/
noncomputable def optimum {n m : ℕ} {M : Type*} {S : Type*}
    [Monoid M] [AddCommMonoid S] [LinearOrder S]
    (whole : Bool) (t : Shape n) (u : Shape m) (s : Scoring M S) (l : Fin n → M) (r : Fin m → M)
    (h : (feasible whole t u).Nonempty) : S :=
  ((feasible whole t u).image (score s l r)).max' (h.image _)

/-- The optimum is realized by a feasible common tree and dominates every feasible score. -/
theorem optimum_spec {n m : ℕ} {M : Type*} {S : Type*} [Monoid M] [AddCommMonoid S] [LinearOrder S]
    (whole : Bool) (t : Shape n) (u : Shape m) (s : Scoring M S) (l : Fin n → M) (r : Fin m → M)
    (h : (feasible whole t u).Nonempty) :
    (∃ c ∈ feasible whole t u, score s l r c = optimum whole t u s l r h) ∧
      ∀ c ∈ feasible whole t u, score s l r c ≤ optimum whole t u s l r h := by
  constructor
  · exact Finset.mem_image.mp (Finset.max'_mem _ _)
  · intro c hc
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hc)

/-- The local feasible set is nonempty. -/
theorem feasible_local_nonempty {n m : ℕ} (t : Shape n) (u : Shape m) :
    (feasible false t u).Nonempty := by
  classical
  let root (d : ℕ) : Fin (d + 1) := ⟨0, Nat.zero_lt_succ d⟩
  let c : Code n m := ⟨⟨0, Nat.zero_lt_succ _⟩, fun i ↦ i.elim0,
    fun _ ↦ (some (none, root n), some (none, root m))⟩
  -- One row carrying the two input roots. Neither coverage test nor either input parent
  -- function is needed.
  have hc : admissible false t u c = true := by rfl
  exact ⟨c, by simpa only [feasible, Finset.mem_filter, Finset.mem_univ, true_and] using hc⟩

end UnorderedTreeAlignment
