/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.ConvexPolygonTangents
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tangent searches on a square

The first tests check the search model: `cyclicNext` wraps around, `run` follows the answers
through a hand-built search and counts only the queries on the path it takes, and `queryPoint` and
`answer` resolve an index and a sign on the square with corners `(0, 0)` and `(2, 2)`.

`MeetsSpec C searches` is the theorem's conclusion for that square, for a constant `C` and two
searches over its four vertices: from every point outside the square, the searches return vertices
on two distinct supporting lines through the point, every supporting line through the point and a
vertex is one of these two, and the searches ask at most `C * (1 + Nat.log2 4)` orientation tests
together. The square satisfies `CyclicConvex`, so the theorem gives such a constant and searches.
Every pair of searches meeting the specification returns vertices `1` and `2`, in some order, from
`(3, 1)`. From `(3, 0)`, on the line through the bottom side, it returns vertex `2` and one of the
vertices `0` and `1`, in some order.
-/

open Cslib.Algorithms.Lean.Geometry
open Cslib.Algorithms.Lean.Geometry.TangentSearch

/-! ### The search model -/

-- The successor of the last index is the first one: the closing edge.
example : cyclicNext (3 : Fin 4) = 0 ∧ cyclicNext (1 : Fin 4) = 2 := by decide

/-- A search over four vertices: one query at the root, two queries in its left child and none in
its right child. -/
private def probe : Search 4 0 4 :=
  .branch (by decide) [(Fin.last 4, 0, 1)] (fun signs => signs == [.lt])
    (fun _ => .branch (by decide) [(Fin.last 4, 1, 2), (Fin.last 4, 2, 3)] (fun _ => false)
      (fun _ => .leaf 0 (by decide)) (fun _ => .leaf 1 (by decide)))
    (fun _ => .branch (by decide) [] (fun _ => true)
      (fun _ => .leaf 2 (by decide)) (fun _ => .leaf 3 (by decide)))

-- `run` follows the answers and counts only the queries on the path it takes.
example : run (fun _ => .lt) probe = (1, 3) := by decide
example : run (fun _ => .gt) probe = (2, 1) := by decide

/-! ### The theorem on the square -/

/-- The square with opposite corners `(0, 0)` and `(2, 2)`, in counterclockwise order. -/
private noncomputable def square : Array (ℝ × ℝ) := #[(0, 0), (2, 0), (2, 2), (0, 2)]

-- Index `4` addresses the external point, the others address vertices.
example : queryPoint square (3, 1) (Fin.last 4) = (3, 1) ∧
    queryPoint square (3, 1) 2 = (2, 2) := by
  simp [queryPoint, square]

-- `answer` reports the sign of `direction`: here `direction (3, 1) (2, 0) (2, 2) = 2`.
example : answer square (3, 1) (Fin.last 4, 1, 2) = .gt := by
  norm_num [answer, queryPoint, square, direction, cross]

/-- A point strictly beyond a closed half-plane that contains a set lies outside the set's convex
hull. -/
private theorem notMem_convexHull_of_le {S : Set (ℝ × ℝ)} (a b c : ℝ)
    (hS : S ⊆ {z | a * z.1 + b * z.2 ≤ c}) {q : ℝ × ℝ} (hq : c < a * q.1 + b * q.2) :
    q ∉ convexHull ℝ S := by
  intro h
  have hconv : Convex ℝ {z : ℝ × ℝ | a * z.1 + b * z.2 ≤ c} :=
    convex_halfSpace_le
      ⟨fun x y => by simp only [Prod.fst_add, Prod.snd_add]; ring,
        fun r x => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring⟩ c
  exact (convexHull_min hS hconv h).not_gt hq

private theorem square_mem (i : Fin square.size) : square[i] ∈ carrier square :=
  subset_convexHull ℝ _ ⟨i, rfl⟩

private theorem square_cyclicConvex : CyclicConvex square := by
  refine ⟨?_, -1, Or.inr rfl, ?_⟩
  · intro s x hx
    by_contra hxs
    revert hx
    change square[x] ∉ convexHull ℝ ((fun i : Fin square.size => square[i]) '' s)
    fin_cases x
    · refine notMem_convexHull_of_le (-1) (-1) (-2) ?_ (by norm_num [square])
      rintro _ ⟨y, hy, rfl⟩
      fin_cases y
      · exact absurd hy hxs
      all_goals norm_num [square]
    · refine notMem_convexHull_of_le 1 (-1) 0 ?_ (by norm_num [square])
      rintro _ ⟨y, hy, rfl⟩
      fin_cases y
      · norm_num [square]
      · exact absurd hy hxs
      all_goals norm_num [square]
    · refine notMem_convexHull_of_le 1 1 2 ?_ (by norm_num [square])
      rintro _ ⟨y, hy, rfl⟩
      fin_cases y
      · norm_num [square]
      · norm_num [square]
      · exact absurd hy hxs
      · norm_num [square]
    · refine notMem_convexHull_of_le (-1) 1 0 ?_ (by norm_num [square])
      rintro _ ⟨y, hy, rfl⟩
      fin_cases y
      · norm_num [square]
      · norm_num [square]
      · norm_num [square]
      · exact absurd hy hxs
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [square, cyclicNext, direction, cross]

private theorem square_exterior {p : ℝ × ℝ} (hp : 2 < p.1) : p ∉ carrier square := by
  refine notMem_convexHull_of_le 1 0 2 ?_ (by linarith)
  rintro _ ⟨i, rfl⟩
  fin_cases i <;> norm_num [square]

/-- The line through `p` and vertex `i` has vertices `j` and `k` strictly on opposite sides. -/
private theorem not_supports {p : ℝ × ℝ} {i : Fin square.size} (j k : Fin square.size)
    (hj : direction p square[i] square[j] < 0) (hk : 0 < direction p square[i] square[k]) :
    ¬Supports square p i := by
  rintro ⟨-, h | h⟩
  · exact (h _ (square_mem j)).not_gt hj
  · exact (h _ (square_mem k)).not_gt hk

/-- The theorem's conclusion for the square, for a constant `C` and two searches over its four
vertices: from every point `p` outside the square, the searches return vertices on two distinct
supporting lines through `p`, every supporting line through `p` and a vertex is one of these two,
and the searches ask at most `C * (1 + Nat.log2 4)` orientation tests together. -/
private def MeetsSpec (C : ℕ)
    (searches : Search square.size 0 square.size × Search square.size 0 square.size) : Prop :=
  ∀ p : ℝ × ℝ, p ∉ carrier square →
    let first := run (answer square p) searches.1
    let second := run (answer square p) searches.2
    Supports square p first.1 ∧ Supports square p second.1 ∧
      contactLine square p first.1 ≠ contactLine square p second.1 ∧
      (∀ i : Fin square.size, Supports square p i →
        contactLine square p i = contactLine square p first.1 ∨
          contactLine square p i = contactLine square p second.1) ∧
      first.2 + second.2 ≤ C * (1 + square.size.log2)

/-- The theorem gives a constant and two searches meeting the specification. -/
example : ∃ (C : ℕ)
    (searches : Search square.size 0 square.size × Search square.size 0 square.size),
      MeetsSpec C searches := by
  obtain ⟨C, searches, h⟩ := tangents_logarithmic_orientation_tests
  exact ⟨C, searches square.size (by decide), fun p hp =>
    h square (by decide) p square_cyclicConvex hp⟩

/-- Every pair of searches meeting the specification returns, seen from `(3, 1)`, vertices `1` and
`2`, in some order. -/
example (C : ℕ) (searches : Search square.size 0 square.size × Search square.size 0 square.size)
    (h : MeetsSpec C searches) :
    let first := (run (answer square (3, 1)) searches.1).1
    let second := (run (answer square (3, 1)) searches.2).1
    first.val = 1 ∧ second.val = 2 ∨ first.val = 2 ∧ second.val = 1 := by
  obtain ⟨h1, h2, hne, -, -⟩ := h (3, 1) (square_exterior (by norm_num))
  have hsupp : ∀ i : Fin square.size, Supports square (3, 1) i → i.val = 1 ∨ i.val = 2 := by
    intro i hi
    fin_cases i
    · exact absurd hi (not_supports ⟨1, by decide⟩ ⟨3, by decide⟩
        (by norm_num [square, direction, cross]) (by norm_num [square, direction, cross]))
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hi (not_supports ⟨0, by decide⟩ ⟨2, by decide⟩
        (by norm_num [square, direction, cross]) (by norm_num [square, direction, cross]))
  have hval := Fin.val_injective.ne (fun heq : _ = _ => hne (congrArg _ heq))
  rcases hsupp _ h1 with e1 | e1 <;> rcases hsupp _ h2 with e2 | e2 <;> omega

/-- Every pair of searches meeting the specification returns, seen from `(3, 0)` on the line
through the bottom side, vertex `2` and one of the vertices `0` and `1`, in some order. -/
example (C : ℕ) (searches : Search square.size 0 square.size × Search square.size 0 square.size)
    (h : MeetsSpec C searches) :
    let first := (run (answer square (3, 0)) searches.1).1
    let second := (run (answer square (3, 0)) searches.2).1
    first.val ≤ 1 ∧ second.val = 2 ∨ first.val = 2 ∧ second.val ≤ 1 := by
  obtain ⟨h1, h2, hne, -, -⟩ := h (3, 0) (square_exterior (by norm_num))
  have hsupp : ∀ i : Fin square.size, Supports square (3, 0) i → i.val ≤ 2 := by
    intro i hi
    fin_cases i
    · simp
    · simp
    · simp
    · exact absurd hi (not_supports ⟨0, by decide⟩ ⟨2, by decide⟩
        (by norm_num [square, direction, cross]) (by norm_num [square, direction, cross]))
  have hline : ∀ i : Fin square.size, i.val ≤ 1 →
      contactLine square (3, 0) i = {x | x.2 = 0} := by
    intro i hi
    ext x
    fin_cases i
    · norm_num [contactLine, square, direction, cross]
    · norm_num [contactLine, square, direction, cross]
    all_goals simp at hi
  have hval := Fin.val_injective.ne (fun heq : _ = _ => hne (congrArg _ heq))
  have e1 := hsupp _ h1
  have e2 := hsupp _ h2
  by_cases b1 : (run (answer square (3, 0)) searches.1).1.val ≤ 1 <;>
    by_cases b2 : (run (answer square (3, 0)) searches.2).1.val ≤ 1
  · exact absurd ((hline _ b1).trans (hline _ b2).symm) hne
  · exact Or.inl ⟨b1, by omega⟩
  · exact Or.inr ⟨by omega, b2⟩
  · omega
