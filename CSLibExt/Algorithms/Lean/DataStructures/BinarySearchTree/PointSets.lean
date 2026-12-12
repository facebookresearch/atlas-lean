/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.BinarySearchTree.AccessModel
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Forall2

/-!
# Geometric cost of a binary search tree execution

Record each distinct visited key once in its time row. Different rows are disjoint, so the
number of points counts exactly the distinct touches, rather than repeated pointer moves.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.BinarySearchTree.AccessModel

/-- The access sequence as integer points, with one-based keys and times. -/
def pointSet {n : ℕ} (requests : List (Fin n)) : Finset (ℤ × ℤ) :=
  Finset.univ.image fun i : Fin requests.length =>
    (((requests.get i).val : ℤ) + 1, (i.val : ℤ) + 1)

/-- The distinct touched keys at each time, embedded in the integer plane. -/
def touchedSet {n : ℕ} (touches : List (Finset (Fin n))) : Finset (ℤ × ℤ) :=
  Finset.univ.biUnion fun i : Fin touches.length =>
    (touches.get i).image fun key => ((key.val : ℤ) + 1, (i.val : ℤ) + 1)

/-- Per-access touched sets retaining the root-starting walk witnesses of `Access`. -/
def TouchTrace {n : ℕ} (start : Tree n) :
    List (Fin n) → List (List Primitive) → Tree n → List (Finset (Fin n)) → Prop
  | [], [], finish, [] => finish = start
  | key :: requests, ops :: plan, finish, touched :: touches =>
      ∃ (mid : Tree n) (s t : Cursor n) (visits : List (Fin n)),
        s.parents = [] ∧ s.tree = start.tree ∧ Walk ops s t visits ∧
          key ∈ visits ∧ t.tree = mid.tree ∧ touched = visits.toFinset ∧
          TouchTrace mid requests plan finish touches
  | _, _, _, _ => False

private theorem walk_length {n : ℕ} {ops : List Primitive} {s t : Cursor n} {visits : List (Fin n)}
    (h : Walk ops s t visits) : visits.length = 1 + ops.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih, Nat.add_assoc]

private theorem rows_mem {n : ℕ} (touches : List (Finset (Fin n))) (p : ℤ × ℤ) :
    p ∈ touchedSet touches ↔ ∃ i : Fin touches.length, ∃ key ∈ touches[i],
      p = ((key.val : ℤ) + 1, (i.val : ℤ) + 1) := by
  simp [touchedSet, eq_comm]

private theorem points_mem {n : ℕ} (xs : List (Fin n)) (p : ℤ × ℤ) :
    p ∈ pointSet xs ↔ ∃ i : Fin xs.length, p = ((xs[i].val : ℤ) + 1, (i.val : ℤ) + 1) := by
  simp [pointSet, eq_comm]

private theorem touched_card {n : ℕ} (T : List (Finset (Fin n))) :
    (touchedSet T).card = (T.map Finset.card).sum := by
  classical
  rw [touchedSet, Finset.card_biUnion]
  · have row (i : Fin T.length) :
        ((T.get i).image fun k => ((k.val : ℤ) + 1, (i.val : ℤ) + 1)).card = (T.get i).card := by
      apply Finset.card_image_of_injective; intro a b e
      apply Fin.ext
      have := congrArg Prod.fst e
      dsimp at this
      omega
    simp_rw [row]
    rw [← List.sum_ofFn]; simp
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr; intro x ha hb
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b, _, h⟩ := Finset.mem_image.mp hb
    apply hij; apply Fin.ext
    have := congrArg Prod.snd h
    dsimp at this
    omega

-- Keep both the request membership and the exact operation-cost accounting in the induction.
private theorem serves_rows {n : ℕ} {start finish : Tree n} {xs : List (Fin n)}
    {plan : List (List Primitive)} {cost : ℕ} (h : Serves start xs plan finish cost) :
    ∃ ts, TouchTrace start xs plan finish ts ∧ xs.Forall₂ (· ∈ ·) ts ∧
      (ts.map Finset.card).sum ≤ cost := by
  induction xs generalizing start plan cost with
  | nil =>
    cases plan with
    | nil => exact ⟨[], h.1, .nil, Nat.zero_le _⟩
    | cons => exact False.elim h
  | cons x xs ih =>
    cases plan with
    | nil => exact False.elim h
    | cons ops plan =>
      obtain ⟨mid, rest, access, hs, rfl⟩ := h
      obtain ⟨s, t, v, hr, ht, hw, hmem, hm⟩ := access
      obtain ⟨ts, trace, hits, bound⟩ := ih hs
      refine ⟨v.toFinset :: ts, ⟨mid, s, t, v, hr, ht, hw, hmem, hm, rfl, trace⟩,
        .cons (List.mem_toFinset.mpr hmem) hits, ?_⟩
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add ((List.toFinset_card_le v).trans_eq (walk_length hw)) bound

private theorem point_subset {n : ℕ} {xs : List (Fin n)} {ts : List (Finset (Fin n))}
    (h : xs.Forall₂ (· ∈ ·) ts) : pointSet xs ⊆ touchedSet ts := by
  intro p hp
  obtain ⟨i, rfl⟩ := (points_mem _ _).mp hp
  apply (rows_mem _ _).mpr
  have hh : xs[i] ∈ ts[i.val]'(h.length_eq ▸ i.isLt) := by
    exact h.get i.isLt (h.length_eq ▸ i.isLt)
  exact ⟨⟨i, h.length_eq ▸ i.isLt⟩, xs[i], hh, rfl⟩

/-- **Distinct touches are bounded by the primitive-operation cost.** For a legal execution,
there is a trace whose geometric cost is at least the number of requests and at most the
number of primitive operations plus the number of requests. Repeated visits to the same key
in one search count only once, but visits in different searches have different time coordinates.

Source: Demaine et al., [*The Geometry of Binary Search Trees*, §2.1, Definitions 2.1–2.2](https://erikdemaine.org/papers/BST_SODA2009/paper.pdf#page=4),
for the distinct-node cost and its comparison with the pointer model. The exact bounds for
this encoding with one extra unit per request are proved here. -/
theorem exists_touchedSet_cost_bounds {n : ℕ} {start finish : Tree n} {requests : List (Fin n)}
    {plan : List (List Primitive)} {operationCost : ℕ}
    (h : Serves start requests plan finish operationCost) :
    ∃ touches, TouchTrace start requests plan finish touches ∧
      requests.length ≤ (touchedSet touches).card ∧ (touchedSet touches).card ≤ operationCost := by
  obtain ⟨ts, trace, hits, bound⟩ := serves_rows h
  refine ⟨ts, trace, ?_, touched_card ts ▸ bound⟩
  have le := Finset.card_le_card (point_subset hits)
  have card : (pointSet requests).card = requests.length := by
    rw [pointSet, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro a b e
    apply Fin.ext
    have := congrArg Prod.snd e
    dsimp at this
    omega
  simpa only [card] using le

/-- **Point set of an access sequence and touched set of a BST execution.**
For requests `X = (x₁, …, xₘ)` on `n > 0` keys, the point set is
`P(X) = {(xₜ, t) | 1 ≤ t ≤ m}` in the integer plane, with keys horizontal and time vertical.
Every execution in `Serves` has a trace of its legal root-starting accesses, each visiting
its request and using the permitted edge moves and rotations. If `Tₜ` is the set of distinct
keys visited in access `t`, the touched set is `{(a, t) | 1 ≤ t ≤ m, a ∈ Tₜ}` and contains
`P(X)`. Its cardinality equals `∑ₜ |Tₜ|`, the execution cost in the distinct-touch model.
The `operationCost` parameter of `Serves` counts primitive operations plus one per request;
it can differ from this distinct-touch cost when keys are revisited. Both keys and times
are relabeled from zero-based indices by adding one; `Tree n` supplies `n > 0`.

Source: Erik D. Demaine, Dion Harmon, John Iacono, Daniel Kane and Mihai Pătraşcu,
"The Geometry of Binary Search Trees", SODA (2009).
-/
theorem pointSet_touchedSet {n : ℕ} (start finish : Tree n)
    (requests : List (Fin n)) (plan : List (List Primitive)) (operationCost : ℕ)
    (hserves : Serves start requests plan finish operationCost) :
    ∃ touches : List (Finset (Fin n)),
      TouchTrace start requests plan finish touches ∧ touches.length = requests.length ∧
      (∀ p : ℤ × ℤ, p ∈ pointSet requests ↔
        ∃ i : Fin requests.length,
          p = ((requests[i].val : ℤ) + 1, (i.val : ℤ) + 1)) ∧
      (∀ p : ℤ × ℤ, p ∈ touchedSet touches ↔
        ∃ i : Fin touches.length, ∃ key : Fin n,
          key ∈ touches[i] ∧ p = ((key.val : ℤ) + 1, (i.val : ℤ) + 1)) ∧
      pointSet requests ⊆ touchedSet touches ∧
      (touchedSet touches).card = (touches.map Finset.card).sum := by
  obtain ⟨ts, trace, hits, _⟩ := serves_rows hserves
  exact ⟨ts, trace, hits.length_eq.symm, points_mem _, rows_mem _,
    point_subset hits, touched_card _⟩

end Cslib.Algorithms.Lean.BinarySearchTree.AccessModel
