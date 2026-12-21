/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Original segments and prefix points

An input item is `(profit, width)`. For a nonempty half-open segment of original indices,
its density is its total signed profit divided by its total positive width. Both width
bounds are inclusive. Prefix indices, rather than the values of the items, identify the
segment when parts of the input repeat.
-/

public section

namespace Cslib.Algorithms.Lean.MaximumDensitySegment

/-- **One labeled prefix point.** Its index counts input items, its horizontal coordinate
is cumulative width, and its vertical coordinate is cumulative profit.

Source: prefix sums of K.-M. Chung and H.-I. Lu, *An Optimal Algorithm for the Maximum-Density
Segment Problem*, arXiv:cs/0311020v1 (2003), [§1, p.
1](https://arxiv.org/pdf/cs/0311020v1#page=1). -/
structure Point where
  /-- **Right boundary of the prefix**, or left boundary of the subsequent segment.

Source: half-open indexing here for K.-M. Chung and H.-I. Lu, *An Optimal Algorithm for the
Maximum-Density Segment Problem*, arXiv:cs/0311020v1 (2003),
[§1](https://arxiv.org/pdf/cs/0311020v1#page=1). -/
  index : ℕ
  /-- **Cumulative width before this boundary.**

Source: K.-M. Chung and H.-I. Lu, *An Optimal Algorithm for the Maximum-Density Segment
Problem*, arXiv:cs/0311020v1 (2003), [§1](https://arxiv.org/pdf/cs/0311020v1#page=1). -/
  x : ℚ
  /-- **Cumulative signed profit before this boundary.**

Source: K.-M. Chung and H.-I. Lu, *An Optimal Algorithm for the Maximum-Density Segment
Problem*, arXiv:cs/0311020v1 (2003), [§1](https://arxiv.org/pdf/cs/0311020v1#page=1). -/
  y : ℚ
  deriving Repr, DecidableEq

/-- **Point at a specified original boundary.** Used for specifying the coordinates
without committing clients to a prefix-array representation.

Source: K.-M. Chung and H.-I. Lu, *An Optimal Algorithm for the Maximum-Density Segment
Problem*, arXiv:cs/0311020v1 (2003), [§1, p. 1](https://arxiv.org/pdf/cs/0311020v1#page=1). -/
@[expose] def pointAt (xs : List (ℚ × ℚ)) (i : ℕ) : Point :=
  ⟨i,((xs.take i).map Prod.snd).sum,((xs.take i).map Prod.fst).sum⟩

private def go (s : Point) : List (ℚ × ℚ) → List Point
  | [] => [s]
  | (v,w)::l => s :: go ⟨s.index+1,s.x+w,s.y+v⟩ l

/-- **Compute all labeled prefixes with one scan.** Both the empty prefix and the full
prefix are present, so the last input item and segments starting at zero are eligible.

Source: prefix preprocessing described by K.-M. Chung and H.-I. Lu, *An Optimal Algorithm for
the Maximum-Density Segment Problem*, arXiv:cs/0311020v1 (2003),
[§1](https://arxiv.org/pdf/cs/0311020v1#page=1). -/
def prefixes (xs : List (ℚ × ℚ)) := go ⟨0,0,0⟩ xs

private theorem go_mem (s p : Point) (xs : List (ℚ × ℚ)) : p ∈ go s xs ↔ ∃ i ≤ xs.length,
    p = ⟨s.index+i,s.x+(pointAt xs i).x,s.y+(pointAt xs i).y⟩ := by
  induction xs generalizing s with
  | nil => simp [go,pointAt]
  | cons z xs ih =>
    obtain ⟨v,w⟩ := z; rw [go,List.mem_cons,ih]; constructor
    · rintro (rfl | ⟨i,m,rfl⟩)
      · exact ⟨0,Nat.zero_le _,by simp [pointAt]⟩
      · exact ⟨i+1,by simp; omega,by simp [pointAt,add_assoc,add_comm 1 i]⟩
    · rintro ⟨i,m,rfl⟩; cases i with
      | zero => left; simp [pointAt]
      | succ i => right; exact ⟨i,by simpa using m,by simp [pointAt,add_assoc,add_comm 1 i]⟩

/-- **Exact contents of the prefix scan.** The reported prefix index is a genuine input
boundary, and both its coordinates are the corresponding prefix sums. Conversely the
scan contains the point for every boundary, including on the empty input.

Source: verified here for the prefix model in K.-M. Chung and H.-I. Lu, *An Optimal Algorithm
for the Maximum-Density Segment Problem*, arXiv:cs/0311020v1 (2003),
[§1](https://arxiv.org/pdf/cs/0311020v1#page=1). -/
theorem mem_prefixes (p : Point) (xs : List (ℚ × ℚ)) : p ∈ prefixes xs ↔
    ∃ i ≤ xs.length, p = pointAt xs i := by simp only [prefixes,go_mem,zero_add,pointAt]

/-- **Positive widths put the prefix points in strictly increasing horizontal order.**
Hence each consecutive block can use the ordered lower-chain algorithm without sorting
by a coordinate or relabeling any endpoint.

Source: positivity assumption and prefix coordinates in K.-M. Chung and H.-I. Lu, *An Optimal
Algorithm for the Maximum-Density Segment Problem*, arXiv:cs/0311020v1 (2003), [§1, p.
1](https://arxiv.org/pdf/cs/0311020v1#page=1). -/
theorem prefixes_sorted (xs : List (ℚ × ℚ)) (pos : ∀ u ∈ xs, 0 < u.2) :
    (prefixes xs).Pairwise (fun p q => p.x < q.x) := by
  suffices all : ∀ s : Point, (go s xs).Pairwise (fun p q => p.x < q.x) from all _
  induction xs with
  | nil => simp [go]
  | cons z xs ih =>
    obtain ⟨v,w⟩ := z; intro s; rw [go,List.pairwise_cons]
    have tail (u) (m : u ∈ xs) := pos u (.tail _ m)
    refine ⟨?_,ih tail _⟩; intro q m
    obtain ⟨i,_,rfl⟩ := (go_mem _ q xs).mp m
    have nonneg : 0 ≤ (pointAt xs i).x := by
      apply List.sum_nonneg; rintro _ h; obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
      exact (tail z (List.take_subset _ _ hz)).le
    exact lt_of_lt_of_le (lt_add_of_pos_right _ (pos (v,w) (.head _)))
      (le_add_of_nonneg_right nonneg)

/-- **The literal original input slice.** Endpoints are zero-based and half-open.
All optimality statements separately enforce that the slice is nonempty and in bounds.

Source: half-open version of the consecutive segment in K.-M. Chung and H.-I. Lu, *An Optimal
Algorithm for the Maximum-Density Segment Problem*, arXiv:cs/0311020v1 (2003), [§1, p.
1](https://arxiv.org/pdf/cs/0311020v1#page=1). -/
@[expose] def segment (xs : List (ℚ × ℚ)) (i j : ℕ) := (xs.drop i).take (j-i)

/-- **Widths and profits telescope on every ordered pair of boundaries.** The returned
pair is `(width, profit)` for the literal slice, not the abstract difference of two free
parameters.

Source: prefix-sum identity in K.-M. Chung and H.-I. Lu, *An Optimal Algorithm for the
Maximum-Density Segment Problem*, arXiv:cs/0311020v1 (2003),
[§1](https://arxiv.org/pdf/cs/0311020v1#page=1). -/
theorem displacement (xs : List (ℚ × ℚ)) {i j : ℕ} (ij : i ≤ j) :
    ((pointAt xs j).x-(pointAt xs i).x,(pointAt xs j).y-(pointAt xs i).y) =
      (((segment xs i j).map Prod.snd).sum,((segment xs i j).map Prod.fst).sum) := by
  have split : xs.take i ++ segment xs i j = xs.take j := by
    rw [segment,List.take_drop,Nat.add_sub_of_le ij]
    simpa [List.take_take,min_eq_left ij] using List.take_append_drop i (xs.take j)
  simp only [pointAt]; rw [← split,List.map_append,List.map_append,List.sum_append,List.sum_append]
  simp

/-- **A legal nonempty segment with both width bounds.** Feasibility refers directly
to the widths in the returned slice, not the number of items or a clipped endpoint.

Source: K.-M. Chung and H.-I. Lu, *An Optimal Algorithm for the Maximum-Density Segment
Problem*, arXiv:cs/0311020v1 (2003), [§1, p. 1](https://arxiv.org/pdf/cs/0311020v1#page=1). -/
@[expose] def Legal (xs : List (ℚ × ℚ)) (L U : ℚ) (i j : ℕ) : Prop :=
  i < j ∧ j ≤ xs.length ∧ L ≤ ((segment xs i j).map Prod.snd).sum ∧
    ((segment xs i j).map Prod.snd).sum ≤ U

/-- **Density of the original segment.** Its numerator can be negative. Positivity of
each input width makes the denominator positive on every nonempty in-bounds segment.

Source: K.-M. Chung and H.-I. Lu, *An Optimal Algorithm for the Maximum-Density Segment
Problem*, arXiv:cs/0311020v1 (2003), [§1, p. 1](https://arxiv.org/pdf/cs/0311020v1#page=1). -/
@[expose] def density (xs : List (ℚ × ℚ)) (i j : ℕ) :=
  ((segment xs i j).map Prod.fst).sum / ((segment xs i j).map Prod.snd).sum

end Cslib.Algorithms.Lean.MaximumDensitySegment
