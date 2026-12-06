/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DynamicProgramming.SequenceAlignment
public import CSLibExt.Bioinformatics.Alignment.NeedlemanWunschTable

/-! # Fitness bounds and safe pruning for global alignment -/

@[expose] public section

namespace WantedExt.Biology.FitnessScorePruningWanted

open Cslib.Algorithms.Lean
open Cslib.Bioinformatics.Alignment.NeedlemanWunsch

structure Scores where
  matchScore : ℤ
  mismatch : ℤ
  gap : ℤ

def subst {α : Type*} [DecidableEq α] (s : Scores) (a b : α) : ℤ :=
  if a = b then s.matchScore else s.mismatch

abbrev score {α : Type*} [DecidableEq α] (s : Scores) (A : Alignment α) : ℤ :=
  alignmentScore (subst s) s.gap A

def future (pairScore gap : ℤ) (u v : ℕ) : ℤ :=
  min (u : ℤ) v * pairScore + |(u : ℤ) - v| * gap

/-- Upper and lower estimates, in that order; the lower estimate bounds the optimum below. -/
def fitness (s : Scores) (p : ℤ) (u v : ℕ) : ℤ × ℤ :=
  (p + future s.matchScore s.gap u v, p + future s.mismatch s.gap u v)

/-- Pair the heads while possible, then gap the remaining letters. -/
def seed {α : Type*} : List α → List α → Alignment α
  | [], ys => ys.map fun b => (none, some b)
  | a :: xs, [] => (a :: xs).map fun b => (some b, none)
  | a :: xs, b :: ys => (some a, some b) :: seed xs ys

structure Node (α : Type*) where
  «prefix» : Alignment α
  left : List α
  right : List α

abbrev Move (α : Type*) := (Option α × Option α) × List α × List α

def moves {α : Type*} : List α → List α → List (Move α)
  | [], [] => []
  | a :: u, [] => [((some a, none), u, [])]
  | [], b :: v => [((none, some b), [], v)]
  | a :: u, b :: v => [((some a, some b), u, v), ((some a, none), u, b :: v),
      ((none, some b), a :: u, v)]

def extend {α : Type*} (n : Node α) (m : Move α) : Node α :=
  ⟨n.prefix ++ [m.1], m.2.1, m.2.2⟩

def children {α : Type*} (n : Node α) : List (Node α) :=
  (moves n.left n.right).map (extend n)

def upper {α : Type*} [DecidableEq α] (s : Scores) (n : Node α) : ℤ :=
  (fitness s (score s n.prefix) n.left.length n.right.length).1

def Preferred {α : Type*} (n : Node α) (m : Move α) : Prop :=
  match m.1 with
  | (some a, some b) => a = b
  | (some _, none) => n.right.length < n.left.length
  | (none, some _) => n.left.length < n.right.length
  | (none, none) => False

/-- Prefix paths realizing the consumed positions in the fixed input sequences. -/
def Reached {α : Type*} (xs ys : List α) (n : Node α) : Prop :=
  ∃ x y, IsAlignment n.prefix x y ∧ x ++ n.left = xs ∧ y ++ n.right = ys

/-- For reachable nodes, equal remaining lengths mean equal consumed prefix positions. -/
abbrev SameCell {α : Type*} (k n : Node α) : Prop :=
  k.left.length = n.left.length ∧ k.right.length = n.right.length

def Covers {α : Type*} [DecidableEq α] (s : Scores) (z : ℤ) (n : Node α) : Prop :=
  ∃ t : Alignment α, IsAlignment t n.left n.right ∧ score s (n.prefix ++ t) = z

def beats {α : Type*} [DecidableEq α] (s : Scores) (k n : Node α) : Bool :=
  decide (SameCell k n ∧ score s n.prefix < score s k.prefix)

def rank {α : Type*} [DecidableEq α] (s : Scores) (q : List (Node α)) : List (Node α) :=
  q.mergeSort fun a b => decide (upper s b ≤ upper s a)

structure SearchState (α : Type*) where
  frontier : List (Node α)
  seen : List (Node α)
  best : Alignment α

/-- Retain an optimal incumbent or a frontier node with an optimal completion. -/
def Safe {α : Type*} [DecidableEq α] (s : Scores) (xs ys : List α)
    (st : SearchState α) : Prop :=
  (∀ n ∈ st.frontier, Reached xs ys n) ∧
  (∀ n ∈ st.seen, Reached xs ys n) ∧ IsAlignment st.best xs ys ∧
  (score s st.best = nwScore (subst s) s.gap xs ys ∨
    ∃ n ∈ st.frontier, Covers s (nwScore (subst s) s.gap xs ys) n)

/-- Expand the largest upper estimate, retaining a feasible complete incumbent. -/
def step {α : Type*} [DecidableEq α] (s : Scores) (st : SearchState α) : SearchState α :=
  match rank s st.frontier with
  | [] => st
  | n :: rest =>
      if upper s n ≤ score s st.best then ⟨[], st.seen, st.best⟩
      else if st.seen.any (fun k => beats s k n) then ⟨rest, st.seen, st.best⟩
      else ⟨children n ++ rest, n :: st.seen,
        if n.left = [] ∧ n.right = [] then n.prefix else st.best⟩

def potential {α : Type*} (q : List (Node α)) : ℕ :=
  (q.map fun n => 4 ^ (n.left.length + n.right.length)).sum

def search {α : Type*} [DecidableEq α] (s : Scores) : ℕ → SearchState α → Alignment α
  | 0, st => st.best
  | fuel + 1, st => search s fuel (step s st)

def initial {α : Type*} (xs ys : List α) : SearchState α :=
  ⟨[⟨[], xs, ys⟩], [], seed xs ys⟩

def align {α : Type*} [DecidableEq α] (s : Scores) (xs ys : List α) : Alignment α :=
  search s (4 ^ (xs.length + ys.length)) (initial xs ys)

/-- Fitness bounds, child updates, and correctness of finite best-first branch-and-bound global
alignment with positive match score and negative mismatch and linear gap scores.
The lower estimate bounds the best completion from below through the feasible `seed`, and is
not asserted to bound every alignment. Fitness coordinates are ordered upper first. Preferred
children must be legal, and maximal upper fitness permits ties; at equal suffix lengths either
gap widens the difference. Strict same-cell dominance compares reachable prefix scores.
Incumbent-bound pruning retains the best complete alignment, so safety means an optimal
incumbent or an optimal frontier completion survives. The finite list inputs and structural
fuel suffice for exhaustive search without a similarity cutoff. No ordering between mismatch
and gap scores is required.

Source: A. Chakraborty and S. Bandyopadhyay, "FOGSAA: Fast Optimal Global Sequence Alignment
Algorithm", Scientific Reports 3 (2013), 1746, doi:10.1038/srep01746, definitions of Present,
Future and Fitness Scores, Lemmas 1–4 and Corollary 1. -/
public theorem_wanted fitness_bounds_and_pruning_correct {α : Type*} [DecidableEq α]
    (s : Scores) (hmatch : 0 < s.matchScore) (hmismatch : s.mismatch < 0)
    (hgap : s.gap < 0) :
    (∀ (xs ys : List α) (p : ℤ),
      (fitness s p xs.length ys.length).2 ≤ p + nwScore (subst s) s.gap xs ys ∧
      p + nwScore (subst s) s.gap xs ys ≤ (fitness s p xs.length ys.length).1 ∧
      IsAlignment (seed xs ys) xs ys ∧
      (fitness s p xs.length ys.length).2 ≤ p + score s (seed xs ys) ∧
      ∀ t : Alignment α, IsAlignment t xs ys →
        p + score s t ≤ (fitness s p xs.length ys.length).1) ∧
    (∀ (p : ℤ) (u v : ℕ),
      fitness s (p + s.matchScore) u v =
        let t := fitness s p (u + 1) (v + 1)
        (t.1, t.2 + (s.matchScore - s.mismatch))) ∧
    (∀ (p : ℤ) (u v : ℕ),
      fitness s (p + s.mismatch) u v =
        let t := fitness s p (u + 1) (v + 1)
        (t.1 + (s.mismatch - s.matchScore), t.2)) ∧
    (∀ (p : ℤ) (u v : ℕ),
      (fitness s (p + s.gap) u v =
        let t := fitness s p (u + 1) v
        if v ≤ u then t
        else (t.1 + (2 * s.gap - s.matchScore), t.2 + (2 * s.gap - s.mismatch))) ∧
      (fitness s (p + s.gap) u v =
        let t := fitness s p u (v + 1)
        if u ≤ v then t
        else (t.1 + (2 * s.gap - s.matchScore), t.2 + (2 * s.gap - s.mismatch)))) ∧
    (∀ n : Node α, (children n).length ≤ 3 ∧
      (∀ k ∈ children n, upper s k ≤ upper s n) ∧
      ∀ m ∈ moves n.left n.right, Preferred n m →
        upper s (extend n m) = upper s n ∧
        ∀ k ∈ children n, upper s k ≤ upper s (extend n m)) ∧
    (∀ (q rest : List (Node α)) (n : Node α), rank s q = n :: rest →
      (rank s q).Perm q ∧ ∀ k ∈ q, upper s k ≤ upper s n) ∧
    (∀ (xs ys : List α) (k n : Node α), Reached xs ys k → Reached xs ys n →
      (SameCell k n ↔ k.left = n.left ∧ k.right = n.right) ∧
      (beats s k n = true → ¬ Covers s (nwScore (subst s) s.gap xs ys) n)) ∧
    (∀ (xs ys : List α) (n : Node α) (best : Alignment α),
      IsAlignment best xs ys → upper s n ≤ score s best →
      Covers s (nwScore (subst s) s.gap xs ys) n →
        score s best = nwScore (subst s) s.gap xs ys) ∧
    (∀ (xs ys : List α) (st : SearchState α), Safe s xs ys st →
      Safe s xs ys (step s st) ∧
      (st.frontier ≠ [] → potential (step s st).frontier < potential st.frontier) ∧
      (st.frontier = [] → score s st.best = nwScore (subst s) s.gap xs ys)) ∧
    (∀ (xs ys : List α) (fuel : ℕ) (st : SearchState α),
      Safe s xs ys st → potential st.frontier ≤ fuel →
      IsAlignment (search s fuel st) xs ys ∧
        score s (search s fuel st) = nwScore (subst s) s.gap xs ys) ∧
    (∀ xs ys : List α, Safe s xs ys (initial xs ys) ∧
      IsAlignment (align s xs ys) xs ys ∧
      score s (align s xs ys) = nwTab (subst s) s.gap xs ys ∧
      score s (align s xs ys) = nwScore (subst s) s.gap xs ys)

end WantedExt.Biology.FitnessScorePruningWanted
