/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.SubsplitDAGPruning

/-! # Tests for generalized pruning on a subsplit DAG

At a leaf subsplit the marginal partial likelihood vector is the tip vector. For a cherry
`({0}, {1})` the recursion multiplies the two propagated tip vectors. On a subsplit DAG on the
taxa `0, 1, 2, 3` that encodes the two topologies `((0, (1, 2)), 3)` and `(((0, 1), 2), 3)`, with
one state, all-ones matrices and tip vectors, and weight `1` on every node, the recursion counts
the two topologies below the subsplit `({0, 1, 2}, {3})`.
-/

@[expose] public section

namespace CSLibExtTest.Bioinformatics.Phylogenetics.SubsplitDAGPruning

open Finset
open Cslib.Bioinformatics.Phylogenetics.SubsplitDAGPruning

/-- At a leaf subsplit the marginal partial likelihood vector is the tip vector. -/
example (P : Finset ℕ × Finset ℕ → Finset ℕ × Finset ℕ → ℚ)
    (M : Finset ℕ × Finset ℕ → Finset ℕ × Finset ℕ → Bool → Bool → ℚ) (obs : ℕ → Bool → ℚ)
    (a : Bool) : marginalPartialLik P M obs ({3}, ∅) a = obs 3 a :=
  marginalPartialLik_leaf P M obs 3 a

/-- A cherry: the recursion multiplies the two tip vectors propagated along the edges to the leaf
subsplits, weighted by their conditional probabilities. -/
example (P : Finset ℕ × Finset ℕ → Finset ℕ × Finset ℕ → ℚ)
    (M : Finset ℕ × Finset ℕ → Finset ℕ × Finset ℕ → Bool → Bool → ℚ) (obs : ℕ → Bool → ℚ)
    (hP : ∀ s ∉ ({({0}, ∅), ({1}, ∅)} : Finset (Finset ℕ × Finset ℕ)), P s ({0}, {1}) = 0)
    (a : Bool) :
    marginalPartialLik P M obs ({0}, {1}) a =
      (∑ b, M ({0}, {1}) ({0}, ∅) a b * obs 0 b) * P ({0}, ∅) ({0}, {1}) *
        ((∑ b, M ({0}, {1}) ({1}, ∅) a b * obs 1 b) * P ({1}, ∅) ({0}, {1})) := by
  rw [marginalPartialLik_eq_mul _ P M obs (by decide) (by decide) (by decide) hP a]
  have h0 : ({({0}, ∅), ({1}, ∅)} : Finset (Finset ℕ × Finset ℕ)).filter
      (fun s => s.1 ∪ s.2 = {0}) = {({0}, ∅)} := by decide
  have h1 : ({({0}, ∅), ({1}, ∅)} : Finset (Finset ℕ × Finset ℕ)).filter
      (fun s => s.1 ∪ s.2 = {1}) = {({1}, ∅)} := by decide
  rw [h0, h1, sum_singleton, sum_singleton]
  simp only [marginalPartialLik_leaf]

/-- The nodes of a subsplit DAG on the taxa `0, 1, 2, 3` encoding the two topologies
`((0, (1, 2)), 3)` and `(((0, 1), 2), 3)`. -/
def dag : Finset (Finset ℕ × Finset ℕ) :=
  {({0}, ∅), ({1}, ∅), ({2}, ∅), ({3}, ∅), ({1}, {2}), ({0}, {1}), ({0}, {1, 2}), ({0, 1}, {2}),
    ({0, 1, 2}, {3})}

/-- Weight `1` on every node of `dag`. -/
def weight (s _ : Finset ℕ × Finset ℕ) : ℕ := if s ∈ dag then 1 else 0

/-- The marginal partial likelihood vectors with one state, all-ones matrices and tip vectors, and
the weights `weight`: they count the topologies of `dag` below a subsplit. -/
def count (t : Finset ℕ × Finset ℕ) : ℕ :=
  marginalPartialLik weight (fun _ _ _ _ => 1) (fun _ _ => 1) t ()

theorem count_eq_mul {A B : Finset ℕ} (hAB : Disjoint A B) (hB : B.Nonempty)
    (hmin : A.min < B.min) :
    count (A, B) = (∑ s ∈ dag with s.1 ∪ s.2 = A, count s * weight s (A, B)) *
      ∑ s ∈ dag with s.1 ∪ s.2 = B, count s * weight s (A, B) := by
  simp only [count]
  rw [marginalPartialLik_eq_mul dag weight _ _ hAB hB hmin (fun s hs => by simp [weight, hs]) ()]
  simp

theorem count_leaf (x : ℕ) : count ({x}, ∅) = 1 :=
  marginalPartialLik_leaf _ _ _ x ()

/-- The two topologies of `dag` below the subsplit `({0, 1, 2}, {3})`. -/
example : count ({0, 1, 2}, {3}) = 2 := by
  have c12 : count ({1}, {2}) = 1 := by
    rw [count_eq_mul (by decide) (by decide) (by decide)]
    rw [show dag.filter (fun s => s.1 ∪ s.2 = {1}) = {({1}, ∅)} by decide,
      show dag.filter (fun s => s.1 ∪ s.2 = {2}) = {({2}, ∅)} by decide]
    simp [count_leaf, weight, dag]
  have c01 : count ({0}, {1}) = 1 := by
    rw [count_eq_mul (by decide) (by decide) (by decide)]
    rw [show dag.filter (fun s => s.1 ∪ s.2 = {0}) = {({0}, ∅)} by decide,
      show dag.filter (fun s => s.1 ∪ s.2 = {1}) = {({1}, ∅)} by decide]
    simp [count_leaf, weight, dag]
  have c0_12 : count ({0}, {1, 2}) = 1 := by
    rw [count_eq_mul (by decide) (by decide) (by decide)]
    rw [show dag.filter (fun s => s.1 ∪ s.2 = {0}) = {({0}, ∅)} by decide,
      show dag.filter (fun s => s.1 ∪ s.2 = {1, 2}) = {({1}, {2})} by decide]
    simp [count_leaf, c12, weight, dag]
  have c01_2 : count ({0, 1}, {2}) = 1 := by
    rw [count_eq_mul (by decide) (by decide) (by decide)]
    rw [show dag.filter (fun s => s.1 ∪ s.2 = {0, 1}) = {({0}, {1})} by decide,
      show dag.filter (fun s => s.1 ∪ s.2 = {2}) = {({2}, ∅)} by decide]
    simp [count_leaf, c01, weight, dag]
  rw [count_eq_mul (by decide) (by decide) (by decide)]
  rw [show dag.filter (fun s => s.1 ∪ s.2 = {0, 1, 2}) = {({0}, {1, 2}), ({0, 1}, {2})} by decide,
    show dag.filter (fun s => s.1 ∪ s.2 = {3}) = {({3}, ∅)} by decide]
  rw [sum_pair (by decide), sum_singleton]
  simp [count_leaf, c0_12, c01_2, weight, dag]

end CSLibExtTest.Bioinformatics.Phylogenetics.SubsplitDAGPruning
