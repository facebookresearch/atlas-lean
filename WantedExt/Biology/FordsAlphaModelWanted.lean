/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Tree.Basic

/-! # Markov branching in Ford's alpha-model of ordered binary tree shapes -/

@[expose] public section

namespace WantedExt.Biology.FordsAlphaModelWanted

noncomputable section

/-- The distinct ordered drawings of the unordered shape represented by `t`.
The finite set removes duplicates caused by isomorphic child subtrees. -/
def orderings : BinaryTree Unit → Finset (BinaryTree Unit)
  | .nil => {.nil}
  | .node _ l r =>
      (orderings l).biUnion fun l' =>
        (orderings r).biUnion fun r' =>
          {.node () l' r', .node () r' l'}

/-- Insertions on the incoming arc of each vertex, including a stem above the root,
with unnormalized weights `1 - α` for leaves and `α` for internal vertices.
The new leaf is drawn on the left; this choice does not affect the unordered shape.
Repeated entries represent distinct insertion positions and retain their weights. -/
def insertionWeights (α : ℝ) : BinaryTree Unit → List (BinaryTree Unit × ℝ)
  | .nil => [(.node () .nil .nil, 1 - α)]
  | .node _ l r =>
      [(.node () .nil (.node () l r), α)] ++
        (insertionWeights α l).map (fun (t, w) => (.node () t r, w)) ++
        (insertionWeights α r).map (fun (t, w) => (.node () l t, w))

/-- Ford growth histories after forgetting the leaf labels, with their product weights.
Each list occurrence is a separate history: leaf labels are determined by insertion time.
The single leaf and the two-leaf cherry have probability one. Inserting leaf `k + 3`
divides each insertion weight by `k + 2 - α`. The empty list at zero is auxiliary. -/
def growthHistories (α : ℝ) : ℕ → List (BinaryTree Unit × ℝ)
  | 0 => []
  | 1 => [(.nil, 1)]
  | 2 => [(.node () .nil .nil, 1)]
  | k + 3 =>
      (growthHistories α (k + 2)).flatMap fun (t, p) =>
        (insertionWeights α t).map fun (s, w) =>
          (s, p * (w / ((k + 2 : ℕ) - α)))

/-- Shape probability obtained by summing all histories with the given unordered shape. -/
def shapeProbability (α : ℝ) (n : ℕ) (t : BinaryTree Unit) : ℝ :=
  ((growthHistories α n).map fun (s, p) => if s ∈ orderings t then p else 0).sum

/-- Ordered shape probability: distribute the shape's mass uniformly over its
distinct ordered preimages. For `0 ≤ α ≤ 1`, this is Ford's ordered shape law. -/
def orderedShapeProbability (α : ℝ) (n : ℕ) (t : BinaryTree Unit) : ℝ :=
  shapeProbability α n t / (orderings t).card

/-- Ford's generalized factorial: `Γα(1) = 1` and
`Γα(n) = (n - 1 - α) * Γα(n - 1)` for every `n ≥ 2`.
In particular `Γα(2) = 1 - α`; the auxiliary value at zero is one. -/
def gamma (α : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | k + 2 => ((k + 1 : ℕ) - α) * gamma α (k + 1)

/-- The binomial factor in Ford's splitting rule,
φα(a, b) = α / 2 * C(a + b, a) + (1 - 2 * α) * C(a + b - 2, a - 1), for positive a and b. -/
def phi (α : ℝ) (a b : ℕ) : ℝ :=
  α / 2 * (Nat.choose (a + b) a : ℝ) +
    (1 - 2 * α) * (Nat.choose (a + b - 2) (a - 1) : ℝ)

/-- Ford's ordered root-splitting weight qα(a, b) = Γα(a) * Γα(b) / Γα(a + b) * φα(a, b), for
positive a, b and 0 ≤ α < 1. -/
def splitWeight (α : ℝ) (a b : ℕ) : ℝ :=
  gamma α a * gamma α b / gamma α (a + b) * phi α a b

/-- Markov branching for ordered, unlabelled rooted binary trees under Ford's
alpha-model: joining shapes with `m` and `n - m` leaves has probability equal
to their individual probabilities times the root-splitting weight `qα(m, n - m)`.
The law is defined by insertion histories and uniform distribution over ordered
preimages. The generalized-factorial recursion includes the cherry case `n = 2`.
It is stated for `0 ≤ α < 1`; the quotient formula excludes the singular endpoint `α = 1`.

Source: T. M. Coronado, A. Mir and F. Rosselló, "The probabilities of trees and
cladograms under Ford's alpha-model", arXiv:1801.03843 (2018), Section 2,
Proposition 1, https://doi.org/10.48550/arXiv.1801.03843; published in
The Scientific World Journal 2018, https://doi.org/10.1155/2018/1916094. -/
public theorem_wanted orderedShapeProbability_join (α : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (n m : ℕ) (hm : 0 < m) (hmn : m < n)
    (L R : BinaryTree Unit) (hL : L.numLeaves = m) (hR : R.numLeaves = n - m) :
    orderedShapeProbability α n (.node () L R) =
      splitWeight α m (n - m) * orderedShapeProbability α m L *
        orderedShapeProbability α (n - m) R

end

end WantedExt.Biology.FordsAlphaModelWanted
