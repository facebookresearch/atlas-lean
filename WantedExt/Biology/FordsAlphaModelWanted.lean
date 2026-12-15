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
public import Mathlib.Data.Set.Card
public import MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount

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

/-! ### Labelled objects

The model's objects with labelled leaves, and the two probability laws on them. The labelled
trees themselves are main's: a drawing is a `PlaneTree`, a cladogram on `[n]` is a
`PlaneTree.On Finset.univ`, and the source's `Tₙ` is `RootedBinaryTree Finset.univ`. -/

open MathlibExt.Biology.Phylogenetics.TreeCount

/-- **The shape of a labelled drawing.** The source's forgetful map that drops the leaf labels,
carrying a drawing to the ordered tree of this module's unlabelled trees.

Source: T. M. Coronado, A. Mir and F. Rosselló, "The probabilities of trees and cladograms
under Ford's alpha-model", arXiv:1801.03843v1 (2018), Section 2.1, p. 2, the forgetful map
`π_*` from ordered cladograms to ordered trees. -/
def shapeOf {α : Type*} : PlaneTree α → BinaryTree Unit
  | .leaf _ => .nil
  | .node l r => .node () (shapeOf l) (shapeOf r)

/-- **The drawings of one labelled tree.** The drawings obtained by exchanging the two subtrees
at any set of internal vertices, which is the class that main's `PlaneTree.Swap` generates and
that a `RootedBinaryTree` collects, as `orderings` does for unlabelled trees.

Source: T. M. Coronado, A. Mir and F. Rosselló, "The probabilities of trees and cladograms
under Ford's alpha-model", arXiv:1801.03843v1 (2018), Section 2.1, p. 2, where a cladogram is a
tree with labelled leaves taken up to isomorphism and `π_o` drops an ordering. -/
def drawings {α : Type*} [DecidableEq α] : PlaneTree α → Finset (PlaneTree α)
  | .leaf x => {.leaf x}
  | .node l r =>
      (drawings l).biUnion fun l' =>
        (drawings r).biUnion fun r' => {.node l' r', .node r' l'}

/-- **The ordered trees with `n` leaves**, the source's `OT*ₙ`, as this module draws them.

Source: T. M. Coronado, A. Mir and F. Rosselló, "The probabilities of trees and cladograms
under Ford's alpha-model", arXiv:1801.03843v1 (2018), Section 2.1, p. 2. -/
def orderedShapes (n : ℕ) : Set (BinaryTree Unit) := {t | t.numLeaves = n}

/-- **The trees with `n` leaves**, the source's `T*ₙ`: an unordered tree is the class of its
ordered drawings, so each element here is one such class.

Source: T. M. Coronado, A. Mir and F. Rosselló, "The probabilities of trees and cladograms
under Ford's alpha-model", arXiv:1801.03843v1 (2018), Section 2.1, p. 2. -/
def shapes (n : ℕ) : Set (Finset (BinaryTree Unit)) := orderings '' orderedShapes n

/-- **The ordered cladograms on `[n]`**, the source's `OTₙ`: main's drawings whose leaves carry
each label of `Fin n` exactly once.

Source: T. M. Coronado, A. Mir and F. Rosselló, "The probabilities of trees and cladograms
under Ford's alpha-model", arXiv:1801.03843v1 (2018), Section 2.1, p. 2. -/
abbrev OrderedCladogram (n : ℕ) : Type := PlaneTree.On (Finset.univ : Finset (Fin n))

/-- **The cladograms on `[n]`**, the source's `Tₙ`: main's rooted binary phylogenetic trees on
`Fin n`, the drawings up to exchanging children.

Source: T. M. Coronado, A. Mir and F. Rosselló, "The probabilities of trees and cladograms
under Ford's alpha-model", arXiv:1801.03843v1 (2018), Section 2.1, p. 2. -/
abbrev Cladogram (n : ℕ) : Type := RootedBinaryTree (Finset.univ : Finset (Fin n))

/-- **The numerical split of an ordered tree at its root**, the pair of the numbers of leaves of
its two subtrees, in the order the tree draws them; `none` at a leaf, which is not an internal
vertex.

Source: T. M. Coronado, A. Mir and F. Rosselló, "The probabilities of trees and cladograms
under Ford's alpha-model", arXiv:1801.03843v1 (2018), Section 2.1, p. 2, the numerical split
`NS_T(v)` of an internal vertex of an ordered tree. -/
def orderedNumericalSplit : BinaryTree Unit → Option (ℕ × ℕ)
  | .nil => none
  | .node _ l r => some (l.numLeaves, r.numLeaves)

/-- **The numerical split of an unordered tree at its root**, the same pair written with the
smaller number first, as the source writes it for an unordered tree.

Source: T. M. Coronado, A. Mir and F. Rosselló, "The probabilities of trees and cladograms
under Ford's alpha-model", arXiv:1801.03843v1 (2018), Section 2.1, p. 2, the numerical split of
an internal vertex of an unordered tree. -/
def numericalSplit : BinaryTree Unit → Option (ℕ × ℕ)
  | .nil => none
  | .node _ l r => some (min l.numLeaves r.numLeaves, max l.numLeaves r.numLeaves)

/-- **The multiset of numerical splits of an ordered tree**, `NS(T)` read in the tree's own
order: one ordered numerical split for each internal vertex.

Source: T. M. Coronado, A. Mir and F. Rosselló, "The probabilities of trees and cladograms
under Ford's alpha-model", arXiv:1801.03843v1 (2018), Section 2.1, p. 2, the multiset `NS(T)`
of an ordered tree. -/
def orderedNumericalSplits : BinaryTree Unit → Multiset (ℕ × ℕ)
  | .nil => 0
  | .node _ l r =>
      (l.numLeaves, r.numLeaves) ::ₘ (orderedNumericalSplits l + orderedNumericalSplits r)

/-- **The multiset of numerical splits of an unordered tree**, `NS(T)` for the unordered tree
that `t` draws: one unordered numerical split for each internal vertex.

Source: T. M. Coronado, A. Mir and F. Rosselló, "The probabilities of trees and cladograms
under Ford's alpha-model", arXiv:1801.03843v1 (2018), Section 2.1, p. 2, the multiset `NS(T)`
of an unordered tree. -/
def numericalSplits : BinaryTree Unit → Multiset (ℕ × ℕ)
  | .nil => 0
  | .node _ l r =>
      (min l.numLeaves r.numLeaves, max l.numLeaves r.numLeaves) ::ₘ
        (numericalSplits l + numericalSplits r)

/-- **A symmetric branch point.** An internal vertex of a tree whose two subtrees are
isomorphic, stated here of the root of `t`: one subtree is an ordered drawing of the other.

Source: T. M. Coronado, A. Mir and F. Rosselló, "The probabilities of trees and cladograms
under Ford's alpha-model", arXiv:1801.03843v1 (2018), Section 2.1, p. 2, the symmetric branch
points of a tree. -/
def IsSymmetricBranchPoint : BinaryTree Unit → Prop
  | .nil => False
  | .node _ l r => r ∈ orderings l

/-- **The ordered cladograms of a given shape.** The ordered cladograms on `[n]` whose shape is
the unordered tree that `t` draws: the preimages the source's law on ordered cladograms spreads
a tree's probability over.

Source: T. M. Coronado, A. Mir and F. Rosselló, "The probabilities of trees and cladograms
under Ford's alpha-model", arXiv:1801.03843v1 (2018), Section 2.2, p. 3, the preimages under
`π ∘ π_o = π_{o,*} ∘ π_*`. -/
def orderedCladogramsOfShape (n : ℕ) (t : BinaryTree Unit) : Set (OrderedCladogram n) :=
  {c | shapeOf c.1 ∈ orderings t}

/-- **The cladograms of a given shape.** The cladograms on `[n]`, as classes of drawings, whose
shape is the unordered tree that `t` draws: the preimages the source's law on cladograms
spreads a tree's probability over.

Source: T. M. Coronado, A. Mir and F. Rosselló, "The probabilities of trees and cladograms
under Ford's alpha-model", arXiv:1801.03843v1 (2018), Section 2.2, p. 3, the preimages under
`π`. -/
def cladogramsOfShape (n : ℕ) (t : BinaryTree Unit) : Set (Cladogram n) :=
  (Quotient.mk (PlaneTree.swapSetoid (Finset.univ : Finset (Fin n)))) ''
    orderedCladogramsOfShape n t

/-- **Ford's law on cladograms**, the source's `P_{α,n}`, read at a drawing: the probability of
the tree that `c` draws, spread uniformly over the cladograms of that shape. Its value depends
only on the cladogram that `c` draws.

Source: T. M. Coronado, A. Mir and F. Rosselló, "The probabilities of trees and cladograms
under Ford's alpha-model", arXiv:1801.03843v1 (2018), Section 2.2, p. 3, which imposes that a
tree's probability is equally distributed among its preimages under `π`. -/
def cladogramProbability (α : ℝ) (n : ℕ) (c : OrderedCladogram n) : ℝ :=
  shapeProbability α n (shapeOf c.1) / (cladogramsOfShape n (shapeOf c.1)).ncard

/-- **Ford's law on ordered cladograms**, the source's `P^{(o)}_{α,n}`: the probability of the
tree that `c` draws, spread uniformly over the ordered cladograms of that shape.

Source: T. M. Coronado, A. Mir and F. Rosselló, "The probabilities of trees and cladograms
under Ford's alpha-model", arXiv:1801.03843v1 (2018), Section 2.2, p. 3, which imposes that a
tree's probability is equally distributed among its preimages under
`π ∘ π_o = π_{o,*} ∘ π_*`. -/
def orderedCladogramProbability (α : ℝ) (n : ℕ) (c : OrderedCladogram n) : ℝ :=
  shapeProbability α n (shapeOf c.1) / (orderedCladogramsOfShape n (shapeOf c.1)).ncard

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
