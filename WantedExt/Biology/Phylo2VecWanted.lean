/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Finset.Prod
public import Mathlib.Logic.Relation

/-! # Phylo2Vec coordinates for rooted binary tree topologies -/

@[expose] public section

namespace WantedExt.Biology.Phylo2VecWanted

open MathlibExt.Biology.Phylogenetics.TreeCount
open scoped Nat

/-- Phylo2Vec vectors on `n` leaves: integer vectors $v : \mathrm{Fin}(n - 1) \to \mathbb{Z}$ with
$0 \le v(k) \le 2k$ for every `k`. Coordinate `k` is the source's coordinate $j = k + 1$, whose
range is $\{0, \dots, 2(j - 1)\}$. -/
def IntegerVectors (n : ℕ) : Type :=
  {v : Fin (n - 1) → ℤ // ∀ k, 0 ≤ v k ∧ v k ≤ 2 * (k.val : ℤ)}

/-- Vectors whose attachments are all pendant edges. -/
def BirthVectors (n : ℕ) : Type :=
  {v : IntegerVectors n // ∀ k, v.val k ≤ (k.val : ℤ)}

/-- Attach the original leaf cluster to each leaf before cherry pruning. -/
def tagLeaves : PlaneTree ℕ → PlaneTree (ℕ × Multiset ℕ)
  | .leaf i => .leaf (i, {i})
  | .node l r => .node (tagLeaves l) (tagLeaves r)

/-- Current cherries, recording their higher label and original descendant cluster. -/
def cherries : PlaneTree (ℕ × Multiset ℕ) → List (ℕ × Multiset ℕ)
  | .leaf _ => []
  | .node (.leaf a) (.leaf b) => [(max a.1 b.1, a.2 + b.2)]
  | .node l r => cherries l ++ cherries r

/-- Among the current cherries, the one whose higher leaf label is largest (`none` if the tree has
no cherry). -/
def highestCherry (t : PlaneTree (ℕ × Multiset ℕ)) : Option (ℕ × Multiset ℕ) :=
  (cherries t).foldl (fun best c =>
    match best with
    | none => some c
    | some b => some (if b.1 < c.1 then c else b)) none

/-- Collapse the selected cherry to its lower label, retaining its original cluster. -/
def collapseCherry (i : ℕ) : PlaneTree (ℕ × Multiset ℕ) → PlaneTree (ℕ × Multiset ℕ)
  | .leaf a => .leaf a
  | .node (.leaf a) (.leaf b) =>
      if max a.1 b.1 = i then .leaf (min a.1 b.1, a.2 + b.2)
      else .node (.leaf a) (.leaf b)
  | .node l r => .node (collapseCherry i l) (collapseCherry i r)

/-- Original clusters in highest-cherry pruning order; `m - 2` rounds exclude the root. -/
def pruningClusters : ℕ → PlaneTree (ℕ × Multiset ℕ) → List (Multiset ℕ)
  | 0, _ => []
  | k + 1, t =>
      match highestCherry t with
      | none => []
      | some c => c.2 :: pruningClusters k (collapseCherry c.1 t)

/-- The edge with descendant cluster `C` has Phylo2Vec label `a` in an `m`-leaf tree.
Pendant labels are `0,…,m-1`, the root edge has label `2(m-1)`, and internal labels
`m,…,2m-3` follow highest-cherry pruning with original clusters retained. -/
def EdgeLabel (m : ℕ) (t : PlaneTree ℕ) (a : ℕ) (C : Multiset ℕ) : Prop :=
  (a < m ∧ C = {a}) ∨
    (a = 2 * (m - 1) ∧ C = t.leaves) ∨
    ∃ k : ℕ, k < m - 2 ∧ a = m + k ∧
      (pruningClusters (m - 2) (tagLeaves t))[k]? = some C

/-- Subdivide the edge above cluster `C` and attach leaf `i`, including above the root. -/
def graft (i : ℕ) (C : Multiset ℕ) (t : PlaneTree ℕ) : PlaneTree ℕ :=
  if t.leaves = C then .node t (.leaf i)
  else match t with
    | .leaf a => .leaf a
    | .node l r => .node (graft i C l) (graft i C r)

/-- The cherry on `0,1`, followed by the vector's prescribed labelled insertions. -/
inductive InsertionHistory (n : ℕ) (v : IntegerVectors n) : ℕ → PlaneTree ℕ → Prop
  | start : InsertionHistory n v 2 (.node (.leaf 0) (.leaf 1))
  | step (k : Fin (n - 1)) (t : PlaneTree ℕ) (C : Multiset ℕ)
      (hk : 2 ≤ k.val + 1)
      (ht : InsertionHistory n v (k.val + 1) t)
      (he : EdgeLabel (k.val + 1) t (v.val k).toNat C) :
      InsertionHistory n v (k.val + 2) (graft (k.val + 1) C t)

/-- A vector represents this unordered topology by the specified insertion history. -/
def Encodes (n : ℕ) (v : IntegerVectors n)
    (T : RootedBinaryTree (Finset.range n)) : Prop :=
  ∃ t : PlaneTree.On (Finset.range n),
    InsertionHistory n v n t.val ∧ (Quotient.mk _ t : RootedBinaryTree (Finset.range n)) = T

/-- Birth histories attach each new leaf to a pendant edge of an earlier leaf. -/
inductive BirthHistory : ℕ → PlaneTree ℕ → Prop
  | start : BirthHistory 2 (.node (.leaf 0) (.leaf 1))
  | step (j i : ℕ) (t : PlaneTree ℕ) (hj : 2 ≤ j) (hi : i < j)
      (ht : BirthHistory j t) : BirthHistory (j + 1) (graft j {i} t)

/-- For `n` leaves, the topologies on leaves $0, \dots, n-1$ that have a birth history: starting
from the cherry on $0, 1$, each new leaf `j` is attached to the pendant edge of an earlier leaf
$i < j$. -/
def BirthTree (n : ℕ) (T : RootedBinaryTree (Finset.range n)) : Prop :=
  ∃ t : PlaneTree.On (Finset.range n),
    BirthHistory n t.val ∧ (Quotient.mk _ t : RootedBinaryTree (Finset.range n)) = T

/-- Exactly one coordinate is changed to a different admissible value. -/
def OneEntry (n : ℕ) (v w : IntegerVectors n) : Prop :=
  ∃ k, v.val k ≠ w.val k ∧ ∀ l, l ≠ k → v.val l = w.val l

/-- Replay the same subsequent edge labels on two trees after one different attachment. -/
inductive Replay : ℕ → PlaneTree ℕ → PlaneTree ℕ →
    ℕ → PlaneTree ℕ → PlaneTree ℕ → Prop
  | start (j : ℕ) (s t : PlaneTree ℕ) : Replay j s t j s t
  | step (j k a : ℕ) (s t u v : PlaneTree ℕ) (C D : Multiset ℕ)
      (hj : 2 ≤ k) (ha : a ≤ 2 * (k - 1)) (h : Replay j s t k u v)
      (hu : EdgeLabel k u a C) (hv : EdgeLabel k v a D) :
      Replay j s t (k + 1) (graft k C u) (graft k D v)

/-- Reattach one inserted leaf to a different edge of a common prefix tree, then replay
the same later labels. This is the insertion-based meaning of "SPR-like" used here. -/
def RegraftLike (n : ℕ) (T U : RootedBinaryTree (Finset.range n)) : Prop :=
  ∃ j : ℕ, 2 ≤ j ∧ j < n ∧
    ∃ p : PlaneTree.On (Finset.range j), ∃ a b : ℕ, ∃ C D : Multiset ℕ,
      a ≠ b ∧ a ≤ 2 * (j - 1) ∧ b ≤ 2 * (j - 1) ∧
      EdgeLabel j p.val a C ∧ EdgeLabel j p.val b D ∧
      ∃ s t : PlaneTree.On (Finset.range n),
        Replay (j + 1) (graft j C p.val) (graft j D p.val) n s.val t.val ∧
        (Quotient.mk _ s : RootedBinaryTree (Finset.range n)) = T ∧
        (Quotient.mk _ t : RootedBinaryTree (Finset.range n)) = U

/-- The Phylo2Vec construction is a bijection from bounded integer vectors to rooted
binary topologies with unordered children and leaves `0,…,n-1`, for `n ≥ 2`.
Its first coordinate is zero, and its cardinality is the product of the odd numbers
`1,…,2n-3`, equivalently `(2n-3)!!`. Restricting to pendant attachments gives exactly
the birth-process subclass and `(n-1)!` trees; the subclass is proper for `n ≥ 3`,
while both spaces are singletons for `n = 2`.

Single-entry changes are exactly the insertion-based `RegraftLike` moves. Each tree has
`(n-1)(n-2) ≤ n²` distinct such neighbors, and these moves connect the tree space. "Ordered" in the
birth-process terminology does not distinguish left and right children, and `RegraftLike` specifies
replay of later labels without asserting standard rooted SPR distance one.

Sources: M. J. Penn et al., "Phylo2Vec: A Vector Representation for Binary Trees", Systematic
Biology 74(2) (2025), 250, Equations (1)–(2), Figure 2b, Appendix Lemma 1 and Appendix "Number of
moves", https://doi.org/10.1093/sysbio/syae030; J. Felsenstein, "The number of evolutionary trees",
Systematic Zoology 27(1) (1978), 27–33, https://doi.org/10.2307/2412810. -/
public theorem_wanted phylo2Vec_bijection (n : ℕ) (hn : 2 ≤ n) :
  ∃ f : IntegerVectors n → RootedBinaryTree (Finset.range n),
    (∀ v T, f v = T ↔ Encodes n v T) ∧
    Function.Bijective f ∧
    (∀ v : IntegerVectors n, ∀ k : Fin (n - 1), k.val = 0 → v.val k = 0) ∧
    Nat.card (IntegerVectors n) = ∏ k ∈ Finset.range (n - 1), (2 * k + 1) ∧
    (∏ k ∈ Finset.range (n - 1), (2 * k + 1)) = (2 * n - 3)‼ ∧
    Nat.card (RootedBinaryTree (Finset.range n)) = (2 * n - 3)‼ ∧
    (∀ v : IntegerVectors n, BirthTree n (f v) ↔ ∀ k, v.val k ≤ (k.val : ℤ)) ∧
    Nat.card (BirthVectors n) = (n - 1).factorial ∧
    Nat.card {T : RootedBinaryTree (Finset.range n) // BirthTree n T} =
      (n - 1).factorial ∧
    (3 ≤ n → (n - 1).factorial < (2 * n - 3)‼ ∧
      ¬ Function.Surjective (fun v : BirthVectors n => f v.val)) ∧
    (n = 2 → Nat.card (IntegerVectors n) = 1 ∧ Nat.card (BirthVectors n) = 1 ∧
      Nat.card (RootedBinaryTree (Finset.range n)) = 1 ∧
      Nat.card {T : RootedBinaryTree (Finset.range n) // BirthTree n T} = 1) ∧
    (∀ v w, RegraftLike n (f v) (f w) ↔ OneEntry n v w) ∧
    (∀ T : RootedBinaryTree (Finset.range n),
      Nat.card {U : RootedBinaryTree (Finset.range n) // RegraftLike n T U} =
        (n - 1) * (n - 2)) ∧
    (n - 1) * (n - 2) ≤ n ^ 2 ∧
    (∀ T U : RootedBinaryTree (Finset.range n),
      Relation.ReflTransGen (RegraftLike n) T U)

end WantedExt.Biology.Phylo2VecWanted
