/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount
public import CSLibExt.Computability.Decidability.RAMMachines
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Nat.Log

@[expose] public section

namespace WantedExt.Biology.TreeChildHybridizationWanted

open MathlibExt.Biology.Phylogenetics.TreeCount
open Cslib.Decidability

/-- A finite network code: a vertex count `vertices`, a root `root`, a list `arcs` of arcs,
where `(u, v)` is an arc from `u` to `v`, and a list `labels`, where `labels[x]` is the vertex
carrying taxon `x`. Vertices are natural numbers. -/
structure Network where
  vertices : ℕ
  root : ℕ
  arcs : List (ℕ × ℕ)
  labels : List ℕ

def Arc (N : Network) (u v : ℕ) : Prop := (u, v) ∈ N.arcs

def indegree (N : Network) (v : ℕ) : ℕ :=
  (N.arcs.filter fun e => e.2 == v).length

def outdegree (N : Network) (v : ℕ) : ℕ :=
  (N.arcs.filter fun e => e.1 == v).length

/-- `N` is a network on the taxa `0, …, n-1`. Its root, its labels and the endpoints of its
arcs are vertices below `N.vertices`; no arc is listed twice; its `n` labels are distinct; it
has no directed cycle; and every vertex below `N.vertices` is reachable from the root. If
`n = 1`, it is the single vertex `N.root`, with no arcs, carrying the taxon `0`. Otherwise the
root carries no taxon and has indegree `0` and outdegree `2`, each labelled vertex has
indegree `1` and outdegree `0`, and every other vertex below `N.vertices` has indegree `1` and
outdegree `2`, or indegree at least `2` and outdegree `1`. These are the phylogenetic networks
of Section 2.1 of the source. -/
def IsNetwork (n : ℕ) (N : Network) : Prop :=
  N.root < N.vertices ∧ N.arcs.Nodup ∧ N.labels.Nodup ∧ N.labels.length = n ∧
  (∀ v ∈ N.labels, v < N.vertices) ∧
  (∀ e ∈ N.arcs, e.1 < N.vertices ∧ e.2 < N.vertices) ∧
  (∀ v < N.vertices, ¬ Relation.TransGen (Arc N) v v) ∧
  (∀ v < N.vertices, Relation.ReflTransGen (Arc N) N.root v) ∧
  (if n = 1 then N.vertices = 1 ∧ N.arcs = [] ∧ N.labels = [N.root]
   else N.root ∉ N.labels ∧ ∀ v < N.vertices,
     if v = N.root then indegree N v = 0 ∧ outdegree N v = 2
     else if v ∈ N.labels then indegree N v = 1 ∧ outdegree N v = 0
     else (indegree N v = 1 ∧ outdegree N v = 2) ∨
       (2 ≤ indegree N v ∧ outdegree N v = 1))

/-- Each non-leaf has a child of indegree one, including a leaf child. -/
def TreeChild (N : Network) : Prop :=
  ∀ v < N.vertices, outdegree N v ≠ 0 →
    ∃ w, Arc N v w ∧ indegree N w = 1

/-- The reticulation number of `N`: the sum, over the vertices `v` below `N.vertices`, of the
indegree of `v` minus one, truncated at `0`. Reticulations may have indegree greater than
two. -/
def hybridization (N : Network) : ℕ :=
  ((List.range N.vertices).map fun v => indegree N v - 1).sum

def pathArcs (p : List ℕ) : Finset (ℕ × ℕ) := (p.zip p.tail).toFinset

def DirectedPath (N : Network) (u v : ℕ) (p : List ℕ) : Prop :=
  p.head? = some u ∧ p.getLast? = some v ∧ 2 ≤ p.length ∧
    p.Nodup ∧ p.IsChain (Arc N)

/-- `Embeds N T v E`: the planar tree `T` embeds in `N` with its root at the vertex `v`, using
exactly the arcs in `E`. A leaf `x` embeds at the vertex `labels[x]`, using no arcs. A node
with subtrees `l` and `r` embeds at `v` when `l` embeds at a vertex `a` using `E`, `r` embeds
at a vertex `b` using `F`, and there are directed paths from `v` to `a` and from `v` to `b`,
each with at least one arc and no repeated vertex, such that the arc sets of the two paths,
`E` and `F` are pairwise disjoint; the node then uses the arcs of both paths together with `E`
and `F`. So the paths of different edges of `T` share no arc, also across different subtrees.
This is a recursive form of the embeddings of Section 2.2 of the source. -/
inductive Embeds (N : Network) : PlaneTree ℕ → ℕ → Finset (ℕ × ℕ) → Prop where
  | leaf (x v : ℕ) (h : N.labels[x]? = some v) : Embeds N (.leaf x) v ∅
  | node (l r : PlaneTree ℕ) (v a b : ℕ) (p q : List ℕ)
      (E F : Finset (ℕ × ℕ))
      (hl : Embeds N l a E) (hr : Embeds N r b F)
      (hp : DirectedPath N v a p) (hq : DirectedPath N v b q)
      (hd : [pathArcs p, pathArcs q, E, F].Pairwise Disjoint) :
      Embeds N (.node l r) v (pathArcs p ∪ pathArcs q ∪ E ∪ F)

def Displays (N : Network) (T : PlaneTree ℕ) : Prop :=
  ∃ v E, Embeds N T v E

/-- Feasibility is exactly `h_tc(T) ≤ k`, without assigning a minimum to an empty set. -/
def Feasible (n : ℕ) (trees : List (PlaneTree.On (Finset.range n))) (k : ℤ) : Prop :=
  ∃ N : Network, IsNetwork n N ∧ TreeChild N ∧
    (∀ T ∈ trees, Displays N T.val) ∧ (hybridization N : ℤ) ≤ k

/-- Picking the pair `(x, y)` from a planar tree: a node whose two children are the leaves `x`
and `y`, in either order, becomes the leaf `y`, so `x` is removed and its parent suppressed;
the rest of the tree is unchanged, and so is a tree with no such node. -/
def pick (x y : ℕ) : PlaneTree ℕ → PlaneTree ℕ
  | .leaf a => .leaf a
  | .node l r =>
      if (l = .leaf x ∧ r = .leaf y) ∨ (l = .leaf y ∧ r = .leaf x)
      then .leaf y else .node (pick x y l) (pick x y r)

def reduceTree (P : List (ℕ × ℕ)) (T : PlaneTree ℕ) : PlaneTree ℕ :=
  P.foldl (fun U p => pick p.1 p.2 U) T

/-- The collection reduced by the list of pairs `P`: each tree of the collection with the
pairs of `P` picked in order (`pick`). Reduced trees may have different remaining leaf
sets. -/
def reduceTrees (n : ℕ) (trees : List (PlaneTree.On (Finset.range n)))
    (P : List (ℕ × ℕ)) : List (PlaneTree ℕ) :=
  trees.map fun T => reduceTree P T.val

/-- Distinct unordered pairs of sibling leaves, anywhere in the tree. -/
def treeCherries : PlaneTree ℕ → Finset (Finset ℕ)
  | .leaf _ => ∅
  | .node (.leaf x) (.leaf y) => if x = y then ∅ else {{x, y}}
  | .node l r => treeCherries l ∪ treeCherries r

def IsCherry (x y : ℕ) (T : PlaneTree ℕ) : Prop :=
  x ≠ y ∧ {x, y} ∈ treeCherries T

/-- A trivial cherry occurs somewhere and is a cherry wherever both leaves remain. -/
def TrivialCherry (trees : List (PlaneTree ℕ)) (x y : ℕ) : Prop :=
  (∃ T ∈ trees, IsCherry x y T) ∧
    ∀ T ∈ trees, x ∈ T.leaves → y ∈ T.leaves → IsCherry x y T

def collectionCherries (trees : List (PlaneTree ℕ)) : Finset (Finset ℕ) :=
  trees.foldl (fun C T => C ∪ treeCherries T) ∅

def forbidden (P : List (ℕ × ℕ)) : Finset ℕ :=
  (P.map Prod.fst).toFinset

structure Sequence where
  pairs : List (ℕ × ℕ)
  terminal : ℕ

/-- The weight of a sequence on `n` taxa: its number of pairs, plus one for the final singleton
entry, minus `n`, computed in the integers. -/
def weight (n : ℕ) (S : Sequence) : ℤ := (S.pairs.length : ℤ) + 1 - n

def IsTreeChildSequence (n : ℕ) (trees : List (PlaneTree.On (Finset.range n)))
    (S : Sequence) : Prop :=
  S.terminal < n ∧
  (∀ p ∈ S.pairs, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2) ∧
  S.pairs.Pairwise (fun p q => q.2 ≠ p.1) ∧
  ∀ T ∈ trees,
    S.pairs.foldl (fun U p => pick p.1 p.2 U) T.val = .leaf S.terminal

/-- `S` completes the prefix `P`: `P` is a prefix of the pairs of `S`, and `S` is a tree-child
cherry picking sequence for the trees (`IsTreeChildSequence`): its final singleton entry and
the entries of its pairs are taxa below `n`, the two entries of each pair differ, no pair's
second entry is the first entry of an earlier pair, and picking its pairs in order reduces
every tree to the single leaf given by its final singleton entry. The tree-child condition is
tested on the entire sequence, including the prefix/suffix boundary. -/
def CompletesPrefix (n : ℕ) (trees : List (PlaneTree.On (Finset.range n)))
    (P : List (ℕ × ℕ)) (S : Sequence) : Prop :=
  P.IsPrefix S.pairs ∧ IsTreeChildSequence n trees S

def encodeTree : PlaneTree ℕ → List ℕ
  | .leaf x => [0, x]
  | .node l r => 1 :: (encodeTree l ++ encodeTree r)

def encodePairs (ps : List (ℕ × ℕ)) : List ℕ :=
  ps.flatMap fun p => [p.1, p.2]

/-- The input words: `n`, the number of trees, `1` if `k < 0` and `0` otherwise, and `|k|`,
followed by the preorder code of each tree in turn, where a leaf `x` is coded `0, x` and a
node with subtrees `l` and `r` is coded `1` followed by the code of `l` and then that of
`r`. -/
def encodeInput (n : ℕ) (trees : List (PlaneTree.On (Finset.range n))) (k : ℤ) : List ℕ :=
  [n, trees.length, if k < 0 then 1 else 0, k.natAbs] ++
    trees.flatMap (fun T => encodeTree T.val)

/-- The output words for a sequence `S` and a network `N`: the number of pairs of `S`, its
final singleton entry, and the two entries of each pair in order; then the vertex count, the
root and the number of arcs of `N`, and the two endpoints of each arc in order; then the
number of labels of `N`, followed by the labels in order. -/
def encodeCertificates (S : Sequence) (N : Network) : List ℕ :=
  [S.pairs.length, S.terminal] ++ encodePairs S.pairs ++
    [N.vertices, N.root, N.arcs.length] ++ encodePairs N.arcs ++
    [N.labels.length] ++ N.labels

/-- Register zero stores output length, followed by the output words. -/
def Outputs (s : RAMState) (words : List ℕ) : Prop :=
  s.regs 0 = words.length ∧ ∀ i : Fin words.length, s.regs (i.val + 1) = words.get i

/-- The time bound `1 + (8k)^k · n · t · ⌊log₂ t⌋ + n · t · ⌊log₂ (n t)⌋` in natural
numbers, with integer binary logarithms (`Nat.log 2`) and `0 ^ 0 = 1`; the additive `1`
covers the singleton input. -/
def timeBound (n t k : ℕ) : ℕ :=
  1 + (8 * k) ^ k * n * t * Nat.log 2 t + n * t * Nat.log 2 (n * t)

/-- Given a nonempty finite collection of rooted binary trees on the same nonempty finite
taxon set and an integer `k`, one fixed deterministic RAM program decides whether their
tree-child hybridization number is at most `k`. On acceptance it outputs both a tree-child
cherry-picking sequence of weight at most `k` and a displaying tree-child network whose
reticulation number is at most `k`, in
`O((8k)^k n t log₂ t + n t log₂(n t))` time.

For any prefix admitting a tree-child completion, a trivial cherry `{x,y}` in the reduced
collection with non-forbidden `y` can be picked next by a completion whose total weight is
minimum among all completions of the original prefix. If a prefix admits a completion of
total weight at most `k` and its reduced collection has no trivial cherries, that collection
has at most `4k` distinct unordered cherries.

Taxa are numbered `0, …, n-1`; `PlaneTree.On` supplies an arbitrary planar representative of
each unordered phylogenetic tree. Section 2's semibinary network convention permits arbitrary
reticulation indegrees and treats a single taxon as a singleton tree/network. Time counts
actual dispatches of the existing addition/subtraction RAM with direct and indirect access;
input and certificate encodings use natural-number words. The source states its time bound
without fixing a machine model; it does not prove the bound for this machine or these encodings.
A single positive constant bounds all inputs and parameters. The additive unit in `timeBound`
handles the singleton input; negative parameters are rejected and use the zero-parameter bound.
Nonempty taxa follow Section 2, and the tree collection is nonempty.

Source: L. van Iersel, R. Janssen, M. Jones, Y. Murakami and N. Zeh,
"A Practical Fixed-Parameter Algorithm for Constructing Tree-Child Networks from Multiple
Binary Trees", arXiv:1907.08474 (2019), Section 2, Theorem 3 and Corollary 4, with
Proposition 2 for network construction and Propositions 8–9 for the structural claims,
https://doi.org/10.48550/arXiv.1907.08474. -/
public theorem_wanted exists_treeChildHybridization_algorithm :
  (∃ prog : List RAMInstr, ∃ C : ℕ, 0 < C ∧
    ∀ (n : ℕ) (trees : List (PlaneTree.On (Finset.range n))) (k : ℤ),
      0 < n → trees ≠ [] →
      ∃ steps : ℕ,
        steps ≤ C * timeBound n trees.length k.toNat ∧
        let s := ramExecN prog steps (ramInit (encodeInput n trees k))
        prog.length ≤ s.pc ∧ (s.acc = 0 ∨ s.acc = 1) ∧
        (s.acc = 1 ↔ Feasible n trees k) ∧
        (s.acc = 1 → ∃ (S : Sequence) (N : Network),
          IsTreeChildSequence n trees S ∧ weight n S ≤ k ∧
          IsNetwork n N ∧ TreeChild N ∧ (∀ T ∈ trees, Displays N T.val) ∧
          (hybridization N : ℤ) ≤ k ∧ Outputs s (encodeCertificates S N))) ∧
  (∀ (n : ℕ) (trees : List (PlaneTree.On (Finset.range n))),
    0 < n → trees ≠ [] →
    (∀ (P : List (ℕ × ℕ)) (x y : ℕ),
      (∃ S : Sequence, CompletesPrefix n trees P S) →
      TrivialCherry (reduceTrees n trees P) x y → y ∉ forbidden P →
      ∃ S : Sequence, CompletesPrefix n trees (P ++ [(x, y)]) S ∧
        ∀ U : Sequence, CompletesPrefix n trees P U → weight n S ≤ weight n U) ∧
    (∀ (P : List (ℕ × ℕ)) (k : ℤ),
      (∃ S : Sequence, CompletesPrefix n trees P S ∧ weight n S ≤ k) →
      (∀ x y : ℕ, ¬ TrivialCherry (reduceTrees n trees P) x y) →
      ((collectionCherries (reduceTrees n trees P)).card : ℤ) ≤ 4 * k))

end WantedExt.Biology.TreeChildHybridizationWanted
