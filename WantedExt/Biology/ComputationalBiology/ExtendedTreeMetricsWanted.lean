/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MaximumAgreementSubtreeThreeTreesDefs
public import CSLibExt.Computability.CookLevin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Defs
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Lattice.Nat
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import WantedExt.Complexity.KeyTheorems.ParameterizedWanted

/-! # Hardness of extended tree metrics on tree shapes

Lafond, El-Mabrouk, Huber and Moulton extend a metric $d$ on phylogenetic trees to tree shapes
(rooted trees with unlabelled leaves) by minimizing $d$ over all labellings of the leaves. This
file states their complexity results for the extensions of the path-difference distance and the
Robinson–Foulds distance, the quadratic assignment problem for the path-length matrices of two
tree shapes, and the unlabelled maximum agreement subtree of three tree shapes, together with
their formula for the extended Robinson–Foulds distance of binary tree shapes through maximum
consistent cluster matchings, and the fixed-parameter tractability of the extended
Robinson–Foulds distance in the distance and of the unlabelled maximum agreement subtree of a fixed
number of tree shapes in the maximum degree (`FPT` of
`WantedExt.Complexity.KeyTheorems.ParameterizedWanted`). The source's explicit running times on
a random-access machine are not stated, and neither is the extension of the results to
multiply-labelled trees with repeated labels.

Tree shapes are read from parent lists (`Shape`), edge-weighted tree shapes from parent lists
with rational edge weights (`WeightedShape`), and decision problems decode such instances through
the repository's canonical bitstring encoding. These encodings are this file's own; the source
fixes none.

## References

* M. Lafond, N. El-Mabrouk, K. T. Huber and V. Moulton, "The complexity of comparing
  multiply-labelled trees by extending phylogenetic-tree metrics", *Theoretical Computer
  Science* 760 (2019), 15–34, https://doi.org/10.1016/j.tcs.2018.08.006; numbering as in
  arXiv:1803.05866.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.ExtendedTreeMetricsWanted

open MetaMathlibExt.ComplexityTheory (DecisionProblem)
open MetaMathlibExt.BitstringEncoding (bitDecode)
open MetaMathlibExt.Complexity.KeyTheorems.Parameterized (FPT ParamProblem)
open MetaMathlibExt.Complexity.NPComplete.MaximumAgreementSubtreeThreeTrees (restrict)

/-! ### Tree shapes -/

/-- An encoded rooted tree shape: a list $p$ whose length $N$ is the number of nodes
$0, \dots, N - 1$, node $0$ being the root and $p_v$ the parent of node $v \ge 1$; the entry
$p_0$ is ignored. -/
abbrev Shape : Type := List ℕ

namespace Shape

/-- The parent of node $v$: $p_v$ for $v \ge 1$, and $0$ for the root $v = 0$ (a missing entry
also reads as $0$). -/
def parent (t : Shape) (v : ℕ) : ℕ :=
  if v = 0 then 0 else t.getD v 0

/-- Node $u$ is an ancestor of node $v$ (every node is an ancestor of itself): $u$ is reached
from $v$ by finitely many parent steps. -/
def IsAncestor (t : Shape) (u v : ℕ) : Prop :=
  ∃ k : ℕ, t.parent^[k] v = u

/-- Nodes $u$ and $v$ are incomparable: neither is an ancestor of the other. -/
def Incomparable (t : Shape) (u v : ℕ) : Prop :=
  ¬ t.IsAncestor u v ∧ ¬ t.IsAncestor v u

open Classical in
/-- The children of node $u$: the nodes $v \ne 0$ among $0, \dots, N - 1$ whose parent is $u$. -/
noncomputable def children (t : Shape) (u : ℕ) : Finset ℕ :=
  (Finset.range t.length).filter fun v => v ≠ 0 ∧ t.parent v = u

open Classical in
/-- The leaves: the nodes among $0, \dots, N - 1$ with no child. -/
noncomputable def leaves (t : Shape) : Finset ℕ :=
  (Finset.range t.length).filter fun v => t.children v = ∅

/-- The size of a tree shape: its number of leaves. -/
noncomputable def size (t : Shape) : ℕ :=
  t.leaves.card

open Classical in
/-- The size of node $u$: the number of leaves of which $u$ is an ancestor. -/
noncomputable def nodeSize (t : Shape) (u : ℕ) : ℕ :=
  (t.leaves.filter fun l => t.IsAncestor u l).card

/-- A well-formed tree shape: it has at least one node, the parent of every node $v \ge 1$ is
a node smaller than $v$ (so the parent links form a tree rooted at $0$), and every node with a
child has at least two children. -/
def WellFormed (t : Shape) : Prop :=
  0 < t.length ∧ (∀ v, 0 < v → v < t.length → t.getD v 0 < v) ∧
    ∀ u < t.length, t.children u ≠ ∅ → 2 ≤ (t.children u).card

/-- A binary tree shape: the root has two children and every other node has zero or two
children. -/
def IsBinary (t : Shape) : Prop :=
  (t.children 0).card = 2 ∧ ∀ u < t.length, (t.children u).card = 0 ∨ (t.children u).card = 2

/-- A tree shape of height at most $h$: every node reaches the root in $h$ parent steps. -/
def HeightLE (t : Shape) (h : ℕ) : Prop :=
  ∀ v < t.length, t.parent^[h] v = 0

/-- A tree shape of maximum degree at most $d$: every node has at most $d$ children. -/
def ChildrenLE (t : Shape) (d : ℕ) : Prop :=
  ∀ u < t.length, (t.children u).card ≤ d

/-- A labelling of the leaves of `t` by $\{0, \dots, n - 1\}$: a bijection from the leaves. -/
abbrev Labelling (t : Shape) (n : ℕ) : Type := ↥t.leaves ≃ Fin n

open Classical in
/-- The cluster of node $u$ under a map $\phi$ from the leaves to $\{0, \dots, n - 1\}$ (a
labelling, or an injective labelling): the labels $\phi(l)$ of the leaves $l$ of which $u$ is an
ancestor.

Source: M. Lafond, N. El-Mabrouk, K. T. Huber and V. Moulton, "The complexity of comparing
multiply-labelled trees by extending phylogenetic-tree metrics", *Theoretical Computer Science*
760 (2019), 15–34, https://doi.org/10.1016/j.tcs.2018.08.006; numbering as in arXiv:1803.05866,
Section 5. -/
noncomputable def cluster (t : Shape) {n : ℕ} (φ : ↥t.leaves → Fin n) (u : ℕ) :
    Finset (Fin n) :=
  (Finset.univ.filter fun l : ↥t.leaves => t.IsAncestor u l).image φ

/-- The set of clusters of the labelled tree $(t, \phi)$: the clusters of all its nodes. -/
noncomputable def clusters (t : Shape) {n : ℕ} (φ : ↥t.leaves → Fin n) :
    Finset (Finset (Fin n)) :=
  (Finset.range t.length).image (t.cluster φ)

end Shape

/-! ### Edge-weighted tree shapes and the path-difference distance -/

/-- An encoded edge-weighted rooted tree shape: a list whose entry $(p_v, a_v, b_v)$ at node $v$
gives the parent $p_v$ of $v$, as in `Shape`, and the weight $a_v / b_v$ of the edge between $v$
and its parent; the entry of the root $0$ is ignored. -/
abbrev WeightedShape : Type := List (ℕ × ℕ × ℕ)

namespace WeightedShape

/-- The underlying tree shape: the list of parents. -/
def shape (w : WeightedShape) : Shape :=
  w.map Prod.fst

/-- The weight $a_v / b_v$ of the edge between node $v$ and its parent. -/
def weight (w : WeightedShape) (v : ℕ) : ℚ :=
  ((w.getD v (0, 0, 1)).2.1 : ℚ) / (w.getD v (0, 0, 1)).2.2

/-- A well-formed edge-weighted tree shape: its tree shape is well formed and every denominator
$b_v$, $v \ge 1$, is positive. -/
def WellFormed (w : WeightedShape) : Prop :=
  w.shape.WellFormed ∧ ∀ v, 0 < v → v < w.length → 0 < (w.getD v (0, 0, 1)).2.2

open Classical in
/-- The length $\ell(i, j)$ of the path between nodes $i$ and $j$: the sum of the weights of the
edges between a node $v \ne 0$ and its parent for which $v$ is an ancestor of exactly one of
$i$ and $j$.

Source: M. Lafond, N. El-Mabrouk, K. T. Huber and V. Moulton, "The complexity of comparing
multiply-labelled trees by extending phylogenetic-tree metrics", *Theoretical Computer Science*
760 (2019), 15–34, https://doi.org/10.1016/j.tcs.2018.08.006; numbering as in arXiv:1803.05866,
Section 3. -/
noncomputable def pathLength (w : WeightedShape) (i j : ℕ) : ℚ :=
  ∑ v ∈ (Finset.range w.length).filter (· ≠ 0),
    if (w.shape.IsAncestor v i ∧ ¬ w.shape.IsAncestor v j) ∨
        (w.shape.IsAncestor v j ∧ ¬ w.shape.IsAncestor v i) then w.weight v else 0

/-- The path-difference distance of the labelled trees $(T_1, \phi_1)$ and $(T_2, \phi_2)$, with
leaves labelled by $\{0, \dots, n - 1\}$:
$d_{path} = \sum_{i, j} |\ell_{T_1}(\phi_1^{-1}(i), \phi_1^{-1}(j)) -
\ell_{T_2}(\phi_2^{-1}(i), \phi_2^{-1}(j))|$, the sum over all ordered pairs $(i, j)$ of labels.

Source: M. Lafond, N. El-Mabrouk, K. T. Huber and V. Moulton, "The complexity of comparing
multiply-labelled trees by extending phylogenetic-tree metrics", *Theoretical Computer Science*
760 (2019), 15–34, https://doi.org/10.1016/j.tcs.2018.08.006; numbering as in arXiv:1803.05866,
Section 3. -/
noncomputable def pathDistance (T₁ T₂ : WeightedShape) {n : ℕ} (φ₁ : T₁.shape.Labelling n)
    (φ₂ : T₂.shape.Labelling n) : ℚ :=
  ∑ i : Fin n, ∑ j : Fin n,
    |T₁.pathLength (φ₁.symm i) (φ₁.symm j) - T₂.pathLength (φ₂.symm i) (φ₂.symm j)|

/-- The extended path-difference distance is at most $k$: for $n$ the size of $T_1$, some
labellings $\phi_1$ of $T_1$ and $\phi_2$ of $T_2$ by $\{0, \dots, n - 1\}$ have
$d_{path}((T_1, \phi_1), (T_2, \phi_2)) \le k$ (`pathDistance`). There is none when the sizes
differ. -/
def PathStarLE (T₁ T₂ : WeightedShape) (k : ℚ) : Prop :=
  ∃ (φ₁ : T₁.shape.Labelling T₁.shape.size) (φ₂ : T₂.shape.Labelling T₁.shape.size),
    pathDistance T₁ T₂ φ₁ φ₂ ≤ k

/-- The quadratic assignment problem for the path lengths of two edge-weighted tree shapes has
value at most $B$: some bijection $\psi$ from the leaves of $T_1$ to the leaves of $T_2$ has
$\sum_{a, b} P_{ab} Q_{\psi(a) \psi(b)} \le B$, the sum over all ordered pairs of leaves of $T_1$,
where $P_{ab} = -\ell_{T_1}(a, b)$ and $Q_{cd} = \ell_{T_2}(c, d)$.

Source: M. Lafond, N. El-Mabrouk, K. T. Huber and V. Moulton, "The complexity of comparing
multiply-labelled trees by extending phylogenetic-tree metrics", *Theoretical Computer Science*
760 (2019), 15–34, https://doi.org/10.1016/j.tcs.2018.08.006; numbering as in arXiv:1803.05866,
Section 4. -/
def QuadraticAssignmentLE (T₁ T₂ : WeightedShape) (B : ℚ) : Prop :=
  ∃ ψ : ↥T₁.shape.leaves ≃ ↥T₂.shape.leaves,
    ∑ a : ↥T₁.shape.leaves, ∑ b : ↥T₁.shape.leaves,
      -T₁.pathLength a b * T₂.pathLength (ψ a) (ψ b) ≤ B

end WeightedShape

/-! ### The Robinson–Foulds distance and cluster matchings -/

namespace Shape

/-- The Robinson–Foulds distance of the labelled trees $(T_1, \phi_1)$ and $(T_2, \phi_2)$: the
number of clusters of one that are not clusters of the other.

Source: M. Lafond, N. El-Mabrouk, K. T. Huber and V. Moulton, "The complexity of comparing
multiply-labelled trees by extending phylogenetic-tree metrics", *Theoretical Computer Science*
760 (2019), 15–34, https://doi.org/10.1016/j.tcs.2018.08.006; numbering as in arXiv:1803.05866,
Section 5. -/
noncomputable def rfDistance (T₁ T₂ : Shape) {n : ℕ} (φ₁ : T₁.Labelling n)
    (φ₂ : T₂.Labelling n) : ℕ :=
  (T₁.clusters φ₁ \ T₂.clusters φ₂).card + (T₂.clusters φ₂ \ T₁.clusters φ₁).card

/-- The extended Robinson–Foulds distance is at most $k$: for $n$ the size of $T_1$, some
labellings $\phi_1$ of $T_1$ and $\phi_2$ of $T_2$ by $\{0, \dots, n - 1\}$ have
Robinson–Foulds distance at most $k$ (`rfDistance`). There is none when the sizes differ. -/
def RFStarLE (T₁ T₂ : Shape) (k : ℕ) : Prop :=
  ∃ (φ₁ : T₁.Labelling T₁.size) (φ₂ : T₂.Labelling T₁.size), rfDistance T₁ T₂ φ₁ φ₂ ≤ k

/-- The extended Robinson–Foulds distance $d^*_{RF}(T_1, T_2)$: the least Robinson–Foulds
distance of labellings of $T_1$ and $T_2$ by $\{0, \dots, n - 1\}$, $n$ the size of $T_1$ (the
infimum of the empty set, $0$, when the sizes differ).

Source: M. Lafond, N. El-Mabrouk, K. T. Huber and V. Moulton, "The complexity of comparing
multiply-labelled trees by extending phylogenetic-tree metrics", *Theoretical Computer Science*
760 (2019), 15–34, https://doi.org/10.1016/j.tcs.2018.08.006; numbering as in arXiv:1803.05866,
Sections 2 and 5. -/
noncomputable def rfStar (T₁ T₂ : Shape) : ℕ :=
  sInf {d | ∃ (φ₁ : T₁.Labelling T₁.size) (φ₂ : T₂.Labelling T₁.size),
    rfDistance T₁ T₂ φ₁ φ₂ = d}

/-- A consistent cluster matching between $T_1$ and $T_2$: a set $M$ of pairs $(v_1, v_2)$ of a
node $v_1$ of $T_1$ and a node $v_2$ of $T_2$, in which each node occurs in at most one pair,
such that (M1) $v_1$ and $v_2$ have the same size (`nodeSize`) for every pair, and (M2) for any
two pairs $(v_1, v_2)$, $(v_1', v_2')$, the nodes $v_1, v_1'$ are incomparable if and only if
$v_2, v_2'$ are.

Source: M. Lafond, N. El-Mabrouk, K. T. Huber and V. Moulton, "The complexity of comparing
multiply-labelled trees by extending phylogenetic-tree metrics", *Theoretical Computer Science*
760 (2019), 15–34, https://doi.org/10.1016/j.tcs.2018.08.006; numbering as in arXiv:1803.05866,
Section 5.1. -/
def IsConsistentClusterMatching (T₁ T₂ : Shape) (M : Finset (ℕ × ℕ)) : Prop :=
  (∀ p ∈ M, p.1 < T₁.length ∧ p.2 < T₂.length) ∧
    (∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 → p = q) ∧ (∀ p ∈ M, ∀ q ∈ M, p.2 = q.2 → p = q) ∧
    (∀ p ∈ M, T₁.nodeSize p.1 = T₂.nodeSize p.2) ∧
    ∀ p ∈ M, ∀ q ∈ M, (T₁.Incomparable p.1 q.1 ↔ T₂.Incomparable p.2 q.2)

/-- The size $\mu(T_1, T_2)$ of a maximum consistent cluster matching: the supremum of the
cardinalities of the consistent cluster matchings between $T_1$ and $T_2$.

Source: M. Lafond, N. El-Mabrouk, K. T. Huber and V. Moulton, "The complexity of comparing
multiply-labelled trees by extending phylogenetic-tree metrics", *Theoretical Computer Science*
760 (2019), 15–34, https://doi.org/10.1016/j.tcs.2018.08.006; numbering as in arXiv:1803.05866,
Section 5.1. -/
noncomputable def maxMatching (T₁ T₂ : Shape) : ℕ :=
  sSup {c | ∃ M, IsConsistentClusterMatching T₁ T₂ M ∧ M.card = c}

/-! ### Agreement subtrees -/

/-- The largest size of a tree shape in the list `Ts` ($0$ for the empty list). -/
noncomputable def maxSize (Ts : List Shape) : ℕ :=
  Ts.foldr (fun t m => max t.size m) 0

/-- The unlabelled maximum agreement subtree of the tree shapes $T_1, \dots, T_m$ of `Ts`,
possibly of different sizes, has at least $k$ leaves. With $N$ the largest size of a tree shape
of `Ts` (`maxSize`), there are injective labellings $\phi_i$ of the leaves of $T_i$ by
$\{0, \dots, N - 1\}$ and a set $X'$ of at least $k$ labels, each the label of a leaf in every
$T_i$, on which the labelled trees agree: their clusters restricted to $X'$ coincide, where the
restriction of a set $H$ of clusters to $X'$ is the set of the nonempty sets $C \cap X'$ for
$C \in H$ (`MaximumAgreementSubtreeThreeTrees.restrict`), the cluster system of the
restriction $T_i|_{X'}$.

Source: M. Lafond, N. El-Mabrouk, K. T. Huber and V. Moulton, "The complexity of comparing
multiply-labelled trees by extending phylogenetic-tree metrics", *Theoretical Computer Science*
760 (2019), 15–34, https://doi.org/10.1016/j.tcs.2018.08.006; numbering as in arXiv:1803.05866,
Section 6. -/
def UnlabelledMASTGE (Ts : List Shape) (k : ℕ) : Prop :=
  ∃ (φ : ∀ i : Fin Ts.length, ↥(Ts.get i).leaves ↪ Fin (maxSize Ts))
    (X : Finset (Fin (maxSize Ts))),
    k ≤ X.card ∧ (∀ i, X ⊆ Finset.univ.image (φ i)) ∧
    ∀ i j, restrict ((Ts.get i).clusters (φ i)) X = restrict ((Ts.get j).clusters (φ j)) X

end Shape

/-! ### Decision problems -/

open Classical in
/-- **The extended path-difference distance problem.** The decision problem that accepts a
bitstring exactly when it decodes to a triple $(T_1, T_2, (a, b))$ of well-formed edge-weighted
tree shapes of the same size and a bound $k = a / b$ with $b > 0$ such that
$d^*_{path}(T_1, T_2) \le k$ (`WeightedShape.PathStarLE`). Other bitstrings are rejected.

Source: M. Lafond, N. El-Mabrouk, K. T. Huber and V. Moulton, "The complexity of comparing
multiply-labelled trees by extending phylogenetic-tree metrics", *Theoretical Computer Science*
760 (2019), 15–34, https://doi.org/10.1016/j.tcs.2018.08.006; numbering as in arXiv:1803.05866,
Section 3. -/
noncomputable def pathStarDec : DecisionProblem := fun x =>
  match bitDecode (α := WeightedShape × WeightedShape × (ℕ × ℕ)) x with
  | some (T₁, T₂, (a, b)) => decide (T₁.WellFormed ∧ T₂.WellFormed ∧
      T₁.shape.size = T₂.shape.size ∧ 0 < b ∧ WeightedShape.PathStarLE T₁ T₂ ((a : ℚ) / b))
  | none => false

open Classical in
/-- **The extended path-difference distance problem for binary tree shapes.** The decision
problem `pathStarDec` restricted to binary tree shapes: it accepts a bitstring exactly when it
decodes to a triple $(T_1, T_2, (a, b))$ of well-formed edge-weighted tree shapes of the same
size whose tree shapes are binary and a bound $k = a / b$ with $b > 0$ such that
$d^*_{path}(T_1, T_2) \le k$. Other bitstrings are rejected.

Source: M. Lafond, N. El-Mabrouk, K. T. Huber and V. Moulton, "The complexity of comparing
multiply-labelled trees by extending phylogenetic-tree metrics", *Theoretical Computer Science*
760 (2019), 15–34, https://doi.org/10.1016/j.tcs.2018.08.006; numbering as in arXiv:1803.05866,
Section 3. -/
noncomputable def binaryPathStarDec : DecisionProblem := fun x =>
  match bitDecode (α := WeightedShape × WeightedShape × (ℕ × ℕ)) x with
  | some (T₁, T₂, (a, b)) => decide (T₁.WellFormed ∧ T₂.WellFormed ∧ T₁.shape.IsBinary ∧
      T₂.shape.IsBinary ∧ T₁.shape.size = T₂.shape.size ∧ 0 < b ∧
      WeightedShape.PathStarLE T₁ T₂ ((a : ℚ) / b))
  | none => false

open Classical in
/-- **The quadratic assignment problem for the path lengths of two tree shapes.** The decision
problem that accepts a bitstring exactly when it decodes to a triple
$(T_1, T_2, (s, a, b))$ of well-formed edge-weighted tree shapes of the same size and a bound
$B = \pm a / b$ with $b > 0$ (negative when $s$ is true) such that some bijection $\psi$ between
their leaves has $\sum_{a', b'} P_{a'b'} Q_{\psi(a') \psi(b')} \le B$, where
$P_{a'b'} = -\ell_{T_1}(a', b')$ and $Q_{cd} = \ell_{T_2}(c, d)$
(`WeightedShape.QuadraticAssignmentLE`). Other bitstrings are rejected.

Source: M. Lafond, N. El-Mabrouk, K. T. Huber and V. Moulton, "The complexity of comparing
multiply-labelled trees by extending phylogenetic-tree metrics", *Theoretical Computer Science*
760 (2019), 15–34, https://doi.org/10.1016/j.tcs.2018.08.006; numbering as in arXiv:1803.05866,
Section 4. -/
noncomputable def treeQuadraticAssignmentDec : DecisionProblem := fun x =>
  match bitDecode (α := WeightedShape × WeightedShape × (Bool × ℕ × ℕ)) x with
  | some (T₁, T₂, (s, a, b)) => decide (T₁.WellFormed ∧ T₂.WellFormed ∧
      T₁.shape.size = T₂.shape.size ∧ 0 < b ∧
      WeightedShape.QuadraticAssignmentLE T₁ T₂ ((if s then -1 else 1) * ((a : ℚ) / b)))
  | none => false

open Classical in
/-- **The extended Robinson–Foulds distance problem.** The decision problem that accepts a
bitstring exactly when it decodes to a triple $(T_1, T_2, k)$ of well-formed tree shapes of the
same size and a natural number $k$ such that $d^*_{RF}(T_1, T_2) \le k$ (`Shape.RFStarLE`).
Other bitstrings are rejected.

Source: M. Lafond, N. El-Mabrouk, K. T. Huber and V. Moulton, "The complexity of comparing
multiply-labelled trees by extending phylogenetic-tree metrics", *Theoretical Computer Science*
760 (2019), 15–34, https://doi.org/10.1016/j.tcs.2018.08.006; numbering as in arXiv:1803.05866,
Section 5. -/
noncomputable def rfStarDec : DecisionProblem := fun x =>
  match bitDecode (α := Shape × Shape × ℕ) x with
  | some (T₁, T₂, k) => decide (T₁.WellFormed ∧ T₂.WellFormed ∧ T₁.size = T₂.size ∧
      Shape.RFStarLE T₁ T₂ k)
  | none => false

open Classical in
/-- **The extended Robinson–Foulds distance problem for tree shapes of height at most three.**
The decision problem `rfStarDec` restricted to tree shapes of height at most $3$
(`Shape.HeightLE`): it accepts a bitstring exactly when it decodes to a triple $(T_1, T_2, k)$ of
well-formed tree shapes of the same size and of height at most $3$ and a natural number $k$
such that $d^*_{RF}(T_1, T_2) \le k$. Other bitstrings are rejected.

Source: M. Lafond, N. El-Mabrouk, K. T. Huber and V. Moulton, "The complexity of comparing
multiply-labelled trees by extending phylogenetic-tree metrics", *Theoretical Computer Science*
760 (2019), 15–34, https://doi.org/10.1016/j.tcs.2018.08.006; numbering as in arXiv:1803.05866,
Section 5.2. -/
noncomputable def heightThreeRFStarDec : DecisionProblem := fun x =>
  match bitDecode (α := Shape × Shape × ℕ) x with
  | some (T₁, T₂, k) => decide (T₁.WellFormed ∧ T₂.WellFormed ∧ T₁.HeightLE 3 ∧
      T₂.HeightLE 3 ∧ T₁.size = T₂.size ∧ Shape.RFStarLE T₁ T₂ k)
  | none => false

open Classical in
/-- **The extended Robinson–Foulds distance problem for binary tree shapes.** The decision
problem `rfStarDec` restricted to binary tree shapes: it accepts a bitstring exactly when it
decodes to a triple $(T_1, T_2, k)$ of well-formed binary tree shapes of the same size and a
natural number $k$ such that $d^*_{RF}(T_1, T_2) \le k$. Other bitstrings are rejected.

Source: M. Lafond, N. El-Mabrouk, K. T. Huber and V. Moulton, "The complexity of comparing
multiply-labelled trees by extending phylogenetic-tree metrics", *Theoretical Computer Science*
760 (2019), 15–34, https://doi.org/10.1016/j.tcs.2018.08.006; numbering as in arXiv:1803.05866,
Section 5.2. -/
noncomputable def binaryRFStarDec : DecisionProblem := fun x =>
  match bitDecode (α := Shape × Shape × ℕ) x with
  | some (T₁, T₂, k) => decide (T₁.WellFormed ∧ T₂.WellFormed ∧ T₁.IsBinary ∧ T₂.IsBinary ∧
      T₁.size = T₂.size ∧ Shape.RFStarLE T₁ T₂ k)
  | none => false

open Classical in
/-- **The unlabelled maximum agreement subtree problem for three tree shapes.** The decision
problem that accepts a bitstring exactly when it decodes to a quadruple $(T_1, T_2, T_3, k)$ of
well-formed tree shapes of the same size, of any degree, and a natural number $k$ such that
their unlabelled maximum agreement subtree has at least $k$ leaves
(`Shape.UnlabelledMASTGE [T₁, T₂, T₃] k`). Other bitstrings are rejected.

Source: M. Lafond, N. El-Mabrouk, K. T. Huber and V. Moulton, "The complexity of comparing
multiply-labelled trees by extending phylogenetic-tree metrics", *Theoretical Computer Science*
760 (2019), 15–34, https://doi.org/10.1016/j.tcs.2018.08.006; numbering as in arXiv:1803.05866,
Section 6.1. -/
noncomputable def unlabelledMASTDec : DecisionProblem := fun x =>
  match bitDecode (α := Shape × Shape × Shape × ℕ) x with
  | some (T₁, T₂, T₃, k) => decide (T₁.WellFormed ∧ T₂.WellFormed ∧ T₃.WellFormed ∧
      T₁.size = T₂.size ∧ T₂.size = T₃.size ∧ Shape.UnlabelledMASTGE [T₁, T₂, T₃] k)
  | none => false

open Classical in
/-- **The extended Robinson–Foulds distance problem parameterized by the distance.** The
parameterized problem that accepts a bitstring and a parameter $k$ exactly when the bitstring
decodes to a pair $(T_1, T_2)$ of well-formed tree shapes of the same size with
$d^*_{RF}(T_1, T_2) \le k$ (`Shape.RFStarLE`). Other bitstrings are rejected.

Source: M. Lafond, N. El-Mabrouk, K. T. Huber and V. Moulton, "The complexity of comparing
multiply-labelled trees by extending phylogenetic-tree metrics", *Theoretical Computer Science*
760 (2019), 15–34, https://doi.org/10.1016/j.tcs.2018.08.006; numbering as in arXiv:1803.05866,
Section 5.3. -/
noncomputable def rfStarParam : ParamProblem := fun x k =>
  match bitDecode (α := Shape × Shape) x with
  | some (T₁, T₂) => decide (T₁.WellFormed ∧ T₂.WellFormed ∧ T₁.size = T₂.size ∧
      Shape.RFStarLE T₁ T₂ k)
  | none => false

open Classical in
/-- **The unlabelled maximum agreement subtree problem for $m$ tree shapes parameterized by the
maximum degree.** The parameterized problem that accepts a bitstring and a parameter $d$ exactly
when the bitstring decodes to a pair $(Ts, k)$ of a list $Ts$ of $m$ well-formed tree shapes,
possibly of different sizes, in which every node has at most $d$ children (`Shape.ChildrenLE`),
and a natural number $k$, such that their unlabelled maximum agreement subtree has at least $k$
leaves (`Shape.UnlabelledMASTGE`). Other bitstrings are rejected.

Source: M. Lafond, N. El-Mabrouk, K. T. Huber and V. Moulton, "The complexity of comparing
multiply-labelled trees by extending phylogenetic-tree metrics", *Theoretical Computer Science*
760 (2019), 15–34, https://doi.org/10.1016/j.tcs.2018.08.006; numbering as in arXiv:1803.05866,
Section 6.2. -/
noncomputable def unlabelledMASTParam (m : ℕ) : ParamProblem := fun x d =>
  match bitDecode (α := List Shape × ℕ) x with
  | some (Ts, k) => decide (Ts.length = m ∧ (∀ t ∈ Ts, t.WellFormed ∧ t.ChildrenLE d) ∧
      Shape.UnlabelledMASTGE Ts k)
  | none => false

/-! ### Statements -/

/-- **The extended path-difference distance problem is in NP** (Theorem 3.2, membership). The
decision problem `pathStarDec` belongs to `Cslib.Complexity.NP`.

Source: M. Lafond, N. El-Mabrouk, K. T. Huber and V. Moulton, "The complexity of comparing
multiply-labelled trees by extending phylogenetic-tree metrics", *Theoretical Computer Science*
760 (2019), 15–34, https://doi.org/10.1016/j.tcs.2018.08.006; numbering as in arXiv:1803.05866,
Theorem 3.2. -/
public theorem_wanted pathStarDec_mem_NP : pathStarDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to the extended path-difference distance problem** (Theorem 3.2, hardness).
There is a polynomial-time many-one reduction (`Cslib.Complexity.PolyManyOneRed`) from SAT
(`Cslib.CookLevin.satDec`) to `pathStarDec`.

Source: M. Lafond, N. El-Mabrouk, K. T. Huber and V. Moulton, "The complexity of comparing
multiply-labelled trees by extending phylogenetic-tree metrics", *Theoretical Computer Science*
760 (2019), 15–34, https://doi.org/10.1016/j.tcs.2018.08.006; numbering as in arXiv:1803.05866,
Lemma 3.1 and Theorem 3.2 (by reduction from Unrestricted Partition). -/
public theorem_wanted polyManyOneRed_satDec_pathStarDec :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec pathStarDec

/-- **The extended path-difference distance problem for binary tree shapes is in NP**
(Theorem 3.2, binary case, membership). The decision problem `binaryPathStarDec` belongs to
`Cslib.Complexity.NP`.

Source: M. Lafond, N. El-Mabrouk, K. T. Huber and V. Moulton, "The complexity of comparing
multiply-labelled trees by extending phylogenetic-tree metrics", *Theoretical Computer Science*
760 (2019), 15–34, https://doi.org/10.1016/j.tcs.2018.08.006; numbering as in arXiv:1803.05866,
Theorem 3.2. -/
public theorem_wanted binaryPathStarDec_mem_NP : binaryPathStarDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to the extended path-difference distance problem for binary tree shapes**
(Theorem 3.2, binary case, hardness). There is a polynomial-time many-one reduction
(`Cslib.Complexity.PolyManyOneRed`) from SAT (`Cslib.CookLevin.satDec`) to `binaryPathStarDec`.

Source: M. Lafond, N. El-Mabrouk, K. T. Huber and V. Moulton, "The complexity of comparing
multiply-labelled trees by extending phylogenetic-tree metrics", *Theoretical Computer Science*
760 (2019), 15–34, https://doi.org/10.1016/j.tcs.2018.08.006; numbering as in arXiv:1803.05866,
Theorem 3.2 (binary case, by resolving the reduction's nodes with caterpillars). -/
public theorem_wanted polyManyOneRed_satDec_binaryPathStarDec :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec binaryPathStarDec

/-- **The quadratic assignment problem for the path lengths of two tree shapes is in NP**
(Theorem 4.1, membership). The decision problem `treeQuadraticAssignmentDec` belongs to
`Cslib.Complexity.NP`.

Source: M. Lafond, N. El-Mabrouk, K. T. Huber and V. Moulton, "The complexity of comparing
multiply-labelled trees by extending phylogenetic-tree metrics", *Theoretical Computer Science*
760 (2019), 15–34, https://doi.org/10.1016/j.tcs.2018.08.006; numbering as in arXiv:1803.05866,
Theorem 4.1. -/
public theorem_wanted treeQuadraticAssignmentDec_mem_NP :
    treeQuadraticAssignmentDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to the quadratic assignment problem for the path lengths of two tree shapes**
(Theorem 4.1, hardness). There is a polynomial-time many-one reduction
(`Cslib.Complexity.PolyManyOneRed`) from SAT (`Cslib.CookLevin.satDec`) to
`treeQuadraticAssignmentDec`.

Source: M. Lafond, N. El-Mabrouk, K. T. Huber and V. Moulton, "The complexity of comparing
multiply-labelled trees by extending phylogenetic-tree metrics", *Theoretical Computer Science*
760 (2019), 15–34, https://doi.org/10.1016/j.tcs.2018.08.006; numbering as in arXiv:1803.05866,
Theorem 4.1 (by reduction from Unrestricted Partition). -/
public theorem_wanted polyManyOneRed_satDec_treeQuadraticAssignmentDec :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec treeQuadraticAssignmentDec

/-- **The extended Robinson–Foulds distance problem is in NP** (Theorem 5.5, membership). The
decision problem `rfStarDec` belongs to `Cslib.Complexity.NP`.

Source: M. Lafond, N. El-Mabrouk, K. T. Huber and V. Moulton, "The complexity of comparing
multiply-labelled trees by extending phylogenetic-tree metrics", *Theoretical Computer Science*
760 (2019), 15–34, https://doi.org/10.1016/j.tcs.2018.08.006; numbering as in arXiv:1803.05866,
Theorem 5.5. -/
public theorem_wanted rfStarDec_mem_NP : rfStarDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to the extended Robinson–Foulds distance problem** (Theorem 5.5, hardness).
There is a polynomial-time many-one reduction (`Cslib.Complexity.PolyManyOneRed`) from SAT
(`Cslib.CookLevin.satDec`) to `rfStarDec`.

Source: M. Lafond, N. El-Mabrouk, K. T. Huber and V. Moulton, "The complexity of comparing
multiply-labelled trees by extending phylogenetic-tree metrics", *Theoretical Computer Science*
760 (2019), 15–34, https://doi.org/10.1016/j.tcs.2018.08.006; numbering as in arXiv:1803.05866,
Theorem 5.5 (by reduction from Dominating Set). -/
public theorem_wanted polyManyOneRed_satDec_rfStarDec :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec rfStarDec

/-- **The extended Robinson–Foulds distance problem for tree shapes of height at most three is
in NP** (Theorem 5.5, membership). The decision problem `heightThreeRFStarDec` belongs to
`Cslib.Complexity.NP`.

Source: M. Lafond, N. El-Mabrouk, K. T. Huber and V. Moulton, "The complexity of comparing
multiply-labelled trees by extending phylogenetic-tree metrics", *Theoretical Computer Science*
760 (2019), 15–34, https://doi.org/10.1016/j.tcs.2018.08.006; numbering as in arXiv:1803.05866,
Theorem 5.5. -/
public theorem_wanted heightThreeRFStarDec_mem_NP : heightThreeRFStarDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to the extended Robinson–Foulds distance problem for tree shapes of height at
most three** (Theorem 5.5, hardness). There is a polynomial-time many-one reduction
(`Cslib.Complexity.PolyManyOneRed`) from SAT (`Cslib.CookLevin.satDec`) to
`heightThreeRFStarDec`.

Source: M. Lafond, N. El-Mabrouk, K. T. Huber and V. Moulton, "The complexity of comparing
multiply-labelled trees by extending phylogenetic-tree metrics", *Theoretical Computer Science*
760 (2019), 15–34, https://doi.org/10.1016/j.tcs.2018.08.006; numbering as in arXiv:1803.05866,
Theorem 5.5 (by reduction from Dominating Set). -/
public theorem_wanted polyManyOneRed_satDec_heightThreeRFStarDec :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec heightThreeRFStarDec

/-- **The extended Robinson–Foulds distance problem for binary tree shapes is in NP**
(Theorem 5.6, membership). The decision problem `binaryRFStarDec` belongs to
`Cslib.Complexity.NP`.

Source: M. Lafond, N. El-Mabrouk, K. T. Huber and V. Moulton, "The complexity of comparing
multiply-labelled trees by extending phylogenetic-tree metrics", *Theoretical Computer Science*
760 (2019), 15–34, https://doi.org/10.1016/j.tcs.2018.08.006; numbering as in arXiv:1803.05866,
Theorem 5.6. -/
public theorem_wanted binaryRFStarDec_mem_NP : binaryRFStarDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to the extended Robinson–Foulds distance problem for binary tree shapes**
(Theorem 5.6, hardness). There is a polynomial-time many-one reduction
(`Cslib.Complexity.PolyManyOneRed`) from SAT (`Cslib.CookLevin.satDec`) to `binaryRFStarDec`.

Source: M. Lafond, N. El-Mabrouk, K. T. Huber and V. Moulton, "The complexity of comparing
multiply-labelled trees by extending phylogenetic-tree metrics", *Theoretical Computer Science*
760 (2019), 15–34, https://doi.org/10.1016/j.tcs.2018.08.006; numbering as in arXiv:1803.05866,
Theorem 5.6 and the Appendix. -/
public theorem_wanted polyManyOneRed_satDec_binaryRFStarDec :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec binaryRFStarDec

/-- **Extended Robinson–Foulds distance of binary tree shapes through cluster matchings**
(Corollary 5.3). For well-formed binary tree shapes $T_1$ and $T_2$ of the same size,
$d^*_{RF}(T_1, T_2) = 4\,\mathrm{size}(T_1) - 2 - 2\mu(T_1, T_2)$ (as integers), where
$\mu(T_1, T_2)$ is the size of a maximum consistent cluster matching (`Shape.maxMatching`).

Source: M. Lafond, N. El-Mabrouk, K. T. Huber and V. Moulton, "The complexity of comparing
multiply-labelled trees by extending phylogenetic-tree metrics", *Theoretical Computer Science*
760 (2019), 15–34, https://doi.org/10.1016/j.tcs.2018.08.006; numbering as in arXiv:1803.05866,
Lemma 5.2 and Corollary 5.3. -/
public theorem_wanted rfStar_eq_of_isBinary {T₁ T₂ : Shape} (h₁ : T₁.WellFormed)
    (h₂ : T₂.WellFormed) (hb₁ : T₁.IsBinary) (hb₂ : T₂.IsBinary) (hsize : T₁.size = T₂.size) :
    (T₁.rfStar T₂ : ℤ) = 4 * T₁.size - 2 - 2 * T₁.maxMatching T₂

/-- **Inequality for maximum consistent cluster matchings** (Corollary 5.4). For well-formed
tree shapes $T_1, T_2, T_3$ of the same size,
$|V(T_2)| + \mu(T_1, T_3) \ge \mu(T_1, T_2) + \mu(T_2, T_3)$, where $|V(T_2)|$ is the number of
nodes of $T_2$ and $\mu$ is the size of a maximum consistent cluster matching
(`Shape.maxMatching`).

Source: M. Lafond, N. El-Mabrouk, K. T. Huber and V. Moulton, "The complexity of comparing
multiply-labelled trees by extending phylogenetic-tree metrics", *Theoretical Computer Science*
760 (2019), 15–34, https://doi.org/10.1016/j.tcs.2018.08.006; numbering as in arXiv:1803.05866,
Corollary 5.4. -/
public theorem_wanted maxMatching_add_maxMatching_le {T₁ T₂ T₃ : Shape} (h₁ : T₁.WellFormed)
    (h₂ : T₂.WellFormed) (h₃ : T₃.WellFormed) (h₁₂ : T₁.size = T₂.size)
    (h₂₃ : T₂.size = T₃.size) :
    T₁.maxMatching T₂ + T₂.maxMatching T₃ ≤ T₂.length + T₁.maxMatching T₃

/-- **The unlabelled maximum agreement subtree problem for three tree shapes is in NP**
(Theorem 6.1, membership). The decision problem `unlabelledMASTDec` belongs to
`Cslib.Complexity.NP`.

Source: M. Lafond, N. El-Mabrouk, K. T. Huber and V. Moulton, "The complexity of comparing
multiply-labelled trees by extending phylogenetic-tree metrics", *Theoretical Computer Science*
760 (2019), 15–34, https://doi.org/10.1016/j.tcs.2018.08.006; numbering as in arXiv:1803.05866,
Theorem 6.1. -/
public theorem_wanted unlabelledMASTDec_mem_NP : unlabelledMASTDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to the unlabelled maximum agreement subtree problem for three tree shapes**
(Theorem 6.1, hardness). There is a polynomial-time many-one reduction
(`Cslib.Complexity.PolyManyOneRed`) from SAT (`Cslib.CookLevin.satDec`) to `unlabelledMASTDec`.

Source: M. Lafond, N. El-Mabrouk, K. T. Huber and V. Moulton, "The complexity of comparing
multiply-labelled trees by extending phylogenetic-tree metrics", *Theoretical Computer Science*
760 (2019), 15–34, https://doi.org/10.1016/j.tcs.2018.08.006; numbering as in arXiv:1803.05866,
Theorem 6.1 (by reduction from Restricted 3D-Matching). -/
public theorem_wanted polyManyOneRed_satDec_unlabelledMASTDec :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec unlabelledMASTDec

/-- **The extended Robinson–Foulds distance is fixed-parameter tractable in the distance**
(Theorem 5.9). The parameterized problem `rfStarParam` is fixed-parameter tractable (`FPT`).
Moreover, there is a polynomial-time computable `A` (`IsPolyTime`) with
`rfStarParam x k = A (x, 1^((2k + 1)^k))` for every bitstring `x` and every `k`, where
`1^((2k + 1)^k)` is the list of $(2k + 1)^k$ entries `true`: the problem is decided in time
polynomial in the input length and in $(2k + 1)^k = 2^{k \log_2 (2k + 1)}$. The first part follows
from the second. The cubic dependence on the number of leaves in the source's bound
$O(2^{k \log (2k + 1)} n^3)$, which counts the steps of a random-access machine, is not stated.

Source: M. Lafond, N. El-Mabrouk, K. T. Huber and V. Moulton, "The complexity of comparing
multiply-labelled trees by extending phylogenetic-tree metrics", *Theoretical Computer Science*
760 (2019), 15–34, https://doi.org/10.1016/j.tcs.2018.08.006; numbering as in arXiv:1803.05866,
Section 5.3 and Theorem 5.9. -/
public theorem_wanted rfStarParam_fpt :
    FPT rfStarParam ∧
      ∃ A : List Bool × List Bool → Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime A ∧
        ∀ x k, rfStarParam x k = A (x, List.replicate ((2 * k + 1) ^ k) true)

/-- **The unlabelled maximum agreement subtree of a fixed number of tree shapes is
fixed-parameter tractable in the maximum degree** (Theorem 6.3). For every number $m$ of tree
shapes, the parameterized problem `unlabelledMASTParam m`, whose parameter bounds the number of
children of every node, is fixed-parameter tractable (`FPT`). The source's explicit running time
$O((2n)^m \cdot d^3 \cdot 2^{d \log d \cdot (m + 1/2)})$ is not stated.

Source: M. Lafond, N. El-Mabrouk, K. T. Huber and V. Moulton, "The complexity of comparing
multiply-labelled trees by extending phylogenetic-tree metrics", *Theoretical Computer Science*
760 (2019), 15–34, https://doi.org/10.1016/j.tcs.2018.08.006; numbering as in arXiv:1803.05866,
Section 6.2 and Theorem 6.3. -/
public theorem_wanted unlabelledMASTParam_fpt (m : ℕ) : FPT (unlabelledMASTParam m)

end WantedExt.Biology.ComputationalBiology.ExtendedTreeMetricsWanted
