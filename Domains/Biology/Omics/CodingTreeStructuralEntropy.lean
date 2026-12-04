/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Structural entropy of coding trees

Let `X = (x_ij)` be a real matrix on the bins `Fin n`. For a set `U` of bins, the volume is
`V(U) = ∑_{i ∈ U} ∑_j x_ij` and the cut is `g(U) = ∑_{i ∈ U} ∑_{j ∉ U} x_ij`, and
`2m = ∑_{i,j} x_ij`. A coding tree codes runs of consecutive bins: the root codes all bins and
the children of a node, read from left to right, partition its bins into consecutive runs. A
non-root node coding `U` with parent coding `P` has structural entropy
`-(g(U) / 2m) * log₂ (V(U) / V(P))`, a bin `i` in a leaf coding `L` has structural entropy
`-(g({i}) / 2m) * log₂ (V({i}) / V(L))`, and the entropy of the tree is the sum over its non-root
nodes and its bins.

A coding tree is encoded by the widths of its leaves (`CodingTree`); a tree placed at `a` codes
the bins `a ≤ i < a + width`. Lean's conventions `x / 0 = 0` and `log₂ 0 = 0` apply throughout.
The results assume at most that the entries of `X` are nonnegative, which holds for every Hi-C
matrix (`IsHiCMatrix`).

## Main results

* `cut_le_sum_and_sum_vol_eq`: if the sets `v_t` partition `U`, then `g(U) ≤ ∑_t g(v_t)` and
  `∑_t V(v_t) = V(U)`.
* `entropy_leaf_sub_entropy_split` and `exists_refinement`: splitting a leaf into two
  consecutive leaves changes the entropy by an explicit amount and never raises it, so
  `minEntropy_codingTrees_succ_le` gives that the minimum over trees with `k + 1` leaves is at
  most the minimum over trees with `k` leaves.
* `entropy_node_sub_entropy_binarized` and `exists_binary_le`: grouping all children but the
  first of a node under a new node changes the entropy by an explicit amount and never raises it,
  so every
  coding tree has a binary coding tree with the same width and leaves and no larger entropy;
  `exists_binary_isOptimal_codingTrees` and `exists_binary_isOptimal_allTrees` give binary
  optimal trees.
* `isLeast_minEntropy_binaryTrees`: the interval recurrence for the minimum entropy `S(a, b, k)`
  of binary coding trees of the bins `a ≤ i < b` with `k` leaves, and `isOptimal_node` builds an
  optimal coding tree from optimal subtrees at a minimizing split.
* `minEntropy_heightTrees_one`, `minEntropy_heightTrees_succ` and `isLeast_minForestEntropy`:
  the interval recurrence for trees of height at most `h` with `k` leaves, and
  `isLeast_minEntropy_heightTreesAtMost` for at most `k` leaves.

The running-time bounds of the source are not formalized.

## References

* Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical topologically
  associated domains with optimized structural information", Genome Biology 22:45 (2021),
  Methods, Eqs. (1)–(6), Lemmas 1–3 and Theorems 1–2.
-/

@[expose] public section

namespace Domains.Biology.Omics.CodingTreeStructuralEntropy

open Finset

variable {n : ℕ}

/-- **Hi-C matrix.** A real matrix `X = (x_ij)` on the bins `Fin n` is a Hi-C matrix when it is
symmetric (`x_ij = x_ji`), nonnegative (`0 ≤ x_ij`) and has zero diagonal (`x_ii = 0`).

Source: Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information", Genome Biology 22:45
(2021), Methods, "Notation and definition". -/
def IsHiCMatrix (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, X i j = X j i) ∧ (∀ i j, 0 ≤ X i j) ∧ ∀ i, X i i = 0

/-- **Consecutive bins.** `bins n a b` is the set of bins `i : Fin n` with `a ≤ i < b`.

Source: Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information", Genome Biology 22:45
(2021), Methods, "Coding tree". -/
def bins (n a b : ℕ) : Finset (Fin n) :=
  univ.filter fun i => a ≤ (i : ℕ) ∧ (i : ℕ) < b

/-- **Volume of a set of bins.** `vol X U = V(U) = ∑_{i ∈ U} ∑_j x_ij`.

Source: Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information", Genome Biology 22:45
(2021), Methods, "Coding tree". -/
def vol (X : Matrix (Fin n) (Fin n) ℝ) (U : Finset (Fin n)) : ℝ :=
  ∑ i ∈ U, ∑ j, X i j

/-- **Cut of a set of bins.** `cut X U = g(U) = ∑_{i ∈ U} ∑_{j ∉ U} x_ij`.

Source: Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information", Genome Biology 22:45
(2021), Methods, "Coding tree". -/
def cut (X : Matrix (Fin n) (Fin n) ℝ) (U : Finset (Fin n)) : ℝ :=
  ∑ i ∈ U, ∑ j ∈ Uᶜ, X i j

/-- **Total contact weight.** `totalWeight X = 2m = ∑_{i,j} x_ij`.

Source: Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information", Genome Biology 22:45
(2021), Methods, "Coding tree". -/
def totalWeight (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, X i j

/-- **Structural entropy of a bin set relative to a parent set.**
`nodeEntropy X U P = -(g(U) / 2m) * log₂ (V(U) / V(P))`. With `U` the bins of a node and `P`
those of its parent this is Eq. (1); with `U = {i}` and `P` the bins of the leaf holding bin `i`
it is Eq. (2). Lean's conventions `x / 0 = 0` and `Real.logb 2 0 = 0` apply.

Source: Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information", Genome Biology 22:45
(2021), Methods, Eqs. (1) and (2). -/
noncomputable def nodeEntropy (X : Matrix (Fin n) (Fin n) ℝ) (U P : Finset (Fin n)) : ℝ :=
  -(cut X U / totalWeight X) * Real.logb 2 (vol X U / vol X P)

/-- **Coding tree, by the widths of its leaves.** A coding tree is a leaf `leaf w`, coding `w`
consecutive bins, or a node `node cs` whose children `cs`, read from left to right, code
consecutive runs of bins that together form the bins of the node. A tree placed at `a` codes
`bins n a (a + width)` and its children are placed one after another from `a`.

Source: Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information", Genome Biology 22:45
(2021), Methods, "Coding tree". -/
inductive CodingTree where
  /-- A leaf coding `width` consecutive bins. -/
  | leaf (width : ℕ)
  /-- A node with the given children, from left to right. -/
  | node (children : List CodingTree)

namespace CodingTree

mutual
/-- **Width of a coding tree.** `width (leaf w) = w` and `width (node cs) = widthList cs`.

Source: Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information", Genome Biology 22:45
(2021), Methods, "Coding tree". -/
def width : CodingTree → ℕ
  | leaf w => w
  | node cs => widthList cs
/-- **Total width of a list of coding trees.** `widthList [] = 0` and
`widthList (c :: cs) = width c + widthList cs`.

Source: Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information", Genome Biology 22:45
(2021), Methods, "Coding tree". -/
def widthList : List CodingTree → ℕ
  | [] => 0
  | c :: cs => width c + widthList cs
end

mutual
/-- **Number of leaves of a coding tree.** `leaves (leaf w) = 1` and
`leaves (node cs) = leavesList cs`.

Source: Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information", Genome Biology 22:45
(2021), Methods, "Coding tree". -/
def leaves : CodingTree → ℕ
  | leaf _ => 1
  | node cs => leavesList cs
/-- **Total number of leaves of a list of coding trees.** `leavesList [] = 0` and
`leavesList (c :: cs) = leaves c + leavesList cs`.

Source: Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information", Genome Biology 22:45
(2021), Methods, "Coding tree". -/
def leavesList : List CodingTree → ℕ
  | [] => 0
  | c :: cs => leaves c + leavesList cs
end

mutual
/-- **Height of a coding tree.** `height (leaf w) = 0` and
`height (node cs) = heightList cs + 1`.

Source: Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information", Genome Biology 22:45
(2021), Methods, "Coding tree". -/
def height : CodingTree → ℕ
  | leaf _ => 0
  | node cs => heightList cs + 1
/-- **Largest height in a list of coding trees.** `heightList [] = 0` and
`heightList (c :: cs) = max (height c) (heightList cs)`.

Source: Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information", Genome Biology 22:45
(2021), Methods, "Coding tree". -/
def heightList : List CodingTree → ℕ
  | [] => 0
  | c :: cs => max (height c) (heightList cs)
end

mutual
/-- **Valid coding tree.** A leaf `leaf w` is valid when `1 ≤ w`, and a node `node cs` is valid
when `cs ≠ []` and every child is valid (`ValidList cs`).

Source: Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information", Genome Biology 22:45
(2021), Methods, "Coding tree". -/
def Valid : CodingTree → Prop
  | leaf w => 1 ≤ w
  | node cs => cs ≠ [] ∧ ValidList cs
/-- **List of valid coding trees.** `ValidList []` holds, and `ValidList (c :: cs)` means
`Valid c ∧ ValidList cs`.

Source: Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information", Genome Biology 22:45
(2021), Methods, "Coding tree". -/
def ValidList : List CodingTree → Prop
  | [] => True
  | c :: cs => Valid c ∧ ValidList cs
end

mutual
/-- **Binary coding tree.** Every leaf is binary, and `node cs` is binary when `cs` has exactly
two entries and each is binary (`IsBinaryList cs`).

Source: Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information", Genome Biology 22:45
(2021), Methods, "Coding tree". -/
def IsBinary : CodingTree → Prop
  | leaf _ => True
  | node cs => cs.length = 2 ∧ IsBinaryList cs
/-- **List of binary coding trees.** `IsBinaryList []` holds, and `IsBinaryList (c :: cs)`
means `IsBinary c ∧ IsBinaryList cs`.

Source: Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information", Genome Biology 22:45
(2021), Methods, "Coding tree". -/
def IsBinaryList : List CodingTree → Prop
  | [] => True
  | c :: cs => IsBinary c ∧ IsBinaryList cs
end

mutual
/-- **Structural entropy of a coding tree.** For a tree placed at `a`, `entropy X a T` is the
sum of `nodeEntropy X U P` over its non-root nodes, with `U` the bins of the node and `P` those
of its parent, plus the sum of `nodeEntropy X {i} L` over its bins `i`, with `L` the bins of the
leaf holding `i`; this is Eq. (3), the root contributing `0`. Recursively,
`entropy X a (leaf w)` is the sum of `nodeEntropy X {i} (bins n a (a + w))` over
`i ∈ bins n a (a + w)`, and `entropy X a (node cs)` is
`entropyList X (bins n a (a + widthList cs)) a cs`.

Source: Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information", Genome Biology 22:45
(2021), Methods, Eq. (3). -/
noncomputable def entropy (X : Matrix (Fin n) (Fin n) ℝ) : ℕ → CodingTree → ℝ
  | a, leaf w => ∑ i ∈ bins n a (a + w), nodeEntropy X {i} (bins n a (a + w))
  | a, node cs => entropyList X (bins n a (a + widthList cs)) a cs
/-- **Structural entropy of sibling coding trees.** For trees placed one after another from `a`
whose parent codes `P`, `entropyList X P a [] = 0`, and `entropyList X P a (c :: cs)` is
`nodeEntropy X (bins n a (a + width c)) P + entropy X a c + entropyList X P (a + width c) cs`.

Source: Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information", Genome Biology 22:45
(2021), Methods, Eq. (3). -/
noncomputable def entropyList (X : Matrix (Fin n) (Fin n) ℝ) :
    Finset (Fin n) → ℕ → List CodingTree → ℝ
  | _, _, [] => 0
  | P, a, c :: cs => nodeEntropy X (bins n a (a + width c)) P + entropy X a c +
      entropyList X P (a + width c) cs
end

end CodingTree

open CodingTree

/-- **Bins of the children of a node.** For coding trees placed one after another from `a`,
`childBins n a [] = []`, and `childBins n a (c :: cs)` is the list with head
`bins n a (a + width c)` and tail `childBins n (a + width c) cs`.

Source: Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information", Genome Biology 22:45
(2021), Methods, Lemma 3. -/
def childBins (n : ℕ) : ℕ → List CodingTree → List (Finset (Fin n))
  | _, [] => []
  | a, c :: cs => bins n a (a + c.width) :: childBins n (a + c.width) cs

/-- **Coding trees with given width and number of leaves.** `codingTrees w k` is the set of
valid coding trees `T` with `T.width = w` and `T.leaves = k`.

Source: Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information", Genome Biology 22:45
(2021), Methods, "Finding optimal coding trees". -/
def codingTrees (w k : ℕ) : Set CodingTree :=
  {T | T.Valid ∧ T.width = w ∧ T.leaves = k}

/-- **Binary coding trees with given width and number of leaves.** `binaryTrees w k` is the set
of `T ∈ codingTrees w k` with `T.IsBinary`.

Source: Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information", Genome Biology 22:45
(2021), Methods, Eq. (5). -/
def binaryTrees (w k : ℕ) : Set CodingTree :=
  {T | T ∈ codingTrees w k ∧ T.IsBinary}

/-- **Coding trees of bounded height.** `heightTrees w k h` is the set of
`T ∈ codingTrees w k` with `T.height ≤ h`.

Source: Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information", Genome Biology 22:45
(2021), Methods, Eq. (6). -/
def heightTrees (w k h : ℕ) : Set CodingTree :=
  {T | T ∈ codingTrees w k ∧ T.height ≤ h}

/-- **Coding trees of bounded height with at most `k` leaves.** `heightTreesAtMost w k h` is the
set of valid coding trees `T` with `T.width = w`, `T.leaves ≤ k` and `T.height ≤ h`.

Source: Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information", Genome Biology 22:45
(2021), Methods, Theorem 2. -/
def heightTreesAtMost (w k h : ℕ) : Set CodingTree :=
  {T | T.Valid ∧ T.width = w ∧ T.leaves ≤ k ∧ T.height ≤ h}

/-- **Sibling lists of bounded height.** `heightForests w k h` is the set of lists `cs` of
coding trees with `ValidList cs`, `widthList cs = w`, `leavesList cs = k` and `c.height ≤ h`
for every `c ∈ cs`.

Source: Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information", Genome Biology 22:45
(2021), Methods, Eq. (6). -/
def heightForests (w k h : ℕ) : Set (List CodingTree) :=
  {cs | ValidList cs ∧ widthList cs = w ∧ leavesList cs = k ∧ ∀ c ∈ cs, c.height ≤ h}

/-- **Minimum entropy over a set of coding trees.** `minEntropy X a s` is the infimum of
`T.entropy X a` over `T ∈ s`; Lean's convention `sInf ∅ = 0` applies.

Source: Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information", Genome Biology 22:45
(2021), Methods, Eq. (5). -/
noncomputable def minEntropy (X : Matrix (Fin n) (Fin n) ℝ) (a : ℕ) (s : Set CodingTree) : ℝ :=
  sInf ((fun T => T.entropy X a) '' s)

/-- **Minimum entropy over a set of sibling lists.** `minForestEntropy X P a s` is the infimum
of `entropyList X P a cs` over `cs ∈ s`; Lean's convention `sInf ∅ = 0` applies.

Source: Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information", Genome Biology 22:45
(2021), Methods, Eq. (6). -/
noncomputable def minForestEntropy (X : Matrix (Fin n) (Fin n) ℝ) (P : Finset (Fin n)) (a : ℕ)
    (s : Set (List CodingTree)) : ℝ :=
  sInf ((fun cs => entropyList X P a cs) '' s)

/-- **Optimal coding tree in a set.** `IsOptimal X a s T` means `T ∈ s` and
`T.entropy X a ≤ T'.entropy X a` for every `T' ∈ s`.

Source: Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information", Genome Biology 22:45
(2021), Methods, "Coding tree". -/
def IsOptimal (X : Matrix (Fin n) (Fin n) ℝ) (a : ℕ) (s : Set CodingTree) (T : CodingTree) :
    Prop :=
  T ∈ s ∧ ∀ T' ∈ s, T.entropy X a ≤ T'.entropy X a

variable {X : Matrix (Fin n) (Fin n) ℝ}

/-! ### Volumes, cuts and node entropies -/

private lemma vol_nonneg (hX : ∀ i j, 0 ≤ X i j) (U : Finset (Fin n)) : 0 ≤ vol X U :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => hX i j

private lemma cut_nonneg (hX : ∀ i j, 0 ≤ X i j) (U : Finset (Fin n)) : 0 ≤ cut X U :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => hX i j

private lemma totalWeight_nonneg (hX : ∀ i j, 0 ≤ X i j) : 0 ≤ totalWeight X :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => hX i j

private lemma cut_le_vol (hX : ∀ i j, 0 ≤ X i j) (U : Finset (Fin n)) : cut X U ≤ vol X U :=
  sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => hX i j

private lemma vol_mono (hX : ∀ i j, 0 ≤ X i j) {U P : Finset (Fin n)} (h : U ⊆ P) :
    vol X U ≤ vol X P :=
  sum_le_sum_of_subset_of_nonneg h fun i _ _ => sum_nonneg fun j _ => hX i j

private lemma logb_vol_div_nonpos (hX : ∀ i j, 0 ≤ X i j) {U P : Finset (Fin n)} (h : U ⊆ P) :
    Real.logb 2 (vol X U / vol X P) ≤ 0 :=
  Real.logb_nonpos one_lt_two (div_nonneg (vol_nonneg hX U) (vol_nonneg hX P))
    (div_le_one_of_le₀ (vol_mono hX h) (vol_nonneg hX P))

private lemma nodeEntropy_nonneg (hX : ∀ i j, 0 ≤ X i j) {U P : Finset (Fin n)} (h : U ⊆ P) :
    0 ≤ nodeEntropy X U P :=
  mul_nonneg_of_nonpos_of_nonpos
    (neg_nonpos.2 (div_nonneg (cut_nonneg hX U) (totalWeight_nonneg hX)))
    (logb_vol_div_nonpos hX h)

private lemma nodeEntropy_self (U : Finset (Fin n)) : nodeEntropy X U U = 0 := by
  rcases eq_or_ne (vol X U) 0 with h | h <;> simp [nodeEntropy, h]

private lemma nodeEntropy_rebase (hX : ∀ i j, 0 ≤ X i j) {U Q P : Finset (Fin n)} (hUQ : U ⊆ Q)
    (hQP : Q ⊆ P) :
    nodeEntropy X U P =
      nodeEntropy X U Q - cut X U / totalWeight X * Real.logb 2 (vol X Q / vol X P) := by
  rcases (vol_nonneg hX U).eq_or_lt with h0 | hpos
  · have hc : cut X U = 0 :=
      le_antisymm ((cut_le_vol hX U).trans_eq h0.symm) (cut_nonneg hX U)
    simp [nodeEntropy, hc]
  · have hQ : 0 < vol X Q := hpos.trans_le (vol_mono hX hUQ)
    have hP : 0 < vol X P := hQ.trans_le (vol_mono hX hQP)
    have e : vol X U / vol X P = vol X U / vol X Q * (vol X Q / vol X P) := by
      field_simp
    rw [nodeEntropy, nodeEntropy, e, Real.logb_mul (div_pos hpos hQ).ne' (div_pos hQ hP).ne']
    ring

private lemma mem_bins {a b : ℕ} {i : Fin n} : i ∈ bins n a b ↔ a ≤ (i : ℕ) ∧ (i : ℕ) < b := by
  simp [bins]

private lemma bins_union {a c b : ℕ} (hac : a ≤ c) (hcb : c ≤ b) :
    bins n a c ∪ bins n c b = bins n a b := by
  ext i
  simp only [mem_union, mem_bins]
  omega

private lemma bins_disjoint (a c b : ℕ) : Disjoint (bins n a c) (bins n c b) :=
  disjoint_left.2 fun i h1 h2 => by rw [mem_bins] at h1 h2; omega

private lemma bins_subset {a b a' b' : ℕ} (ha : a ≤ a') (hb : b' ≤ b) :
    bins n a' b' ⊆ bins n a b :=
  fun i hi => by rw [mem_bins] at hi ⊢; omega

private lemma cut_union_le (hX : ∀ i j, 0 ≤ X i j) {A B : Finset (Fin n)} (h : Disjoint A B) :
    cut X (A ∪ B) ≤ cut X A + cut X B := by
  unfold cut
  rw [sum_union h]
  exact add_le_add
    (sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg
      (compl_subset_compl.2 subset_union_left) fun j _ _ => hX i j)
    (sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg
      (compl_subset_compl.2 subset_union_right) fun j _ _ => hX i j)

private lemma cut_le_sum_singleton (hX : ∀ i j, 0 ≤ X i j) (A : Finset (Fin n)) :
    cut X A ≤ ∑ i ∈ A, cut X {i} := by
  unfold cut
  refine sum_le_sum fun i hi => ?_
  rw [sum_singleton]
  exact sum_le_sum_of_subset_of_nonneg
    (compl_subset_compl.2 (singleton_subset_iff.2 hi)) fun j _ _ => hX i j

/-- **Cut and volume of a partition (Lemma 1).** Let the entries of `X` be nonnegative, and let
the sets `v t`, `t ∈ s`, be pairwise disjoint with union `U`. Then `g(U) ≤ ∑_{t ∈ s} g(v t)` and
`∑_{t ∈ s} V(v t) = V(U)`, so in particular `∑_{t ∈ s} V(v t) ≥ V(U)`.

Source: Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information", Genome Biology 22:45
(2021), Methods, Lemma 1. -/
theorem cut_le_sum_and_sum_vol_eq (hX : ∀ i j, 0 ≤ X i j) {ι : Type*} (s : Finset ι)
    (v : ι → Finset (Fin n)) (U : Finset (Fin n)) (hv : (s : Set ι).PairwiseDisjoint v)
    (hU : s.biUnion v = U) :
    cut X U ≤ ∑ t ∈ s, cut X (v t) ∧ ∑ t ∈ s, vol X (v t) = vol X U := by
  subst hU
  refine ⟨?_, ?_⟩
  · unfold cut
    rw [sum_biUnion hv]
    exact sum_le_sum fun t ht => sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg
      (compl_subset_compl.2 (subset_biUnion_of_mem v ht)) fun j _ _ => hX i j
  · unfold vol
    exact (sum_biUnion hv).symm

/-! ### Basic facts about coding trees -/

private theorem tree_induction {p : CodingTree → Prop} (leaf : ∀ w, p (.leaf w))
    (node : ∀ cs, (∀ c ∈ cs, p c) → p (.node cs)) (T : CodingTree) : p T :=
  CodingTree.rec (motive_1 := p) (motive_2 := fun cs => ∀ c ∈ cs, p c) leaf node
    (fun _ h => by simp at h)
    (fun c cs hc hcs d hd => by
      rcases List.mem_cons.1 hd with rfl | hd
      · exact hc
      · exact hcs d hd) T

private lemma validList_iff : ∀ cs : List CodingTree, ValidList cs ↔ ∀ c ∈ cs, c.Valid
  | [] => by simp [ValidList]
  | c :: cs => by simp [ValidList, validList_iff cs]

private lemma heightList_le_iff (h : ℕ) :
    ∀ cs : List CodingTree, heightList cs ≤ h ↔ ∀ c ∈ cs, c.height ≤ h
  | [] => by simp [heightList]
  | c :: cs => by simp [heightList, heightList_le_iff h cs]

private lemma valid_node {cs : List CodingTree} :
    (node cs).Valid ↔ cs ≠ [] ∧ ∀ c ∈ cs, c.Valid := by
  rw [Valid, validList_iff]

private lemma valid_pair {l r : CodingTree} : (node [l, r]).Valid ↔ l.Valid ∧ r.Valid := by
  simp [Valid, ValidList]

private lemma isBinary_pair {l r : CodingTree} :
    (node [l, r]).IsBinary ↔ l.IsBinary ∧ r.IsBinary := by
  simp [IsBinary, IsBinaryList]

private lemma width_pair (l r : CodingTree) : (node [l, r]).width = l.width + r.width := by
  simp [width, widthList]

private lemma leaves_pair (l r : CodingTree) : (node [l, r]).leaves = l.leaves + r.leaves := by
  simp [leaves, leavesList]

private lemma entropy_pair (a : ℕ) (l r : CodingTree) :
    (node [l, r]).entropy X a =
      nodeEntropy X (bins n a (a + l.width)) (bins n a (a + l.width + r.width)) + l.entropy X a +
        (nodeEntropy X (bins n (a + l.width) (a + l.width + r.width))
          (bins n a (a + l.width + r.width)) + r.entropy X (a + l.width)) := by
  simp only [entropy, entropyList, widthList, add_zero, add_assoc]

private theorem one_le_leaves_le_width (T : CodingTree) (hT : T.Valid) :
    1 ≤ T.leaves ∧ T.leaves ≤ T.width := by
  induction T using tree_induction with
  | leaf w => simp only [Valid] at hT; simp [leaves, width, hT]
  | node cs ih =>
    rw [valid_node] at hT
    obtain ⟨hne, hcs⟩ := hT
    have key : ∀ ds : List CodingTree, (∀ d ∈ ds, d ∈ cs) →
        ds.length ≤ leavesList ds ∧ leavesList ds ≤ widthList ds := by
      intro ds
      induction ds with
      | nil => simp [leavesList, widthList]
      | cons d ds ihd =>
        intro hsub
        have h1 := ih d (hsub d (by simp)) (hcs d (hsub d (by simp)))
        have h2 := ihd fun e he => hsub e (List.mem_cons_of_mem _ he)
        simp only [List.length_cons, leavesList, widthList]
        omega
    have h := key cs fun d hd => hd
    have := List.length_pos_of_ne_nil hne
    simp only [leaves, width]
    omega

/-- **Structural entropy of a coding tree is nonnegative.** If the entries of `X` are
nonnegative, then `0 ≤ T.entropy X a` for every coding tree `T` and every position `a`.

Source: Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information", Genome Biology 22:45
(2021), Methods, Eqs. (1)–(3). -/
theorem entropy_nonneg (hX : ∀ i j, 0 ≤ X i j) (T : CodingTree) (a : ℕ) :
    0 ≤ T.entropy X a := by
  induction T using tree_induction generalizing a with
  | leaf w =>
    simp only [entropy]
    exact sum_nonneg fun i hi => nodeEntropy_nonneg hX (singleton_subset_iff.2 hi)
  | node cs ih =>
    simp only [entropy]
    have key : ∀ ds : List CodingTree, (∀ d ∈ ds, d ∈ cs) → ∀ (P : Finset (Fin n)) (a : ℕ),
        bins n a (a + widthList ds) ⊆ P → 0 ≤ entropyList X P a ds := by
      intro ds
      induction ds with
      | nil => intro _ P a _; simp [entropyList]
      | cons d ds ihd =>
        intro hsub P a hP
        simp only [widthList] at hP
        simp only [entropyList]
        have h1 : 0 ≤ nodeEntropy X (bins n a (a + d.width)) P :=
          nodeEntropy_nonneg hX ((bins_subset le_rfl (by omega)).trans hP)
        have h2 := ih d (hsub d (by simp)) a
        have h3 := ihd (fun e he => hsub e (List.mem_cons_of_mem _ he)) P (a + d.width)
          ((bins_subset (by omega) (by omega)).trans hP)
        linarith
    exact key cs (fun d hd => hd) _ a subset_rfl

/-! ### Splitting a leaf -/

private lemma sum_nodeEntropy_rebase (hX : ∀ i j, 0 ≤ X i j) {A Q P : Finset (Fin n)}
    (hAQ : A ⊆ Q) (hQP : Q ⊆ P) :
    ∑ i ∈ A, nodeEntropy X {i} P = ∑ i ∈ A, nodeEntropy X {i} Q -
      (∑ i ∈ A, cut X {i}) / totalWeight X * Real.logb 2 (vol X Q / vol X P) := by
  rw [sum_congr rfl fun i hi => nodeEntropy_rebase hX (singleton_subset_iff.2 (hAQ hi)) hQP,
    sum_sub_distrib]
  simp only [div_eq_mul_inv, sum_mul]

private lemma prod_nonneg_aux {x y t L : ℝ} (hxy : x ≤ y) (ht : 0 ≤ t) (hL : L ≤ 0) :
    0 ≤ (x - y) / t * L :=
  mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hxy) ht) hL

/-- **Entropy change when a leaf is split.** Let the entries of `X` be nonnegative and let
`a ≤ c ≤ b`. Let `v` be the leaf coding the bins `a ≤ i < b`, placed at `a`, and let `T` be the
node with the two leaves `v₁` coding `a ≤ i < c` and `v₂` coding `c ≤ i < b`. Then the entropy
of `v` minus the entropy of `T` equals
`∑_{s = 1, 2} (g(v_s) - ∑_{i ∈ v_s} g({i})) / 2m * log₂ (V(v_s) / V(v))`.

Source: Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information", Genome Biology 22:45
(2021), Methods, proof of Lemma 2. -/
theorem entropy_leaf_sub_entropy_split (hX : ∀ i j, 0 ≤ X i j) {a c b : ℕ} (hac : a ≤ c)
    (hcb : c ≤ b) :
    (leaf (b - a)).entropy X a - (node [leaf (c - a), leaf (b - c)]).entropy X a =
      (cut X (bins n a c) - ∑ i ∈ bins n a c, cut X {i}) / totalWeight X *
          Real.logb 2 (vol X (bins n a c) / vol X (bins n a b)) +
        (cut X (bins n c b) - ∑ i ∈ bins n c b, cut X {i}) / totalWeight X *
          Real.logb 2 (vol X (bins n c b) / vol X (bins n a b)) := by
  have e1 : a + (b - a) = b := by omega
  have e2 : a + (c - a) = c := by omega
  have e3 : c + (b - c) = b := by omega
  rw [entropy_pair]
  simp only [entropy, width, e1, e2, e3, add_assoc]
  have hsplit : ∑ i ∈ bins n a b, nodeEntropy X {i} (bins n a b) =
      ∑ i ∈ bins n a c, nodeEntropy X {i} (bins n a b) +
        ∑ i ∈ bins n c b, nodeEntropy X {i} (bins n a b) := by
    rw [← sum_union (bins_disjoint a c b), bins_union hac hcb]
  rw [hsplit, sum_nodeEntropy_rebase hX subset_rfl (bins_subset le_rfl hcb),
    sum_nodeEntropy_rebase hX subset_rfl (bins_subset hac le_rfl)]
  simp only [nodeEntropy]
  ring

private lemma entropy_split_le_entropy_leaf (hX : ∀ i j, 0 ≤ X i j) {a c b : ℕ} (hac : a ≤ c)
    (hcb : c ≤ b) :
    (node [leaf (c - a), leaf (b - c)]).entropy X a ≤ (leaf (b - a)).entropy X a := by
  have h := entropy_leaf_sub_entropy_split (X := X) hX hac hcb
  have t1 := prod_nonneg_aux (cut_le_sum_singleton hX (bins n a c)) (totalWeight_nonneg hX)
    (logb_vol_div_nonpos hX (bins_subset (n := n) (a := a) (a' := a) le_rfl hcb))
  have t2 := prod_nonneg_aux (cut_le_sum_singleton hX (bins n c b)) (totalWeight_nonneg hX)
    (logb_vol_div_nonpos hX (bins_subset (n := n) (b := b) (b' := b) hac le_rfl))
  linarith

/-- **Refining a coding tree by one leaf (Lemma 2, one tree).** Let the entries of `X` be
nonnegative and let `T` be a valid coding tree with fewer leaves than bins. Then some valid
coding tree `T'` has the same width, one more leaf, and `T'.entropy X a ≤ T.entropy X a` for
every position `a`.

Source: Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information", Genome Biology 22:45
(2021), Methods, Lemma 2 and its proof. -/
theorem exists_refinement (hX : ∀ i j, 0 ≤ X i j) (T : CodingTree) (hT : T.Valid)
    (hlt : T.leaves < T.width) :
    ∃ T' : CodingTree, T'.Valid ∧ T'.width = T.width ∧ T'.leaves = T.leaves + 1 ∧
      ∀ a, T'.entropy X a ≤ T.entropy X a := by
  induction T using tree_induction with
  | leaf w =>
    simp only [leaves, width] at hlt
    refine ⟨node [leaf 1, leaf (w - 1)], ?_, ?_, ?_, fun a => ?_⟩
    · rw [valid_pair]
      simp only [Valid]
      omega
    · rw [width_pair]
      simp only [width]
      omega
    · rw [leaves_pair]
      simp only [leaves]
    · have h := entropy_split_le_entropy_leaf hX (X := X) (a := a) (c := a + 1) (b := a + w)
        (by omega) (by omega)
      have e1 : a + 1 - a = 1 := by omega
      have e2 : a + w - (a + 1) = w - 1 := by omega
      have e3 : a + w - a = w := by omega
      rw [e1, e2, e3] at h
      exact h
  | node cs ih =>
    rw [valid_node] at hT
    obtain ⟨hne, hcs⟩ := hT
    simp only [leaves, width] at hlt
    have key : ∀ ds : List CodingTree, (∀ d ∈ ds, d ∈ cs) → leavesList ds < widthList ds →
        ∃ ds' : List CodingTree, ds'.length = ds.length ∧ (∀ d ∈ ds', d.Valid) ∧
          widthList ds' = widthList ds ∧ leavesList ds' = leavesList ds + 1 ∧
          ∀ P a, entropyList X P a ds' ≤ entropyList X P a ds := by
      intro ds
      induction ds with
      | nil => intro _ h; simp [leavesList, widthList] at h
      | cons d ds ihd =>
        intro hsub hlt'
        have hd : d ∈ cs := hsub d (by simp)
        have hds : ∀ e ∈ ds, e ∈ cs := fun e he => hsub e (List.mem_cons_of_mem _ he)
        simp only [leavesList, widthList] at hlt'
        by_cases hdl : d.leaves < d.width
        · obtain ⟨d', hd'v, hd'w, hd'l, hd'e⟩ := ih d hd (hcs d hd) hdl
          refine ⟨d' :: ds, by simp, ?_, ?_, ?_, fun P a => ?_⟩
          · intro e he
            rcases List.mem_cons.1 he with rfl | he
            · exact hd'v
            · exact hcs e (hds e he)
          · simp only [widthList, hd'w]
          · simp only [leavesList, hd'l]
            omega
          · simp only [entropyList, hd'w]
            linarith [hd'e a]
        · have hle := (one_le_leaves_le_width d (hcs d hd)).2
          obtain ⟨ds', hl, hv, hw, hlv, he⟩ := ihd hds (by omega)
          refine ⟨d :: ds', by simp [hl], ?_, ?_, ?_, fun P a => ?_⟩
          · intro e he'
            rcases List.mem_cons.1 he' with rfl | he'
            · exact hcs _ hd
            · exact hv e he'
          · simp only [widthList, hw]
          · simp only [leavesList, hlv]
            omega
          · simp only [entropyList]
            linarith [he P (a + d.width)]
    obtain ⟨cs', hl, hv, hw, hlv, he⟩ := key cs (fun d hd => hd) hlt
    refine ⟨node cs', ?_, by simp only [width, hw], by simp only [leaves, hlv], fun a => ?_⟩
    · rw [valid_node]
      refine ⟨fun h => ?_, hv⟩
      rw [h, List.length_nil] at hl
      exact hne (List.eq_nil_of_length_eq_zero hl.symm)
    · simp only [entropy, hw]
      exact he _ a

/-! ### Binarization -/

private lemma entropyList_rebase (hX : ∀ i j, 0 ≤ X i j) {Q P : Finset (Fin n)} (hQP : Q ⊆ P) :
    ∀ (cs : List CodingTree) (a : ℕ), bins n a (a + widthList cs) ⊆ Q →
      entropyList X P a cs = entropyList X Q a cs -
        ((childBins n a cs).map (cut X)).sum / totalWeight X *
          Real.logb 2 (vol X Q / vol X P)
  | [], a, _ => by simp [entropyList, childBins]
  | c :: cs, a, h => by
    simp only [widthList] at h
    simp only [entropyList]
    rw [entropyList_rebase hX hQP cs (a + c.width) ((bins_subset (by omega) (by omega)).trans h),
      nodeEntropy_rebase hX ((bins_subset le_rfl (by omega)).trans h) hQP]
    simp only [childBins, List.map_cons, List.sum_cons]
    ring

private lemma cut_bins_le_sum_childBins (hX : ∀ i j, 0 ≤ X i j) :
    ∀ (cs : List CodingTree) (a : ℕ),
      cut X (bins n a (a + widthList cs)) ≤ ((childBins n a cs).map (cut X)).sum
  | [], a => by
    simp only [widthList, childBins, List.map_nil, List.sum_nil, add_zero]
    unfold cut
    exact le_of_eq (sum_eq_zero fun i hi => by rw [mem_bins] at hi; omega)
  | c :: cs, a => by
    simp only [widthList, childBins, List.map_cons, List.sum_cons]
    have h := cut_bins_le_sum_childBins hX cs (a + c.width)
    have e : a + (c.width + widthList cs) = a + c.width + widthList cs := by omega
    rw [e, ← bins_union (n := n) (a := a) (c := a + c.width) (b := a + c.width + widthList cs)
      (by omega) (by omega)]
    linarith [cut_union_le hX (bins_disjoint (n := n) a (a + c.width)
      (a + c.width + widthList cs))]

/-- **Entropy change under binarization (Lemma 3).** Let the entries of `X` be nonnegative, let
a node `v`, placed at `a`, have children `c₁ :: cs`, and let `u` be the bins of the children
`cs`, from `a + width c₁` to `a + width c₁ + widthList cs`. Let `v'` be the node with the two
children `c₁` and `node cs`. Then the entropy of `v` minus the entropy of `v'` equals
`(g(u) - ∑_{c ∈ cs} g(c)) / 2m * log₂ (V(u) / V(v))`, Eq. (4); here `g(c)` runs over the bins of
the children in `cs` (`childBins`).

Source: Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information", Genome Biology 22:45
(2021), Methods, Lemma 3 and Eq. (4). -/
theorem entropy_node_sub_entropy_binarized (hX : ∀ i j, 0 ≤ X i j) (a : ℕ) (c₁ : CodingTree)
    (cs : List CodingTree) :
    (node (c₁ :: cs)).entropy X a - (node [c₁, node cs]).entropy X a =
      (cut X (bins n (a + c₁.width) (a + c₁.width + widthList cs)) -
          ((childBins n (a + c₁.width) cs).map (cut X)).sum) / totalWeight X *
        Real.logb 2 (vol X (bins n (a + c₁.width) (a + c₁.width + widthList cs)) /
          vol X (bins n a (a + c₁.width + widthList cs))) := by
  have e : a + (c₁.width + widthList cs) = a + c₁.width + widthList cs := by omega
  rw [entropy_pair]
  simp only [entropy, entropyList, width, widthList, e]
  rw [entropyList_rebase hX (bins_subset (n := n) (by omega) le_rfl) cs (a + c₁.width)
    subset_rfl]
  simp only [nodeEntropy]
  ring

private lemma entropy_binarized_le (hX : ∀ i j, 0 ≤ X i j) (a : ℕ) (c₁ : CodingTree)
    (cs : List CodingTree) :
    (node [c₁, node cs]).entropy X a ≤ (node (c₁ :: cs)).entropy X a := by
  have h := entropy_node_sub_entropy_binarized hX a c₁ cs
  have h2 := prod_nonneg_aux (cut_bins_le_sum_childBins hX cs (a + c₁.width))
    (totalWeight_nonneg hX) (logb_vol_div_nonpos hX (bins_subset (n := n)
      (a := a) (a' := a + c₁.width) (b := a + c₁.width + widthList cs) (by omega) le_rfl))
  linarith

private lemma exists_binary_of_list (hX : ∀ i j, 0 ≤ X i j) :
    ∀ cs : List CodingTree, cs ≠ [] → (∀ c ∈ cs, c.Valid ∧ c.IsBinary) →
      ∃ T : CodingTree, T.Valid ∧ T.IsBinary ∧ T.width = widthList cs ∧
        T.leaves = leavesList cs ∧ ∀ a, T.entropy X a ≤ (node cs).entropy X a
  | [], h, _ => absurd rfl h
  | [c], _, hc => by
    refine ⟨c, (hc c (by simp)).1, (hc c (by simp)).2, by simp [widthList],
      by simp [leavesList], fun a => ?_⟩
    simp [entropy, entropyList, widthList, nodeEntropy_self]
  | c₁ :: c₂ :: cs, _, hc => by
    obtain ⟨T₂, hv, hb, hw, hl, he⟩ :=
      exists_binary_of_list hX (c₂ :: cs) (by simp) fun c h => hc c (List.mem_cons_of_mem _ h)
    have h₁ := hc c₁ (by simp)
    refine ⟨node [c₁, T₂], valid_pair.2 ⟨h₁.1, hv⟩, isBinary_pair.2 ⟨h₁.2, hb⟩, ?_, ?_,
      fun a => ?_⟩
    · rw [width_pair, hw]
      rfl
    · rw [leaves_pair, hl]
      rfl
    · calc (node [c₁, T₂]).entropy X a ≤ (node [c₁, node (c₂ :: cs)]).entropy X a := by
            rw [entropy_pair, entropy_pair, hw]
            simp only [width]
            linarith [he (a + c₁.width)]
        _ ≤ (node (c₁ :: c₂ :: cs)).entropy X a := entropy_binarized_le hX a c₁ (c₂ :: cs)

/-- **Every coding tree has a binary coding tree of no larger entropy (Lemma 3).** If the
entries of `X` are nonnegative and `T` is a valid coding tree, then some valid binary coding tree
`T'` has the same width and the same number of leaves as `T`, and
`T'.entropy X a ≤ T.entropy X a` for every position `a`.

Source: Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information", Genome Biology 22:45
(2021), Methods, Lemma 3 and its proof. -/
theorem exists_binary_le (hX : ∀ i j, 0 ≤ X i j) (T : CodingTree) (hT : T.Valid) :
    ∃ T' : CodingTree, T'.Valid ∧ T'.IsBinary ∧ T'.width = T.width ∧ T'.leaves = T.leaves ∧
      ∀ a, T'.entropy X a ≤ T.entropy X a := by
  induction T using tree_induction with
  | leaf w => exact ⟨leaf w, hT, trivial, rfl, rfl, fun _ => le_rfl⟩
  | node cs ih =>
    rw [valid_node] at hT
    obtain ⟨hne, hcs⟩ := hT
    have key : ∀ ds : List CodingTree, (∀ d ∈ ds, d ∈ cs) → ∃ ds' : List CodingTree,
        ds'.length = ds.length ∧ (∀ d ∈ ds', d.Valid ∧ d.IsBinary) ∧
        widthList ds' = widthList ds ∧ leavesList ds' = leavesList ds ∧
        ∀ P a, entropyList X P a ds' ≤ entropyList X P a ds := by
      intro ds
      induction ds with
      | nil => exact fun _ => ⟨[], rfl, by simp, rfl, rfl, fun _ _ => le_rfl⟩
      | cons d ds ihd =>
        intro hsub
        have hd : d ∈ cs := hsub d (by simp)
        obtain ⟨d', hv, hb, hw, hl, he⟩ := ih d hd (hcs d hd)
        obtain ⟨ds', hl', hv', hw', hll', he'⟩ :=
          ihd fun e hmem => hsub e (List.mem_cons_of_mem _ hmem)
        refine ⟨d' :: ds', by simp [hl'], ?_, by simp only [widthList, hw, hw'],
          by simp only [leavesList, hl, hll'], fun P a => ?_⟩
        · intro e hmem
          rcases List.mem_cons.1 hmem with rfl | hmem
          · exact ⟨hv, hb⟩
          · exact hv' e hmem
        · simp only [entropyList, hw]
          linarith [he a, he' P (a + d.width)]
    obtain ⟨cs', hl, hv, hw, hll, he⟩ := key cs fun d hd => hd
    have hne' : cs' ≠ [] := by
      intro h
      rw [h, List.length_nil] at hl
      exact hne (List.eq_nil_of_length_eq_zero hl.symm)
    obtain ⟨T, hTv, hTb, hTw, hTl, hTe⟩ := exists_binary_of_list hX cs' hne' hv
    refine ⟨T, hTv, hTb, by simp only [width, hTw, hw], by simp only [leaves, hTl, hll],
      fun a => ?_⟩
    calc T.entropy X a ≤ (node cs').entropy X a := hTe a
      _ ≤ (node cs).entropy X a := by
        simp only [entropy, hw]
        exact he _ a

/-! ### Optimal binary coding trees and the interval recurrence -/

private lemma minEntropy_eq_of_isOptimal {a : ℕ} {s : Set CodingTree} {T : CodingTree}
    (h : IsOptimal X a s T) : minEntropy X a s = T.entropy X a :=
  IsLeast.csInf_eq ⟨⟨T, h.1, rfl⟩, by rintro _ ⟨T', hT', rfl⟩; exact h.2 T' hT'⟩

private lemma minEntropy_le (hX : ∀ i j, 0 ≤ X i j) {a : ℕ} {s : Set CodingTree}
    {T : CodingTree} (h : T ∈ s) : minEntropy X a s ≤ T.entropy X a :=
  csInf_le ⟨0, by rintro _ ⟨T', _, rfl⟩; exact entropy_nonneg hX T' a⟩ ⟨T, h, rfl⟩

private lemma binary_node_cases {cs : List CodingTree} (hT : (node cs).Valid)
    (hb : (node cs).IsBinary) :
    ∃ l r, cs = [l, r] ∧ l.Valid ∧ r.Valid ∧ l.IsBinary ∧ r.IsBinary := by
  match cs, hT, hb with
  | [l, r], hT, hb =>
    exact ⟨l, r, rfl, (valid_pair.1 hT).1, (valid_pair.1 hT).2, (isBinary_pair.1 hb).1,
      (isBinary_pair.1 hb).2⟩
  | [], _, hb => exact absurd hb.1 (by simp)
  | [_], _, hb => exact absurd hb.1 (by simp)
  | _ :: _ :: _ :: _, _, hb => exact absurd hb.1 (by simp)

private lemma entropy_pair_eq {a c b : ℕ} {l r : CodingTree} (hl : l.width = c - a)
    (hr : r.width = b - c) (hac : a ≤ c) (hcb : c ≤ b) :
    (node [l, r]).entropy X a = nodeEntropy X (bins n a c) (bins n a b) + l.entropy X a +
      (nodeEntropy X (bins n c b) (bins n a b) + r.entropy X c) := by
  rw [entropy_pair, hl, hr]
  have e1 : a + (c - a) = c := by omega
  have e2 : c + (b - c) = b := by omega
  rw [e1, e2]

/-- **Optimal binary coding trees exist.** If `1 ≤ k ≤ b - a`, then some binary coding tree is
optimal, placed at `a`, among the binary coding
trees of width `b - a` with `k` leaves.

Source: Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information", Genome Biology 22:45
(2021), Methods, Eq. (5) and Theorem 1. -/
theorem exists_isOptimal_binaryTrees :
    ∀ k a b : ℕ, 1 ≤ k → k ≤ b - a → ∃ T, IsOptimal X a (binaryTrees (b - a) k) T := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro a b hk hkb
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · obtain rfl : k = 1 := by omega
    refine ⟨leaf (b - a), ⟨⟨by simp only [Valid]; omega, rfl, rfl⟩, trivial⟩, ?_⟩
    rintro T' ⟨⟨hv, hw, hl⟩, hb⟩
    cases T' with
    | leaf w => simp only [width] at hw; subst hw; exact le_rfl
    | node cs =>
      obtain ⟨l, r, rfl, hlv, hrv, -, -⟩ := binary_node_cases hv hb
      have := (one_le_leaves_le_width l hlv).1
      have := (one_le_leaves_le_width r hrv).1
      rw [leaves_pair] at hl
      omega
  · classical
    have : Nonempty CodingTree := ⟨leaf 1⟩
    set cand : Finset (ℕ × ℕ) := ((Ioo a b) ×ˢ (Ico 1 k)).filter
      (fun p => p.2 ≤ p.1 - a ∧ k - p.2 ≤ b - p.1) with hcand
    have hl : ∀ p ∈ cand, ∃ T, IsOptimal X a (binaryTrees (p.1 - a) p.2) T := by
      intro p hp
      simp only [hcand, mem_filter, mem_product, mem_Ioo, mem_Ico] at hp
      exact ih p.2 hp.1.2.2 a p.1 hp.1.2.1 hp.2.1
    have hr : ∀ p ∈ cand, ∃ T, IsOptimal X p.1 (binaryTrees (b - p.1) (k - p.2)) T := by
      intro p hp
      simp only [hcand, mem_filter, mem_product, mem_Ioo, mem_Ico] at hp
      exact ih (k - p.2) (by omega) p.1 b (by omega) hp.2.2
    choose! L hL using hl
    choose! Rt hR using hr
    have hne : cand.Nonempty := ⟨(a + 1, 1), by
      simp only [hcand, mem_filter, mem_product, mem_Ioo, mem_Ico]; omega⟩
    obtain ⟨p, hp, hmin⟩ :=
      cand.exists_min_image (fun q => (node [L q, Rt q]).entropy X a) hne
    obtain ⟨⟨⟨hLv, hLw, hLl⟩, hLb⟩, -⟩ := hL p hp
    obtain ⟨⟨⟨hRv, hRw, hRl⟩, hRb⟩, -⟩ := hR p hp
    have hp' := hp
    simp only [hcand, mem_filter, mem_product, mem_Ioo, mem_Ico] at hp'
    obtain ⟨⟨⟨hp1, hp2⟩, hp3, hp4⟩, hp5, hp6⟩ := hp'
    refine ⟨node [L p, Rt p], ⟨⟨valid_pair.2 ⟨hLv, hRv⟩, by rw [width_pair, hLw, hRw]; omega,
      by rw [leaves_pair, hLl, hRl]; omega⟩, isBinary_pair.2 ⟨hLb, hRb⟩⟩, ?_⟩
    rintro T' ⟨⟨hv, hw, hlv⟩, hb⟩
    cases T' with
    | leaf w => simp only [leaves] at hlv; omega
    | node cs =>
      obtain ⟨l, r, rfl, hlv', hrv', hlb, hrb⟩ := binary_node_cases hv hb
      rw [width_pair] at hw
      rw [leaves_pair] at hlv
      have h1 := one_le_leaves_le_width l hlv'
      have h2 := one_le_leaves_le_width r hrv'
      have hq : (a + l.width, l.leaves) ∈ cand := by
        simp only [hcand, mem_filter, mem_product, mem_Ioo, mem_Ico]; omega
      obtain ⟨⟨⟨-, hLw', -⟩, -⟩, hLopt'⟩ := hL _ hq
      obtain ⟨⟨⟨-, hRw', -⟩, -⟩, hRopt'⟩ := hR _ hq
      dsimp only at hLw' hRw' hLopt' hRopt'
      have i1 := hLopt' l ⟨⟨hlv', by omega, rfl⟩, hlb⟩
      have i2 := hRopt' r ⟨⟨hrv', by omega, by omega⟩, hrb⟩
      have key : (node [L (a + l.width, l.leaves), Rt (a + l.width, l.leaves)]).entropy X a ≤
          (node [l, r]).entropy X a := by
        rw [entropy_pair_eq hLw' hRw' (by omega) (by omega),
          entropy_pair_eq (by omega : l.width = a + l.width - a)
            (by omega : r.width = b - (a + l.width)) (by omega) (by omega)]
        linarith
      exact (hmin _ hq).trans key

/-- **Interval recurrence for optimal binary coding trees (Eq. (5)).** Let the entries of `X` be
nonnegative and `2 ≤ k ≤ b - a`, and write `S(a, b, k)` for
`minEntropy X a (binaryTrees (b - a) k)`, the minimum entropy of a binary coding tree of the
bins `a ≤ i < b` with `k` leaves. Then `S(a, b, k)` is the least value of
`S(a, c, k₁) + S(c, b, k - k₁) + H_l + H_r` over the splits with `a < c < b`, `1 ≤ k₁ < k`,
`k₁ ≤ c - a` and `k - k₁ ≤ b - c`, where `H_l = nodeEntropy X (bins n a c) (bins n a b)` and
`H_r = nodeEntropy X (bins n c b) (bins n a b)` are the entropies of the two children of the
root.

Source: Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information", Genome Biology 22:45
(2021), Methods, Eq. (5) and Theorem 1. -/
theorem isLeast_minEntropy_binaryTrees (hX : ∀ i j, 0 ≤ X i j) {a b k : ℕ} (hk : 2 ≤ k)
    (hkb : k ≤ b - a) :
    IsLeast {v | ∃ c k₁, a < c ∧ c < b ∧ 1 ≤ k₁ ∧ k₁ < k ∧ k₁ ≤ c - a ∧ k - k₁ ≤ b - c ∧
        v = minEntropy X a (binaryTrees (c - a) k₁) +
          minEntropy X c (binaryTrees (b - c) (k - k₁)) +
          nodeEntropy X (bins n a c) (bins n a b) + nodeEntropy X (bins n c b) (bins n a b)}
      (minEntropy X a (binaryTrees (b - a) k)) := by
  have lower : ∀ c k₁, a < c → c < b → 1 ≤ k₁ → k₁ < k → k₁ ≤ c - a → k - k₁ ≤ b - c →
      minEntropy X a (binaryTrees (b - a) k) ≤ minEntropy X a (binaryTrees (c - a) k₁) +
        minEntropy X c (binaryTrees (b - c) (k - k₁)) +
        nodeEntropy X (bins n a c) (bins n a b) + nodeEntropy X (bins n c b) (bins n a b) := by
    intro c k₁ h1 h2 h3 h4 h5 h6
    obtain ⟨l, hl⟩ := exists_isOptimal_binaryTrees k₁ a c h3 h5
    obtain ⟨r, hr⟩ := exists_isOptimal_binaryTrees (k - k₁) c b (by omega) h6
    have hlw := hl.1.1.2.1
    have hrw := hr.1.1.2.1
    have hmem : node [l, r] ∈ binaryTrees (b - a) k :=
      ⟨⟨valid_pair.2 ⟨hl.1.1.1, hr.1.1.1⟩, by rw [width_pair, hlw, hrw]; omega,
        by rw [leaves_pair, hl.1.1.2.2, hr.1.1.2.2]; omega⟩, isBinary_pair.2 ⟨hl.1.2, hr.1.2⟩⟩
    rw [minEntropy_eq_of_isOptimal hl, minEntropy_eq_of_isOptimal hr]
    calc _ ≤ (node [l, r]).entropy X a := minEntropy_le hX hmem
      _ = _ := by rw [entropy_pair_eq hlw hrw h1.le h2.le]; ring
  refine ⟨?_, ?_⟩
  · obtain ⟨T, hT⟩ := exists_isOptimal_binaryTrees k a b (by omega) hkb
    have hE := minEntropy_eq_of_isOptimal hT
    obtain ⟨⟨⟨hv, hw, hlv⟩, hb⟩, -⟩ := hT
    cases T with
    | leaf w => simp only [leaves] at hlv; omega
    | node cs =>
      obtain ⟨l, r, rfl, hlv', hrv', hlb, hrb⟩ := binary_node_cases hv hb
      rw [width_pair] at hw
      rw [leaves_pair] at hlv
      have h1 := one_le_leaves_le_width l hlv'
      have h2 := one_le_leaves_le_width r hrv'
      refine ⟨a + l.width, l.leaves, by omega, by omega, by omega, by omega, by omega, by omega,
        le_antisymm (lower (a + l.width) l.leaves (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega))
          ?_⟩
      rw [hE, entropy_pair_eq (c := a + l.width) (b := b) (by omega : l.width = a + l.width - a)
        (by omega : r.width = b - (a + l.width)) (by omega) (by omega)]
      have hlm : l ∈ binaryTrees (a + l.width - a) l.leaves := ⟨⟨hlv', by omega, rfl⟩, hlb⟩
      have hrm : r ∈ binaryTrees (b - (a + l.width)) (k - l.leaves) :=
        ⟨⟨hrv', by omega, by omega⟩, hrb⟩
      have i1 := minEntropy_le hX (a := a) hlm
      have i2 := minEntropy_le hX (a := a + l.width) hrm
      linarith
  · rintro v ⟨c, k₁, h1, h2, h3, h4, h5, h6, rfl⟩
    exact lower c k₁ h1 h2 h3 h4 h5 h6

/-- **A binary coding tree is optimal among all coding trees with `k` leaves (Lemma 3).** If
the entries of `X` are nonnegative and `1 ≤ k ≤ b - a`, then some binary coding tree is optimal,
placed at `a`, among all coding trees of width `b - a` with `k` leaves.

Source: Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information", Genome Biology 22:45
(2021), Methods, Lemma 3. -/
theorem exists_binary_isOptimal_codingTrees (hX : ∀ i j, 0 ≤ X i j) {a b k : ℕ} (hk : 1 ≤ k)
    (hkb : k ≤ b - a) : ∃ T, T.IsBinary ∧ IsOptimal X a (codingTrees (b - a) k) T := by
  obtain ⟨T, ⟨hT, hb⟩, hopt⟩ := exists_isOptimal_binaryTrees k a b hk hkb
  refine ⟨T, hb, hT, fun T' hT' => ?_⟩
  obtain ⟨T'', hv, hb', hw, hl, he⟩ := exists_binary_le hX T' hT'.1
  exact (hopt T'' ⟨⟨hv, hw.trans hT'.2.1, hl.trans hT'.2.2⟩, hb'⟩).trans (he a)

/-- **Binary and general minima agree.** If the entries of `X` are nonnegative and
`1 ≤ k ≤ b - a`, then the minimum entropy over coding trees of width `b - a` with `k` leaves,
placed at `a`, equals the minimum over binary such trees.

Source: Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information", Genome Biology 22:45
(2021), Methods, Lemma 3 and Eq. (5). -/
theorem minEntropy_codingTrees_eq (hX : ∀ i j, 0 ≤ X i j) {a b k : ℕ} (hk : 1 ≤ k)
    (hkb : k ≤ b - a) :
    minEntropy X a (codingTrees (b - a) k) = minEntropy X a (binaryTrees (b - a) k) := by
  obtain ⟨T, hb, hT⟩ := exists_binary_isOptimal_codingTrees hX hk hkb
  rw [minEntropy_eq_of_isOptimal hT,
    minEntropy_eq_of_isOptimal (⟨⟨hT.1, hb⟩, fun T' hT' => hT.2 T' hT'.1⟩ :
      IsOptimal X a (binaryTrees (b - a) k) T)]

/-- **A binary coding tree has minimum structural entropy (Lemma 3).** If the entries of `X` are
nonnegative and `a < b`, then some binary coding tree is optimal, placed at `a`, among all valid
coding trees of width `b - a`, whatever their number of leaves.

Source: Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information", Genome Biology 22:45
(2021), Methods, Lemma 3. -/
theorem exists_binary_isOptimal_allTrees (hX : ∀ i j, 0 ≤ X i j) {a b : ℕ} (hab : a < b) :
    ∃ T, T.IsBinary ∧ IsOptimal X a {T | T.Valid ∧ T.width = b - a} T := by
  have : Nonempty CodingTree := ⟨leaf 1⟩
  have h : ∀ k ∈ Icc 1 (b - a), ∃ T, T.IsBinary ∧ IsOptimal X a (codingTrees (b - a) k) T :=
    fun k hk => exists_binary_isOptimal_codingTrees hX (mem_Icc.1 hk).1 (mem_Icc.1 hk).2
  choose! T hT using h
  obtain ⟨k, hk, hmin⟩ := (Icc 1 (b - a)).exists_min_image (fun k => (T k).entropy X a)
    ⟨1, mem_Icc.2 ⟨le_rfl, by omega⟩⟩
  refine ⟨T k, (hT k hk).1, ⟨(hT k hk).2.1.1, (hT k hk).2.1.2.1⟩, fun T' hT' => ?_⟩
  obtain ⟨hv, hw⟩ := hT'
  have hk' : T'.leaves ∈ Icc 1 (b - a) := by
    have := one_le_leaves_le_width T' hv
    rw [mem_Icc]
    omega
  exact (hmin _ hk').trans ((hT _ hk').2.2 T' ⟨hv, hw, rfl⟩)

/-- **More leaves never raise the minimum entropy (Lemma 2).** If the entries of `X` are
nonnegative, `1 ≤ k` and `k + 1 ≤ b - a`, then the minimum entropy, placed at `a`, over coding
trees of width `b - a` with `k + 1` leaves is at most the minimum over those with `k` leaves.

Source: Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information", Genome Biology 22:45
(2021), Methods, Lemma 2. -/
theorem minEntropy_codingTrees_succ_le (hX : ∀ i j, 0 ≤ X i j) {a b k : ℕ} (hk : 1 ≤ k)
    (hkb : k + 1 ≤ b - a) :
    minEntropy X a (codingTrees (b - a) (k + 1)) ≤ minEntropy X a (codingTrees (b - a) k) := by
  obtain ⟨T, -, hT⟩ := exists_binary_isOptimal_codingTrees hX (a := a) hk (by omega : k ≤ b - a)
  have hE := minEntropy_eq_of_isOptimal hT
  obtain ⟨hv, hw, hl⟩ := hT.1
  obtain ⟨T', hv', hw', hl', he⟩ := exists_refinement hX T hv (by omega)
  rw [hE]
  have hm : T' ∈ codingTrees (b - a) (k + 1) := ⟨hv', hw'.trans hw, by rw [hl', hl]⟩
  exact (minEntropy_le hX hm).trans (he a)

/-- **Optimal trees from optimal subtrees at a minimizing split.** Let the entries of `X` be
nonnegative, let `l` be optimal, placed at `a`, among binary coding trees of width `c - a` with
`k₁` leaves, let `r` be optimal, placed at `c`, among binary coding trees of width `b - c` with
`k - k₁` leaves, and let the split `(c, k₁)` attain the recurrence of
`isLeast_minEntropy_binaryTrees`, that is
`S(a, c, k₁) + S(c, b, k - k₁) + H_l + H_r = S(a, b, k)`, with
`S(a', b', k') = minEntropy X a' (binaryTrees (b' - a') k')`,
`H_l = nodeEntropy X (bins n a c) (bins n a b)` and
`H_r = nodeEntropy X (bins n c b) (bins n a b)`. Then the node with children `l` and `r` is
optimal, placed at `a`, among all coding trees of width `b - a` with `k` leaves.

Source: Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information", Genome Biology 22:45
(2021), Methods, Eq. (5) and Theorem 1. -/
theorem isOptimal_node (hX : ∀ i j, 0 ≤ X i j) {a c b k k₁ : ℕ} {l r : CodingTree}
    (hl : IsOptimal X a (binaryTrees (c - a) k₁) l)
    (hr : IsOptimal X c (binaryTrees (b - c) (k - k₁)) r)
    (hmin : minEntropy X a (binaryTrees (c - a) k₁) +
        minEntropy X c (binaryTrees (b - c) (k - k₁)) +
        nodeEntropy X (bins n a c) (bins n a b) + nodeEntropy X (bins n c b) (bins n a b) =
      minEntropy X a (binaryTrees (b - a) k)) :
    IsOptimal X a (codingTrees (b - a) k) (node [l, r]) := by
  have h1 := one_le_leaves_le_width l hl.1.1.1
  have h2 := one_le_leaves_le_width r hr.1.1.1
  have hlw := hl.1.1.2.1
  have hll := hl.1.1.2.2
  have hrw := hr.1.1.2.1
  have hrl := hr.1.1.2.2
  have hac : a < c := by omega
  have hcb : c < b := by omega
  have hmem : node [l, r] ∈ codingTrees (b - a) k :=
    ⟨valid_pair.2 ⟨hl.1.1.1, hr.1.1.1⟩, by rw [width_pair]; omega, by rw [leaves_pair]; omega⟩
  refine ⟨hmem, fun T' hT' => ?_⟩
  have hE : (node [l, r]).entropy X a = minEntropy X a (codingTrees (b - a) k) := by
    rw [minEntropy_codingTrees_eq hX (by omega) (by omega), ← hmin,
      minEntropy_eq_of_isOptimal hl, minEntropy_eq_of_isOptimal hr,
      entropy_pair_eq hlw hrw hac.le hcb.le]
    ring
  rw [hE]
  exact minEntropy_le hX hT'

/-! ### Coding trees of bounded height -/

private theorem entropy_of_leaves_eq_one (T : CodingTree) (hT : T.Valid) (h1 : T.leaves = 1)
    (a : ℕ) : T.entropy X a = (leaf T.width).entropy X a := by
  induction T using tree_induction generalizing a with
  | leaf w => rfl
  | node cs ih =>
    rw [valid_node] at hT
    obtain ⟨hne, hcs⟩ := hT
    simp only [leaves] at h1
    match cs, hne, hcs, h1, ih with
    | [], hne, _, _, _ => exact absurd rfl hne
    | [c], _, hcs, h1, ih =>
      have hc := hcs c (by simp)
      simp only [leavesList, add_zero] at h1
      have := ih c (by simp) hc h1 a
      have e : (node [c]).entropy X a = c.entropy X a := by
        simp only [entropy, entropyList, widthList, add_zero, nodeEntropy_self, zero_add]
      rw [e, this]
      simp only [width, widthList, add_zero]
    | c₁ :: c₂ :: cs, _, hcs, h1, _ =>
      have := (one_le_leaves_le_width c₁ (hcs c₁ (by simp))).1
      have := (one_le_leaves_le_width c₂ (hcs c₂ (by simp))).1
      simp only [leavesList] at h1
      omega

private lemma entropyList_nonneg (hX : ∀ i j, 0 ≤ X i j) :
    ∀ (cs : List CodingTree) (P : Finset (Fin n)) (a : ℕ), bins n a (a + widthList cs) ⊆ P →
      0 ≤ entropyList X P a cs
  | [], _, _, _ => by simp [entropyList]
  | c :: cs, P, a, hP => by
    simp only [widthList] at hP
    simp only [entropyList]
    have h1 : 0 ≤ nodeEntropy X (bins n a (a + c.width)) P :=
      nodeEntropy_nonneg hX ((bins_subset le_rfl (by omega)).trans hP)
    have h2 := entropy_nonneg hX c a
    have h3 := entropyList_nonneg hX cs P (a + c.width)
      ((bins_subset (by omega) (by omega)).trans hP)
    linarith

private lemma minForestEntropy_eq {P : Finset (Fin n)} {a : ℕ} {s : Set (List CodingTree)}
    {cs : List CodingTree} (hcs : cs ∈ s)
    (h : ∀ cs' ∈ s, entropyList X P a cs ≤ entropyList X P a cs') :
    minForestEntropy X P a s = entropyList X P a cs :=
  IsLeast.csInf_eq ⟨⟨cs, hcs, rfl⟩, by rintro _ ⟨cs', hcs', rfl⟩; exact h cs' hcs'⟩

private lemma minForestEntropy_le (hX : ∀ i j, 0 ≤ X i j) {P : Finset (Fin n)} {a w k h : ℕ}
    (hP : bins n a (a + w) ⊆ P) {cs : List CodingTree} (hcs : cs ∈ heightForests w k h) :
    minForestEntropy X P a (heightForests w k h) ≤ entropyList X P a cs :=
  csInf_le ⟨0, by
    rintro _ ⟨cs', hcs', rfl⟩
    exact entropyList_nonneg hX cs' P a (by rw [hcs'.2.1]; exact hP)⟩ ⟨cs, hcs, rfl⟩

private lemma eq_nil_of_widthList_eq_zero :
    ∀ cs : List CodingTree, ValidList cs → widthList cs = 0 → cs = []
  | [], _, _ => rfl
  | c :: cs, hv, hw => by
    have := one_le_leaves_le_width c ((validList_iff _).1 hv c (by simp))
    simp only [widthList] at hw
    omega

private lemma heightTrees_succ_iff {w k h : ℕ} (hk : 2 ≤ k) {T : CodingTree} :
    T ∈ heightTrees w k (h + 1) ↔ ∃ cs, cs ∈ heightForests w k h ∧ T = node cs := by
  constructor
  · rintro ⟨⟨hv, hw, hl⟩, hh⟩
    cases T with
    | leaf v => simp only [leaves] at hl; omega
    | node cs =>
      rw [valid_node] at hv
      simp only [width] at hw
      simp only [leaves] at hl
      simp only [height] at hh
      exact ⟨cs, ⟨(validList_iff cs).2 hv.2, hw, hl, (heightList_le_iff h cs).1 (by omega)⟩, rfl⟩
  · rintro ⟨cs, ⟨hv, hw, hl, hh⟩, rfl⟩
    have hne : cs ≠ [] := by
      rintro rfl
      simp only [leavesList] at hl
      omega
    refine ⟨⟨valid_node.2 ⟨hne, (validList_iff cs).1 hv⟩, by simp only [width, hw],
      by simp only [leaves, hl]⟩, ?_⟩
    have := (heightList_le_iff h cs).2 hh
    simp only [height]
    omega

private theorem exists_opt_forest {h : ℕ}
    (htree : ∀ a w k, (heightTrees w k h).Nonempty →
      ∃ T, IsOptimal X a (heightTrees w k h) T) :
    ∀ w (P : Finset (Fin n)) a k, bins n a (a + w) ⊆ P → (heightForests w k h).Nonempty →
      ∃ cs ∈ heightForests w k h, ∀ cs' ∈ heightForests w k h,
        entropyList X P a cs ≤ entropyList X P a cs' := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
  intro P a k hP ⟨cs₀, hcs₀⟩
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · refine ⟨cs₀, hcs₀, fun cs' hcs' => ?_⟩
    rw [eq_nil_of_widthList_eq_zero cs₀ hcs₀.1 hcs₀.2.1,
      eq_nil_of_widthList_eq_zero cs' hcs'.1 hcs'.2.1]
  · classical
    have : Nonempty CodingTree := ⟨leaf 1⟩
    set cand : Finset (ℕ × ℕ) := ((Icc 1 w) ×ˢ (Icc 1 k)).filter
      (fun q => (heightTrees q.1 q.2 h).Nonempty ∧
        (heightForests (w - q.1) (k - q.2) h).Nonempty) with hcand
    have hT : ∀ q ∈ cand, ∃ T, IsOptimal X a (heightTrees q.1 q.2 h) T := fun q hq =>
      htree a q.1 q.2 (mem_filter.1 hq).2.1
    have hF : ∀ q ∈ cand, ∃ cs ∈ heightForests (w - q.1) (k - q.2) h,
        ∀ cs' ∈ heightForests (w - q.1) (k - q.2) h,
          entropyList X P (a + q.1) cs ≤ entropyList X P (a + q.1) cs' := by
      intro q hq
      have hq' := mem_filter.1 hq
      simp only [mem_product, mem_Icc] at hq'
      obtain ⟨⟨⟨hq1, hq2⟩, -, -⟩, -, hq6⟩ := hq'
      exact ih (w - q.1) (by omega) P (a + q.1) (k - q.2)
        ((bins_subset (by omega) (by omega)).trans hP) hq6
    choose! T hT using hT
    choose! F hF hFopt using hF
    have hcand_of : ∀ c rest, c :: rest ∈ heightForests w k h →
        (c.width, c.leaves) ∈ cand ∧ c ∈ heightTrees c.width c.leaves h ∧
          rest ∈ heightForests (w - c.width) (k - c.leaves) h := by
      intro c rest ⟨hv, hw', hl, hh⟩
      have hv' := (validList_iff _).1 hv
      have hc := one_le_leaves_le_width c (hv' c (by simp))
      simp only [widthList, leavesList] at hw' hl
      have hcT : c ∈ heightTrees c.width c.leaves h :=
        ⟨⟨hv' c (by simp), rfl, rfl⟩, hh c (by simp)⟩
      have hrF : rest ∈ heightForests (w - c.width) (k - c.leaves) h :=
        ⟨(validList_iff _).2 fun d hd => hv' d (List.mem_cons_of_mem _ hd), by omega, by omega,
          fun d hd => hh d (List.mem_cons_of_mem _ hd)⟩
      refine ⟨?_, hcT, hrF⟩
      simp only [hcand, mem_filter, mem_product, mem_Icc]
      exact ⟨⟨⟨hc.1.trans hc.2, by omega⟩, hc.1, by omega⟩, ⟨c, hcT⟩, ⟨rest, hrF⟩⟩
    have cons_of : ∀ cs ∈ heightForests w k h, ∃ c rest, cs = c :: rest := by
      intro cs hcs
      cases cs with
      | nil => exact absurd hcs.2.1 (by simp only [widthList]; omega)
      | cons c rest => exact ⟨c, rest, rfl⟩
    obtain ⟨c₀, rest₀, rfl⟩ := cons_of cs₀ hcs₀
    have hne : cand.Nonempty := ⟨_, (hcand_of c₀ rest₀ hcs₀).1⟩
    obtain ⟨q, hq, hmin⟩ :=
      cand.exists_min_image (fun q => entropyList X P a (T q :: F q)) hne
    have hq' := mem_filter.1 hq
    simp only [mem_product, mem_Icc] at hq'
    obtain ⟨⟨⟨hq1, hq2⟩, hq3, hq4⟩, -, -⟩ := hq'
    obtain ⟨⟨⟨hTv, hTw, hTl⟩, hTh⟩, -⟩ := hT q hq
    obtain ⟨hFv, hFw, hFl, hFh⟩ := hF q hq
    refine ⟨T q :: F q, ⟨?_, ?_, ?_, ?_⟩, fun cs' hcs' => ?_⟩
    · exact (validList_iff _).2 fun d hd => by
        rcases List.mem_cons.1 hd with rfl | hd
        · exact hTv
        · exact (validList_iff _).1 hFv d hd
    · simp only [widthList, hTw, hFw]
      omega
    · simp only [leavesList, hTl, hFl]
      omega
    · intro d hd
      rcases List.mem_cons.1 hd with rfl | hd
      · exact hTh
      · exact hFh d hd
    · obtain ⟨c, rest, rfl⟩ := cons_of cs' hcs'
      obtain ⟨hq2, hcT, hrF⟩ := hcand_of c rest hcs'
      refine (hmin _ hq2).trans ?_
      obtain ⟨⟨⟨-, hTw2, -⟩, -⟩, hTopt2⟩ := hT _ hq2
      have i1 := hTopt2 c hcT
      have i2 := hFopt _ hq2 rest hrF
      dsimp only at hTw2 i1 i2 ⊢
      simp only [entropyList, hTw2]
      linarith

private theorem exists_opt_tree :
    ∀ h a w k, (heightTrees w k h).Nonempty → ∃ T, IsOptimal X a (heightTrees w k h) T := by
  intro h
  induction h with
  | zero =>
    intro a w k ⟨T, hT⟩
    refine ⟨T, hT, fun T' hT' => ?_⟩
    have e : ∀ S, S ∈ heightTrees w k 0 → S = leaf w := by
      rintro S ⟨⟨-, hw, -⟩, hh⟩
      cases S with
      | leaf v => simp only [width] at hw; rw [hw]
      | node cs => simp only [height] at hh; omega
    rw [e T hT, e T' hT']
  | succ h ih =>
    intro a w k ⟨T, hT⟩
    rcases Nat.lt_or_ge k 2 with hk | hk
    · have hTl := one_le_leaves_le_width T hT.1.1
      have hk1 : k = 1 := by have := hT.1.2.2; omega
      subst hk1
      have hw1 : 1 ≤ w := by have := hT.1.2.1; omega
      refine ⟨leaf w, ⟨⟨by simp only [Valid]; omega, rfl, rfl⟩, by simp only [height]; omega⟩,
        fun T' hT' => ?_⟩
      rw [entropy_of_leaves_eq_one T' hT'.1.1 hT'.1.2.2 a, hT'.1.2.1]
    · obtain ⟨cs₀, hcs₀, -⟩ := (heightTrees_succ_iff hk).1 hT
      obtain ⟨cs, hcs, hopt⟩ :=
        exists_opt_forest (h := h) ih w (bins n a (a + w)) a k subset_rfl ⟨cs₀, hcs₀⟩
      refine ⟨node cs, (heightTrees_succ_iff hk).2 ⟨cs, hcs, rfl⟩, fun T' hT' => ?_⟩
      obtain ⟨cs', hcs', rfl⟩ := (heightTrees_succ_iff hk).1 hT'
      simp only [entropy, hcs.2.1, hcs'.2.1]
      exact hopt cs' hcs'

/-- **Optimal coding trees of bounded height exist.** If some coding tree of width `b - a` with
`k` leaves has height at most `h`, then some such tree is
optimal, placed at `a`, among them.

Source: Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information", Genome Biology 22:45
(2021), Methods, Eq. (6) and Theorem 2. -/
theorem exists_isOptimal_heightTrees {a b k h : ℕ}
    (hne : (heightTrees (b - a) k h).Nonempty) :
    ∃ T, IsOptimal X a (heightTrees (b - a) k h) T :=
  exists_opt_tree h a (b - a) k hne

/-- **One-leaf trees of bounded height.** If `a < b`, then for every height bound `h` the
minimum entropy, placed at `a`, over coding trees of width `b - a` with one leaf and height at
most `h` is the entropy of the single leaf coding the bins `a ≤ i < b`.

Source: Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information", Genome Biology 22:45
(2021), Methods, Eq. (6). -/
theorem minEntropy_heightTrees_one {a b h : ℕ} (hab : a < b) :
    minEntropy X a (heightTrees (b - a) 1 h) = (leaf (b - a)).entropy X a := by
  apply minEntropy_eq_of_isOptimal
  refine ⟨⟨⟨by simp only [Valid]; omega, rfl, rfl⟩, by simp only [height]; omega⟩,
    fun T' hT' => ?_⟩
  rw [entropy_of_leaves_eq_one T' hT'.1.1 hT'.1.2.2 a, hT'.1.2.1]

/-- **Trees of bounded height with at least two leaves.** If `2 ≤ k`, then the minimum entropy,
placed at `a`, over coding trees of width `b - a` with `k` leaves and height at most `h + 1`
equals the minimum of `entropyList X (bins n a b) a cs` over the lists `cs` of children of width
`b - a` with `k` leaves in total and heights at most `h`.

Source: Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information", Genome Biology 22:45
(2021), Methods, Eq. (6). -/
theorem minEntropy_heightTrees_succ {a b k h : ℕ} (hk : 2 ≤ k) :
    minEntropy X a (heightTrees (b - a) k (h + 1)) =
      minForestEntropy X (bins n a b) a (heightForests (b - a) k h) := by
  unfold minEntropy minForestEntropy
  congr 1
  ext v
  constructor
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨cs, hcs, rfl⟩ := (heightTrees_succ_iff hk).1 hT
    have := one_le_leaves_le_width (node cs) hT.1.1
    simp only [leaves, width] at this
    refine ⟨cs, hcs, ?_⟩
    simp only [entropy, hcs.2.1, show a + (b - a) = b by have := hcs.2.1; omega]
  · rintro ⟨cs, hcs, rfl⟩
    have hT := (heightTrees_succ_iff hk).2 ⟨cs, hcs, rfl⟩
    have := one_le_leaves_le_width (node cs) hT.1.1
    simp only [leaves, width] at this
    refine ⟨node cs, hT, ?_⟩
    simp only [entropy, hcs.2.1, show a + (b - a) = b by have := hcs.2.1; omega]

/-- **Interval recurrence for children of bounded height (Eq. (6)).** Let the entries of `X` be
nonnegative, `a < b`, `bins n a b ⊆ P`, and let some list of children of width `b - a` with `k`
leaves in total and heights at most `h` exist. Write `G(c, k₁)` for
`minEntropy X a (heightTrees (c - a) k₁ h)` and `F(c, k')` for
`minForestEntropy X P c (heightForests (b - c) k' h)`. Then
`minForestEntropy X P a (heightForests (b - a) k h)` is the least value of
`nodeEntropy X (bins n a c) P + G(c, k₁) + F(c, k - k₁)` over the first children coding
`a ≤ i < c` with `k₁` leaves, where `a < c ≤ b`, `1 ≤ k₁ ≤ k`, and coding trees and child lists
with these parameters exist; `c = b` is the case of a single child.

Source: Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information", Genome Biology 22:45
(2021), Methods, Eq. (6) and Theorem 2. -/
theorem isLeast_minForestEntropy (hX : ∀ i j, 0 ≤ X i j) {P : Finset (Fin n)} {a b k h : ℕ}
    (hab : a < b) (hP : bins n a b ⊆ P) (hne : (heightForests (b - a) k h).Nonempty) :
    IsLeast {v | ∃ c k₁, a < c ∧ c ≤ b ∧ 1 ≤ k₁ ∧ k₁ ≤ k ∧
        (heightTrees (c - a) k₁ h).Nonempty ∧ (heightForests (b - c) (k - k₁) h).Nonempty ∧
        v = nodeEntropy X (bins n a c) P + minEntropy X a (heightTrees (c - a) k₁ h) +
          minForestEntropy X P c (heightForests (b - c) (k - k₁) h)}
      (minForestEntropy X P a (heightForests (b - a) k h)) := by
  have hPw : bins n a (a + (b - a)) ⊆ P := by rw [show a + (b - a) = b by omega]; exact hP
  have htree := exists_opt_tree (X := X) h
  have hforest := exists_opt_forest (h := h) (fun a w k hne => htree a w k hne)
  have lower : ∀ c k₁, a < c → c ≤ b → (heightTrees (c - a) k₁ h).Nonempty →
      (heightForests (b - c) (k - k₁) h).Nonempty → k₁ ≤ k →
      minForestEntropy X P a (heightForests (b - a) k h) ≤ nodeEntropy X (bins n a c) P +
        minEntropy X a (heightTrees (c - a) k₁ h) +
        minForestEntropy X P c (heightForests (b - c) (k - k₁) h) := by
    intro c k₁ h1 h2 hT hF hk₁
    obtain ⟨T, hTo⟩ := htree a (c - a) k₁ hT
    obtain ⟨F, hFm, hFo⟩ := hforest (b - c) P c (k - k₁)
      (by rw [show c + (b - c) = b by omega]; exact (bins_subset (by omega) le_rfl).trans hP) hF
    rw [minEntropy_eq_of_isOptimal hTo, minForestEntropy_eq hFm hFo]
    obtain ⟨⟨⟨hTv, hTw, hTl⟩, hTh⟩, -⟩ := hTo
    obtain ⟨hFv, hFw, hFl, hFh⟩ := hFm
    have hmem : T :: F ∈ heightForests (b - a) k h := by
      refine ⟨(validList_iff _).2 fun d hd => ?_, by simp only [widthList, hTw, hFw]; omega,
        by simp only [leavesList, hTl, hFl]; omega, fun d hd => ?_⟩
      · rcases List.mem_cons.1 hd with rfl | hd
        · exact hTv
        · exact (validList_iff _).1 hFv d hd
      · rcases List.mem_cons.1 hd with rfl | hd
        · exact hTh
        · exact hFh d hd
    refine (minForestEntropy_le hX hPw hmem).trans (le_of_eq ?_)
    simp only [entropyList, hTw, show a + (c - a) = c by omega]
  refine ⟨?_, ?_⟩
  · obtain ⟨cs, hcs, hopt⟩ := hforest (b - a) P a k hPw hne
    have hE := minForestEntropy_eq hcs hopt
    obtain ⟨c, rest, rfl⟩ : ∃ c rest, cs = c :: rest := by
      cases cs with
      | nil => exact absurd hcs.2.1 (by simp only [widthList]; omega)
      | cons c rest => exact ⟨c, rest, rfl⟩
    obtain ⟨hv, hw, hl, hh⟩ := hcs
    have hv' := (validList_iff _).1 hv
    have hc := one_le_leaves_le_width c (hv' c (by simp))
    simp only [widthList, leavesList] at hw hl
    have hcT : c ∈ heightTrees (a + c.width - a) c.leaves h :=
      ⟨⟨hv' c (by simp), by omega, rfl⟩, hh c (by simp)⟩
    have hrF : rest ∈ heightForests (b - (a + c.width)) (k - c.leaves) h :=
      ⟨(validList_iff _).2 fun d hd => hv' d (List.mem_cons_of_mem _ hd), by omega, by omega,
        fun d hd => hh d (List.mem_cons_of_mem _ hd)⟩
    refine ⟨a + c.width, c.leaves, by omega, by omega, hc.1, by omega, ⟨c, hcT⟩, ⟨rest, hrF⟩,
      le_antisymm (lower _ _ (by omega) (by omega) ⟨c, hcT⟩ ⟨rest, hrF⟩ (by omega)) ?_⟩
    rw [hE]
    have i1 := minEntropy_le hX (a := a) hcT
    have i2 := minForestEntropy_le hX (P := P) (a := a + c.width)
      (by
        rw [show a + c.width + (b - (a + c.width)) = b by omega]
        exact (bins_subset (by omega) le_rfl).trans hP) hrF
    simp only [entropyList]
    linarith
  · rintro v ⟨c, k₁, h1, h2, -, hk₁, hT, hF, rfl⟩
    exact lower c k₁ h1 h2 hT hF hk₁

/-- **Optimal coding trees of bounded height with at most `k` leaves exist.** If `a < b` and
`1 ≤ k`, then some coding tree is optimal, placed at `a`, among
the coding trees of width `b - a` with at most `k` leaves and height at most `h`.

Source: Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information", Genome Biology 22:45
(2021), Methods, Theorem 2. -/
theorem exists_isOptimal_heightTreesAtMost {a b k h : ℕ} (hab : a < b) (hk : 1 ≤ k) :
    ∃ T, IsOptimal X a (heightTreesAtMost (b - a) k h) T := by
  classical
  have : Nonempty CodingTree := ⟨leaf 1⟩
  set K := (Icc 1 k).filter (fun k' => (heightTrees (b - a) k' h).Nonempty) with hK
  have hT : ∀ k' ∈ K, ∃ T, IsOptimal X a (heightTrees (b - a) k' h) T := fun k' hk' =>
    exists_opt_tree h a (b - a) k' (mem_filter.1 hk').2
  choose! T hT using hT
  have h1 : 1 ∈ K := by
    rw [hK, mem_filter, mem_Icc]
    exact ⟨⟨le_rfl, hk⟩, leaf (b - a),
      ⟨⟨by simp only [Valid]; omega, rfl, rfl⟩, by simp only [height]; omega⟩⟩
  obtain ⟨k₀, hk₀, hmin⟩ := K.exists_min_image (fun k' => (T k').entropy X a) ⟨1, h1⟩
  obtain ⟨⟨⟨hv, hw, hl⟩, hh⟩, -⟩ := hT k₀ hk₀
  refine ⟨T k₀, ⟨hv, hw, ?_, hh⟩, fun T' hT' => ?_⟩
  · rw [hl]
    exact (mem_Icc.1 (mem_filter.1 hk₀).1).2
  · obtain ⟨hv', hw', hl', hh'⟩ := hT'
    have hmem : T' ∈ heightTrees (b - a) T'.leaves h := ⟨⟨hv', hw', rfl⟩, hh'⟩
    have hk' : T'.leaves ∈ K := by
      rw [hK, mem_filter, mem_Icc]
      exact ⟨⟨(one_le_leaves_le_width T' hv').1, hl'⟩, T', hmem⟩
    exact (hmin _ hk').trans ((hT _ hk').2 T' hmem)

/-- **At most `k` leaves: minimum over the exact leaf counts.** If `a < b` and
`1 ≤ k`, then the minimum entropy, placed at `a`, over coding trees of width `b - a` with at most
`k` leaves and height at most `h` is the least of the minima over height at most `h` and exactly
`k'` leaves, over the `1 ≤ k' ≤ k` for which such trees exist.

Source: Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical
topologically associated domains with optimized structural information", Genome Biology 22:45
(2021), Methods, Theorem 2. -/
theorem isLeast_minEntropy_heightTreesAtMost {a b k h : ℕ} (hab : a < b) (hk : 1 ≤ k) :
    IsLeast {v | ∃ k', 1 ≤ k' ∧ k' ≤ k ∧ (heightTrees (b - a) k' h).Nonempty ∧
        v = minEntropy X a (heightTrees (b - a) k' h)}
      (minEntropy X a (heightTreesAtMost (b - a) k h)) := by
  obtain ⟨T, hT⟩ := exists_isOptimal_heightTreesAtMost (X := X) (h := h) hab hk
  rw [minEntropy_eq_of_isOptimal hT]
  obtain ⟨⟨hv, hw, hl, hh⟩, hopt⟩ := hT
  have hmemT : T ∈ heightTrees (b - a) T.leaves h := ⟨⟨hv, hw, rfl⟩, hh⟩
  refine ⟨⟨T.leaves, (one_le_leaves_le_width T hv).1, hl, ⟨T, hmemT⟩, ?_⟩, ?_⟩
  · obtain ⟨S, hS⟩ := exists_opt_tree h a (b - a) T.leaves ⟨T, hmemT⟩
    rw [minEntropy_eq_of_isOptimal hS]
    exact le_antisymm (hopt S ⟨hS.1.1.1, hS.1.1.2.1, hS.1.1.2.2.trans_le hl, hS.1.2⟩)
      (hS.2 T hmemT)
  · rintro v ⟨k', -, h2, ⟨S₀, hS₀⟩, rfl⟩
    obtain ⟨S, hS⟩ := exists_opt_tree h a (b - a) k' ⟨S₀, hS₀⟩
    rw [minEntropy_eq_of_isOptimal hS]
    exact hopt S ⟨hS.1.1.1, hS.1.1.2.1, hS.1.1.2.2.trans_le h2, hS.1.2⟩

end Domains.Biology.Omics.CodingTreeStructuralEntropy
