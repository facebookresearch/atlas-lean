/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.InfiniteLittlestoneTrees
public import Cslib.MachineLearning.PACLearning.VCDimension

/-!
# VCL trees and the VCL dimension

A VCL (Vapnik–Chervonenkis–Littlestone) tree for a class `H` of Boolean concepts labels each node
at level `k` by `k + 1` points and gives it `2 ^ (k + 1)` children, one for each binary word of
length `k + 1`, so that every finite path from the root is realized by a concept of `H`
(Bousquet, Hanneke, Moran, van Handel and Yehudayoff). A `k`-VCL tree labels every node by `k`
points and gives it `2 ^ k` children, and the VCL dimension is the largest `k` for which `H`
shatters an infinite `k`-VCL tree (Bousquet, Hanneke, Moran, Shafer and Tolstikhin). The
definitions follow the conventions of `IsLittlestoneTree`: nodes of a tree of depth `d` are
indexed by the paths of length less than `d`, and a tree of depth `d` asks that every path of
length at most `d`, the empty path included, be realized.

## Main definitions

* `IsVCLAddress`, `IsVCLTree`, `HasVCLTree`, `hasInfiniteVCLTree`: VCL trees.
* `IsKVCLTree`, `HasKVCLTree`, `vclDimension`: `k`-VCL trees and the VCL dimension.

## Main results

* `HasVCLTree.exists_setShatters`: a node at level `n` of a VCL tree carries `n + 1` points
  shattered by `H`; so a class of finite VC dimension has no infinite VCL tree
  (`not_hasInfiniteVCLTree_of_hasFiniteVCDim`).
* `HasKVCLTree.exists_setShatters` and `vclDimension_le_vcDim`: the root of a `k`-VCL tree carries
  `k` shattered points, so the VCL dimension is at most the VC dimension.
* `HasKVCLTree.of_le` and `le_vclDimension_iff`: shattered infinite `k`-VCL trees pass to smaller
  `k`, so the VCL dimension is the largest such `k` (`vclDimension_eq_zero_iff`,
  `vclDimension_eq_top_iff`).
* `hasKVCLTree_one_iff`: `1`-VCL trees are the Littlestone trees.
* `HasVCLTree.hasLittlestoneTree` and `hasInfiniteLittlestoneTree_of_hasInfiniteVCLTree`: a VCL
  tree gives a Littlestone tree of the same depth.
* `hasKVCLTree_of_hasInfiniteVCLTree` and `vclDimension_eq_top_of_hasInfiniteVCLTree`: an infinite
  VCL tree gives infinite `k`-VCL trees for every `k`, so its class has infinite VCL dimension.
* `hasInfiniteVCLTree_univ`: the class of all concepts on an infinite domain has an infinite VCL
  tree.

## Implementation notes

The address of a node at level `k` of a VCL tree is a list of `k` binary words, the `i`-th of
length `i + 1` (`IsVCLAddress`), and the node carries a function `Fin (k + 1) → X`. The address
of a node at level `s` of a `k`-VCL tree is a list of `s` functions `Fin k → Bool`, and the node
carries a function `Fin k → X`. As for `IsLittlestoneTree`, the condition on the empty path asks
that `H` be nonempty, also for depth `0`. Bousquet, Hanneke, Moran, Shafer and Tolstikhin give a
`k`-VCL tree of depth `ℓ` nodes at the levels `0, …, ℓ` and ask for the paths of lengths
`1, …, ℓ`; the nodes at level `ℓ` enter no condition, and for `ℓ = ∞` the two definitions agree.

## References

* O. Bousquet, S. Hanneke, S. Moran, R. van Handel and A. Yehudayoff, *A Theory of Universal
  Learning*, STOC 2021, numbering of arXiv:2011.04483v1 (the version read): Definition 1.8, p. 6;
  Example 2.5, p. 12; Section 5.1, p. 26.
* O. Bousquet, S. Hanneke, S. Moran, J. Shafer and I. Tolstikhin, *Fine-Grained
  Distribution-Dependent Learning Curves*, COLT 2023, numbering of arXiv:2208.14615v2 (the
  version read): Section 1.1, p. 4, and footnote 2, p. 5; Definitions 2.9 and 2.11, pp. 10–11;
  Definitions 2.12–2.14, p. 11; Figure 2, p. 16; Section 3, p. 17.
-/

@[expose] public section

namespace Cslib.MachineLearning.Littlestone

open Cslib.MachineLearning.PACLearning

variable {X : Type*}

/-! ### VCL trees -/

/-- **Addresses of the nodes of a VCL tree.** A list `u = (u_0, …, u_{k-1})` of binary words is the
address of a node at level `k` of a VCL tree when, for every `i < k`, the word `u_i` has length
`i + 1`: the edge from a node at level `i` to one of its children is labelled by a binary word of
length `i + 1`.

Source: O. Bousquet, S. Hanneke, S. Moran, R. van Handel and A. Yehudayoff, *A Theory of Universal
Learning*, STOC 2021, numbering of arXiv:2011.04483v1 (the version read): Definition 1.8, p. 6,
which indexes the nodes at level `k` by `{0,1}^1 × ⋯ × {0,1}^k`. -/
def IsVCLAddress (u : List (List Bool)) : Prop :=
  ∀ (i : ℕ) (hi : i < u.length), (u[i]'hi).length = i + 1

/-- **VCL trees.** Let `H` be a class of Boolean concepts on `X` and `d ≤ ∞`. A VCL tree of depth
`d` for `H` assigns to each node at level `k < d`, with address `u` (`IsVCLAddress`), a tuple
`x_u = (x_u^0, …, x_u^k)` of `k + 1` points of `X`, such that every path from the root of length at
most `d` is realized by a concept of `H`: for every list of labels `y = (y_0, …, y_{m-1})` with
`y_k` a binary word of length `k + 1` and `m ≤ d`, there is `h ∈ H` with `h(x_u^i) = (y_k)_i` for
every `k < m` and `i ≤ k`, where `u = (y_0, …, y_{k-1})`. The realizing concept may depend on the
path. The empty path is included, so the condition also asks that `H` be nonempty.

Source: introduced here, for the VCL trees of depth `d` of O. Bousquet, S. Hanneke, S. Moran, R. van
Handel and A. Yehudayoff, *A Theory of Universal Learning*, STOC 2021, numbering of
arXiv:2011.04483v1 (the version read): Definition 1.8, p. 6, which is stated there for the paths of
lengths `n + 1` with `n < d`. -/
def IsVCLTree (H : ConceptClass X Bool) (d : ℕ∞)
    (x : (u : {u : List (List Bool) // IsVCLAddress u ∧ (u.length : ℕ∞) < d}) →
      Fin (u.1.length + 1) → X) : Prop :=
  ∀ (y : List (List Bool)) (hy : IsVCLAddress y) (hyd : (y.length : ℕ∞) ≤ d), ∃ h ∈ H,
    ∀ (k : Fin y.length) (i : Fin ((y.take k.val).length + 1)),
      h (x ⟨y.take k.val, fun j hj => by
          rw [List.getElem_take]
          exact hy j (by rw [List.length_take] at hj; omega), by
          rw [List.length_take_of_le (Nat.le_of_lt k.isLt)]
          exact lt_of_lt_of_le (by exact_mod_cast k.isLt) hyd⟩ i) =
        (y[k.val])[i.val]'(lt_of_lt_of_eq i.isLt (by
          rw [List.length_take_of_le (Nat.le_of_lt k.isLt), hy k.val k.isLt]))

/-- **Existence of a VCL tree.** The class `H` admits a VCL tree of depth `d`, including `d = ∞`:
some labelling of the nodes satisfies `IsVCLTree`.

Source: O. Bousquet, S. Hanneke, S. Moran, R. van Handel and A. Yehudayoff, *A Theory of Universal
Learning*, STOC 2021, numbering of arXiv:2011.04483v1 (the version read): Definition 1.8, p. 6. -/
def HasVCLTree (H : ConceptClass X Bool) (d : ℕ∞) : Prop :=
  ∃ x, IsVCLTree H d x

/-- **Infinite VCL trees.** The class `H` has an infinite VCL tree: it admits a VCL tree of depth
`∞`, in which every node at level `k` carries `k + 1` points and every finite path from the root is
realized by a concept of `H`.

Source: O. Bousquet, S. Hanneke, S. Moran, R. van Handel and A. Yehudayoff, *A Theory of Universal
Learning*, STOC 2021, numbering of arXiv:2011.04483v1 (the version read): Definition 1.8, p. 6. -/
def hasInfiniteVCLTree (H : ConceptClass X Bool) : Prop :=
  HasVCLTree H ⊤

/-! ### `k`-VCL trees and the VCL dimension -/

/-- **`k`-VCL trees.** Let `H` be a class of Boolean concepts on `X`, `k` a natural number and
`d ≤ ∞`. A `k`-VCL tree of depth `d` shattered by `H` assigns to each node at level `s < d`,
addressed by the list `u` of the labels `u_0, …, u_{s-1} ∈ {0,1}^k` of the edges from the root, a
tuple `x_u ∈ X^k`, such that every path from the root of length at most `d` is realized by a concept
of `H`: for every list `y = (y_0, …, y_{t-1})` of labels in `{0,1}^k` with `t ≤ d`, there is `h ∈ H`
with `h(x_u^j) = (y_s)_j` for every `s < t` and `j < k`, where `u = (y_0, …, y_{s-1})`. The empty
path is included, so the condition also asks that `H` be nonempty.

Source: introduced here, for the shattered `d`-VCL trees of depth `ℓ` of O. Bousquet, S. Hanneke,
S. Moran, J. Shafer and I. Tolstikhin, *Fine-Grained Distribution-Dependent Learning
Curves*, COLT 2023, numbering of arXiv:2208.14615v2 (the version read): Definitions 2.9 and 2.11,
pp. 10–11, which are stated there with nodes at the levels `0, …, ℓ` and for the paths of lengths
`1 ≤ t ≤ ℓ`. -/
def IsKVCLTree (H : ConceptClass X Bool) (k : ℕ) (d : ℕ∞)
    (x : {u : List (Fin k → Bool) // (u.length : ℕ∞) < d} → Fin k → X) : Prop :=
  ∀ (y : List (Fin k → Bool)) (hy : (y.length : ℕ∞) ≤ d), ∃ h ∈ H, ∀ (s : Fin y.length) (j : Fin k),
    h (x ⟨y.take s.val, by
      rw [List.length_take_of_le (Nat.le_of_lt s.isLt)]
      exact lt_of_lt_of_le (by exact_mod_cast s.isLt) hy⟩ j) = y[s.val] j

/-- **Existence of a `k`-VCL tree.** The class `H` shatters a `k`-VCL tree of depth `d`, including
`d = ∞`: some labelling of the nodes satisfies `IsKVCLTree`.

Source: O. Bousquet, S. Hanneke, S. Moran, J. Shafer and I. Tolstikhin, *Fine-Grained
Distribution-Dependent Learning Curves*, COLT 2023, numbering of arXiv:2208.14615v2 (the version
read): Definitions 2.9 and 2.11, pp. 10–11. -/
def HasKVCLTree (H : ConceptClass X Bool) (k : ℕ) (d : ℕ∞) : Prop :=
  ∃ x, IsKVCLTree H k d x

/-- **The VCL dimension.** The Vapnik–Chervonenkis–Littlestone dimension of a class `H` of Boolean
concepts is the supremum, in the extended natural numbers, of the `k` such that `H` shatters an
infinite `k`-VCL tree; it is `0` when there is no such `k`. It is the largest such `k` when these
`k` are bounded and `∞` otherwise (`le_vclDimension_iff`, `vclDimension_eq_zero_iff`,
`vclDimension_eq_top_iff`).

Source: O. Bousquet, S. Hanneke, S. Moran, J. Shafer and I. Tolstikhin, *Fine-Grained
Distribution-Dependent Learning Curves*, COLT 2023, numbering of arXiv:2208.14615v2 (the version
read): Definition 2.14, p. 11. -/
noncomputable def vclDimension (H : ConceptClass X Bool) : ℕ∞ :=
  sSup {d : ℕ∞ | ∃ k : ℕ, d = k ∧ HasKVCLTree H k ⊤}

/-! ### Shattered points along a VCL tree -/

-- The point `x_u^i` depends on the address `u` only through its value.
private theorem vcl_node_congr {d : ℕ∞}
    {x : (u : {u : List (List Bool) // IsVCLAddress u ∧ (u.length : ℕ∞) < d}) →
      Fin (u.1.length + 1) → X}
    {a b : List (List Bool)} (hab : a = b) (ha : IsVCLAddress a ∧ (a.length : ℕ∞) < d)
    (hb : IsVCLAddress b ∧ (b.length : ℕ∞) < d) (i : ℕ) (hia : i < a.length + 1)
    (hib : i < b.length + 1) : x ⟨a, ha⟩ ⟨i, hia⟩ = x ⟨b, hb⟩ ⟨i, hib⟩ := by
  subst hab
  rfl

-- Extending a VCL address by a word of the right length gives a VCL address.
private theorem isVCLAddress_append {u : List (List Bool)} (hu : IsVCLAddress u) {b : List Bool}
    (hb : b.length = u.length + 1) : IsVCLAddress (u ++ [b]) := by
  intro j hj
  simp only [List.length_append, List.length_singleton] at hj
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
  · rw [List.getElem_append_left hj]
    exact hu j hj
  · simp [hb]

-- Every labelling of the points of a node is realized by a concept of the class: follow the path
-- to the node and then the edge with that labelling.
private theorem IsVCLTree.exists_forall_eq {H : ConceptClass X Bool} {d : ℕ∞}
    {x : (u : {u : List (List Bool) // IsVCLAddress u ∧ (u.length : ℕ∞) < d}) →
      Fin (u.1.length + 1) → X}
    (hx : IsVCLTree H d x) (u : List (List Bool)) (hu : IsVCLAddress u ∧ (u.length : ℕ∞) < d)
    (b : Fin (u.length + 1) → Bool) : ∃ h ∈ H, ∀ i, h (x ⟨u, hu⟩ i) = b i := by
  have hb : (List.ofFn b).length = u.length + 1 := List.length_ofFn
  have hy := isVCLAddress_append hu.1 hb
  have hyd : ((u ++ [List.ofFn b]).length : ℕ∞) ≤ d := by
    simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
    exact Order.add_one_le_of_lt hu.2
  obtain ⟨h, hH, hh⟩ := hx _ hy hyd
  refine ⟨h, hH, fun i => ?_⟩
  have hk : u.length < (u ++ [List.ofFn b]).length := by simp
  have hi : i.val < ((u ++ [List.ofFn b]).take u.length).length + 1 := by
    simpa using i.isLt
  have := hh ⟨u.length, hk⟩ ⟨i.val, hi⟩
  rw [vcl_node_congr (x := x) (List.take_left' rfl) _ hu i.val hi i.isLt] at this
  rw [this]
  simp [-List.ofFn_succ]

/-- **The points of a node of a VCL tree are shattered.** Let `H` be a class of Boolean concepts on
`X` and let `x` be a VCL tree of depth `d` for `H`. Then at every node `u` at level `k < d` the
`k + 1` points `x_u^0, …, x_u^k` are pairwise distinct, and `H` shatters the set they form.

Source: O. Bousquet, S. Hanneke, S. Moran, R. van Handel and A. Yehudayoff, *A Theory of Universal
Learning*, STOC 2021, numbering of arXiv:2011.04483v1 (the version read): the remark after
Definition 1.8, p. 6, that along each path of a VCL tree one meets shattered sets of increasing
size; derived here: the statement for every node, with the points distinct. -/
theorem IsVCLTree.injective_and_setShatters {H : ConceptClass X Bool} {d : ℕ∞}
    {x : (u : {u : List (List Bool) // IsVCLAddress u ∧ (u.length : ℕ∞) < d}) →
      Fin (u.1.length + 1) → X}
    (hx : IsVCLTree H d x) (u : List (List Bool)) (hu : IsVCLAddress u ∧ (u.length : ℕ∞) < d) :
    Function.Injective (x ⟨u, hu⟩) ∧ SetShatters H (Set.range (x ⟨u, hu⟩)) := by
  classical
  refine ⟨fun i j hij => ?_, fun W hW => ?_⟩
  · by_contra hne
    obtain ⟨h, -, hh⟩ := hx.exists_forall_eq u hu (fun m => decide (m = i))
    have h1 := hh i
    have h2 := hh j
    rw [hij] at h1
    simp only [decide_true] at h1
    rw [h1] at h2
    have hji : j = i := by simpa using h2
    exact hne hji.symm
  · obtain ⟨h, hH, hh⟩ := hx.exists_forall_eq u hu (fun m => decide (x ⟨u, hu⟩ m ∈ W))
    refine ⟨h, hH, Set.Subset.antisymm ?_ ?_⟩
    · rintro z ⟨hz, ⟨m, rfl⟩⟩
      have := hh m
      rw [Set.mem_preimage, Set.mem_singleton_iff, this] at hz
      simpa using hz
    · intro z hz
      obtain ⟨m, rfl⟩ := hW hz
      refine ⟨?_, ⟨m, rfl⟩⟩
      rw [Set.mem_preimage, Set.mem_singleton_iff, hh m]
      simpa using hz

/-- **A node at level `n` of a VCL tree carries `n + 1` shattered points.** If a class `H` of
Boolean concepts admits a VCL tree of depth `d` and `n < d`, then `H` shatters a set of `n + 1`
points of `X`.

Source: O. Bousquet, S. Hanneke, S. Moran, R. van Handel and A. Yehudayoff, *A Theory of Universal
Learning*, STOC 2021, numbering of arXiv:2011.04483v1 (the version read): the remark after
Definition 1.8, p. 6, that along each path of a VCL tree one meets shattered sets of increasing
size; derived here: the count `n + 1` at level `n`. -/
theorem HasVCLTree.exists_setShatters {H : ConceptClass X Bool} {d : ℕ∞} (hT : HasVCLTree H d)
    (n : ℕ) (hn : (n : ℕ∞) < d) : ∃ W : Finset X, W.card = n + 1 ∧ SetShatters H ↑W := by
  classical
  obtain ⟨x, hx⟩ := hT
  set u : List (List Bool) := List.ofFn fun i : Fin n => List.replicate (i.val + 1) false
  have hu : IsVCLAddress u ∧ (u.length : ℕ∞) < d := by
    refine ⟨fun j hj => by simp [u], by simpa [u] using hn⟩
  obtain ⟨hinj, hsh⟩ := hx.injective_and_setShatters u hu
  refine ⟨Finset.univ.image (x ⟨u, hu⟩), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    simp [u]
  · simpa using hsh

/-- **Finite VC dimension rules out infinite VCL trees.** A class `H` of Boolean concepts of finite
VC dimension has no infinite VCL tree: a node at level `n` of an infinite VCL tree would carry
`n + 1` points shattered by `H`, for every `n`.

Source: O. Bousquet, S. Hanneke, S. Moran, R. van Handel and A. Yehudayoff, *A Theory of Universal
Learning*, STOC 2021, numbering of arXiv:2011.04483v1 (the version read): the remark after
Definition 1.8, p. 6, that along each path of a VCL tree one meets shattered sets of increasing
size; derived here. -/
theorem not_hasInfiniteVCLTree_of_hasFiniteVCDim {H : ConceptClass X Bool}
    (hH : HasFiniteVCDim H) : ¬ hasInfiniteVCLTree H := by
  intro hT
  obtain ⟨N, hN⟩ := hasFiniteVCDim_iff.1 hH
  obtain ⟨W, hW, hs⟩ := HasVCLTree.exists_setShatters hT N (ENat.natCast_lt_top N)
  have := hN W hs
  omega

/-! ### `k`-VCL trees: shattered points and monotonicity -/

-- The tuple at a node of a `k`-VCL tree depends on its address only through its value.
private theorem kvcl_node_congr {k : ℕ} {d : ℕ∞}
    {x : {u : List (Fin k → Bool) // (u.length : ℕ∞) < d} → Fin k → X}
    {a b : List (Fin k → Bool)} (hab : a = b) (ha : (a.length : ℕ∞) < d)
    (hb : (b.length : ℕ∞) < d) : x ⟨a, ha⟩ = x ⟨b, hb⟩ := by
  subst hab
  rfl

-- Every labelling of the points of a node is realized by a concept of the class.
private theorem IsKVCLTree.exists_forall_eq {H : ConceptClass X Bool} {k : ℕ} {d : ℕ∞}
    {x : {u : List (Fin k → Bool) // (u.length : ℕ∞) < d} → Fin k → X}
    (hx : IsKVCLTree H k d x) (u : List (Fin k → Bool)) (hu : (u.length : ℕ∞) < d)
    (b : Fin k → Bool) : ∃ h ∈ H, ∀ j, h (x ⟨u, hu⟩ j) = b j := by
  have hyd : ((u ++ [b]).length : ℕ∞) ≤ d := by
    simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
    exact Order.add_one_le_of_lt hu
  obtain ⟨h, hH, hh⟩ := hx _ hyd
  refine ⟨h, hH, fun j => ?_⟩
  have hk : u.length < (u ++ [b]).length := by simp
  have := hh ⟨u.length, hk⟩ j
  rw [kvcl_node_congr (x := x) (List.take_left' rfl) _ hu] at this
  rw [this]
  simp

/-- **The points of a node of a `k`-VCL tree are shattered.** Let `H` be a class of Boolean concepts
on `X` and let `x` be a `k`-VCL tree of depth `d` shattered by `H`. Then at every node `u` at level
`s < d` the `k` points `x_u^0, …, x_u^{k-1}` are pairwise distinct, and `H` shatters the set they
form.

Source: O. Bousquet, S. Hanneke, S. Moran, J. Shafer and I. Tolstikhin, *Fine-Grained
Distribution-Dependent Learning Curves*, COLT 2023, numbering of arXiv:2208.14615v2 (the version
read): Definitions 2.9 and 2.11, pp. 10–11; derived here. -/
theorem IsKVCLTree.injective_and_setShatters {H : ConceptClass X Bool} {k : ℕ} {d : ℕ∞}
    {x : {u : List (Fin k → Bool) // (u.length : ℕ∞) < d} → Fin k → X}
    (hx : IsKVCLTree H k d x) (u : List (Fin k → Bool)) (hu : (u.length : ℕ∞) < d) :
    Function.Injective (x ⟨u, hu⟩) ∧ SetShatters H (Set.range (x ⟨u, hu⟩)) := by
  classical
  refine ⟨fun i j hij => ?_, fun W hW => ?_⟩
  · by_contra hne
    obtain ⟨h, -, hh⟩ := hx.exists_forall_eq u hu (fun m => decide (m = i))
    have h1 := hh i
    have h2 := hh j
    rw [hij] at h1
    simp only [decide_true] at h1
    rw [h1] at h2
    have hji : j = i := by simpa using h2
    exact hne hji.symm
  · obtain ⟨h, hH, hh⟩ := hx.exists_forall_eq u hu (fun m => decide (x ⟨u, hu⟩ m ∈ W))
    refine ⟨h, hH, Set.Subset.antisymm ?_ ?_⟩
    · rintro z ⟨hz, ⟨m, rfl⟩⟩
      have := hh m
      rw [Set.mem_preimage, Set.mem_singleton_iff, this] at hz
      simpa using hz
    · intro z hz
      obtain ⟨m, rfl⟩ := hW hz
      refine ⟨?_, ⟨m, rfl⟩⟩
      rw [Set.mem_preimage, Set.mem_singleton_iff, hh m]
      simpa using hz

/-- **The root of a `k`-VCL tree carries `k` shattered points.** If a class `H` of Boolean concepts
shatters a `k`-VCL tree of depth `d ≥ 1`, then `H` shatters a set of `k` points of `X`, those at the
root.

Source: O. Bousquet, S. Hanneke, S. Moran, J. Shafer and I. Tolstikhin, *Fine-Grained
Distribution-Dependent Learning Curves*, COLT 2023, numbering of arXiv:2208.14615v2 (the version
read): Definitions 2.9 and 2.11, pp. 10–11; derived here. -/
theorem HasKVCLTree.exists_setShatters {H : ConceptClass X Bool} {k : ℕ} {d : ℕ∞}
    (hT : HasKVCLTree H k d) (hd : 0 < d) :
    ∃ W : Finset X, W.card = k ∧ SetShatters H ↑W := by
  classical
  obtain ⟨x, hx⟩ := hT
  have hu : (([] : List (Fin k → Bool)).length : ℕ∞) < d := by simpa using hd
  obtain ⟨hinj, hsh⟩ := hx.injective_and_setShatters [] hu
  refine ⟨Finset.univ.image (x ⟨[], hu⟩), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · simpa using hsh

/-- **The VCL dimension is at most the VC dimension.** For a class `H` of Boolean concepts of finite
VC dimension, `VCL(H) ≤ VC(H)`: the root of an infinite `k`-VCL tree shattered by `H` carries `k`
points shattered by `H`.

Source: O. Bousquet, S. Hanneke, S. Moran, J. Shafer and I. Tolstikhin, *Fine-Grained
Distribution-Dependent Learning Curves*, COLT 2023, numbering of arXiv:2208.14615v2 (the version
read): Section 1.1, p. 4, which states `VCL(H) ≤ VC(H)` for every class of finite VC dimension. -/
theorem vclDimension_le_vcDim {H : ConceptClass X Bool} (hH : HasFiniteVCDim H) :
    vclDimension H ≤ vcDim H := by
  refine sSup_le fun d ⟨k, hd, hk⟩ => ?_
  subst hd
  obtain ⟨W, hW, hs⟩ := hk.exists_setShatters (by simp)
  exact_mod_cast le_csSup hH ⟨W, hW, hs⟩

/-- **Monotonicity of `k`-VCL trees in the depth.** If a class `H` of Boolean concepts shatters a
`k`-VCL tree of depth `d`, then it shatters one of every depth `d' ≤ d`.

Source: O. Bousquet, S. Hanneke, S. Moran, J. Shafer and I. Tolstikhin, *Fine-Grained
Distribution-Dependent Learning Curves*, COLT 2023, numbering of arXiv:2208.14615v2 (the version
read): Definitions 2.9 and 2.11, pp. 10–11; derived here. -/
theorem HasKVCLTree.mono {H : ConceptClass X Bool} {k : ℕ} {d d' : ℕ∞} (hT : HasKVCLTree H k d)
    (hd : d' ≤ d) : HasKVCLTree H k d' := by
  obtain ⟨x, hx⟩ := hT
  refine ⟨fun u => x ⟨u.1, lt_of_lt_of_le u.2 hd⟩, fun y hy => ?_⟩
  obtain ⟨h, hH, hh⟩ := hx y (le_trans hy hd)
  exact ⟨h, hH, fun s j => hh s j⟩

/-- **Monotonicity of `k`-VCL trees in `k`.** If a class `H` of Boolean concepts shatters a `k`-VCL
tree of depth `d`, then it shatters a `k'`-VCL tree of depth `d` for every `k' ≤ k`: keep the first
`k'` points of every node, and follow the edges whose labels extend the given ones by `0`.

Source: O. Bousquet, S. Hanneke, S. Moran, J. Shafer and I. Tolstikhin, *Fine-Grained
Distribution-Dependent Learning Curves*, COLT 2023, numbering of arXiv:2208.14615v2 (the version
read): Definitions 2.9, 2.11 and 2.14, pp. 10–11; derived here. -/
theorem HasKVCLTree.of_le {H : ConceptClass X Bool} {k k' : ℕ} {d : ℕ∞} (hT : HasKVCLTree H k d)
    (hk : k' ≤ k) : HasKVCLTree H k' d := by
  obtain ⟨x, hx⟩ := hT
  let pad : (Fin k' → Bool) → Fin k → Bool := fun b j => if hj : j.val < k' then b ⟨j.val, hj⟩
    else false
  refine ⟨fun u j => x ⟨u.1.map pad, by simpa using u.2⟩ (Fin.castLE hk j), fun y hy => ?_⟩
  obtain ⟨h, hH, hh⟩ := hx (y.map pad) (by simpa using hy)
  refine ⟨h, hH, fun s j => ?_⟩
  have hs : s.val < (y.map pad).length := by simp
  have := hh ⟨s.val, hs⟩ (Fin.castLE hk j)
  rw [kvcl_node_congr (x := x) (List.map_take ..).symm _ (by
    rw [List.length_map, List.length_take_of_le (Nat.le_of_lt s.isLt)]
    exact lt_of_lt_of_le (by exact_mod_cast s.isLt) hy)] at this
  rw [this]
  simp [pad]

/-- **The VCL dimension is attained.** Let `H` be a class of Boolean concepts and `k ≥ 1`. Then
`k ≤ VCL(H)` exactly when `H` shatters an infinite `k`-VCL tree; so `VCL(H)`, when finite, is the
largest `k` for which `H` shatters an infinite `k`-VCL tree.

Source: O. Bousquet, S. Hanneke, S. Moran, J. Shafer and I. Tolstikhin, *Fine-Grained
Distribution-Dependent Learning Curves*, COLT 2023, numbering of arXiv:2208.14615v2 (the version
read): Definition 2.14, p. 11, which defines `VCL(H)` as the largest such `k`; derived here. -/
theorem le_vclDimension_iff {H : ConceptClass X Bool} {k : ℕ} (hk : 1 ≤ k) :
    (k : ℕ∞) ≤ vclDimension H ↔ HasKVCLTree H k ⊤ := by
  refine ⟨fun h => ?_, fun h => le_sSup ⟨k, rfl, h⟩⟩
  by_contra hne
  have hle : vclDimension H ≤ ((k - 1 : ℕ) : ℕ∞) := by
    refine sSup_le fun d ⟨k', hd, hk'⟩ => ?_
    subst hd
    have : k' < k := by
      by_contra hge
      exact hne (hk'.of_le (not_lt.1 hge))
    exact_mod_cast (by omega : k' ≤ k - 1)
  have := le_trans h hle
  have : k ≤ k - 1 := by exact_mod_cast this
  omega

/-- **Classes of VCL dimension zero.** The VCL dimension of a class `H` of Boolean concepts is `0`
exactly when `H` shatters no infinite `1`-VCL tree.

Source: O. Bousquet, S. Hanneke, S. Moran, J. Shafer and I. Tolstikhin, *Fine-Grained
Distribution-Dependent Learning Curves*, COLT 2023, numbering of arXiv:2208.14615v2 (the version
read): Definition 2.14, p. 11. -/
theorem vclDimension_eq_zero_iff {H : ConceptClass X Bool} :
    vclDimension H = 0 ↔ ¬ HasKVCLTree H 1 ⊤ := by
  rw [← le_vclDimension_iff le_rfl, Nat.cast_one, not_le, Order.lt_one_iff]

/-- **Classes of infinite VCL dimension.** The VCL dimension of a class `H` of Boolean concepts is
`∞` exactly when `H` shatters an infinite `k`-VCL tree for every `k`.

Source: O. Bousquet, S. Hanneke, S. Moran, J. Shafer and I. Tolstikhin, *Fine-Grained
Distribution-Dependent Learning Curves*, COLT 2023, numbering of arXiv:2208.14615v2 (the version
read): Definition 2.14, p. 11, which sets `VCL(H) = ∞` when `H` shatters infinite `k`-VCL trees for
arbitrarily large `k`. -/
theorem vclDimension_eq_top_iff {H : ConceptClass X Bool} :
    vclDimension H = ⊤ ↔ ∀ k : ℕ, HasKVCLTree H k ⊤ := by
  refine ⟨fun h k => ?_, fun h => ?_⟩
  · have h1 : HasKVCLTree H (k + 1) ⊤ := (le_vclDimension_iff (by omega)).1 (by simp [h])
    exact h1.of_le (Nat.le_succ k)
  · exact ENat.eq_top_iff_forall_ge.2 fun k => le_sSup ⟨k, rfl, h k⟩

/-! ### VCL trees and Littlestone trees -/

-- A node of a Littlestone tree depends on its address only through its value.
private theorem ls_node_congr {d : ℕ∞} {x : {u : List Bool // (u.length : ℕ∞) < d} → X}
    {a b : List Bool} (hab : a = b) (ha : (a.length : ℕ∞) < d) (hb : (b.length : ℕ∞) < d) :
    x ⟨a, ha⟩ = x ⟨b, hb⟩ := by
  subst hab
  rfl

/-- **`1`-VCL trees are Littlestone trees.** A class `H` of Boolean concepts shatters a `1`-VCL tree
of depth `d` exactly when it admits a Littlestone tree of depth `d`: a label in `{0,1}^1` is a
single bit, and a node carrying one point is a node of a Littlestone tree.

Source: O. Bousquet, S. Hanneke, S. Moran, J. Shafer and I. Tolstikhin, *Fine-Grained
Distribution-Dependent Learning Curves*, COLT 2023, numbering of arXiv:2208.14615v2 (the version
read): Figure 2, p. 16, which calls an infinite `1`-VCL tree an infinite Littlestone tree; derived
here: the statement for every depth `d`. -/
theorem hasKVCLTree_one_iff {H : ConceptClass X Bool} {d : ℕ∞} :
    HasKVCLTree H 1 d ↔ HasLittlestoneTree H d := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun w => x ⟨w.1.map fun b _ => b, by simpa using w.2⟩ 0, fun y hy => ?_⟩
    obtain ⟨h, hH, hh⟩ := hx (y.map fun b _ => b) (by simpa using hy)
    refine ⟨h, hH, fun i => ?_⟩
    have hi : i.val < (y.map fun b (_ : Fin 1) => b).length := by simp
    have := hh ⟨i.val, hi⟩ 0
    rw [kvcl_node_congr (x := x) (List.map_take ..).symm _ (by
      rw [List.length_map, List.length_take_of_le (Nat.le_of_lt i.isLt)]
      exact lt_of_lt_of_le (by exact_mod_cast i.isLt) hy)] at this
    simpa using this
  · rintro ⟨x, hx⟩
    refine ⟨fun u _ => x ⟨u.1.map fun b => b 0, by simpa using u.2⟩, fun y hy => ?_⟩
    obtain ⟨h, hH, hh⟩ := hx (y.map fun b => b 0) (by simpa using hy)
    refine ⟨h, hH, fun s j => ?_⟩
    have hs : s.val < (y.map fun b => b 0).length := by simp
    have := hh ⟨s.val, hs⟩
    rw [ls_node_congr (x := x) (List.map_take ..).symm _ (by
      rw [List.length_map, List.length_take_of_le (Nat.le_of_lt s.isLt)]
      exact lt_of_lt_of_le (by exact_mod_cast s.isLt) hy)] at this
    rw [Subsingleton.elim j 0]
    simpa using this

-- The address in a VCL tree of the node reached from the root along the edges whose labels are
-- the bits of `w`, each followed by zeros.
private def vclPad (w : List Bool) : List (List Bool) :=
  List.ofFn fun i : Fin w.length => w[i] :: List.replicate i.val false

private theorem length_vclPad (w : List Bool) : (vclPad w).length = w.length := by
  simp [vclPad]

private theorem isVCLAddress_vclPad (w : List Bool) : IsVCLAddress (vclPad w) := by
  intro i hi
  simp [vclPad]

private theorem vclPad_take (w : List Bool) (n : ℕ) : vclPad (w.take n) = (vclPad w).take n := by
  refine List.ext_getElem (by simp [length_vclPad]) fun i h1 h2 => ?_
  simp [vclPad]

/-- **A VCL tree gives a Littlestone tree.** If a class `H` of Boolean concepts admits a VCL tree of
depth `d`, then it admits a Littlestone tree of depth `d`: label the node of the Littlestone tree at
the binary word `w` by the first point of the node of the VCL tree reached along the edges whose
labels are the bits of `w`, each followed by zeros.

Source: O. Bousquet, S. Hanneke, S. Moran, R. van Handel and A. Yehudayoff, *A Theory of Universal
Learning*, STOC 2021, numbering of arXiv:2011.04483v1 (the version read): Section 5.1, p. 26, which
states it for infinite trees; derived here: the statement for every depth `d`. -/
theorem HasVCLTree.hasLittlestoneTree {H : ConceptClass X Bool} {d : ℕ∞} (hT : HasVCLTree H d) :
    HasLittlestoneTree H d := by
  obtain ⟨x, hx⟩ := hT
  refine ⟨fun w => x ⟨vclPad w.1, isVCLAddress_vclPad _, by simpa [length_vclPad] using w.2⟩
    ⟨0, Nat.succ_pos _⟩, fun y hy => ?_⟩
  obtain ⟨h, hH, hh⟩ := hx (vclPad y) (isVCLAddress_vclPad y) (by simpa [length_vclPad] using hy)
  refine ⟨h, hH, fun i => ?_⟩
  have hi : i.val < (vclPad y).length := by simp [length_vclPad]
  have := hh ⟨i.val, hi⟩ ⟨0, Nat.succ_pos _⟩
  rw [vcl_node_congr (x := x) (vclPad_take ..).symm _ ⟨isVCLAddress_vclPad _, by
      rw [length_vclPad, List.length_take_of_le (Nat.le_of_lt i.isLt)]
      exact lt_of_lt_of_le (by exact_mod_cast i.isLt) hy⟩ 0 _ (Nat.succ_pos _)] at this
  rw [this]
  simp [vclPad]

/-- **An infinite VCL tree gives an infinite Littlestone tree.** A class `H` of Boolean concepts
with an infinite VCL tree has an infinite Littlestone tree.

Source: O. Bousquet, S. Hanneke, S. Moran, R. van Handel and A. Yehudayoff, *A Theory of Universal
Learning*, STOC 2021, numbering of arXiv:2011.04483v1 (the version read): Section 5.1, p. 26. -/
theorem hasInfiniteLittlestoneTree_of_hasInfiniteVCLTree {H : ConceptClass X Bool}
    (hT : hasInfiniteVCLTree H) : hasInfiniteLittlestoneTree H :=
  HasVCLTree.hasLittlestoneTree hT

/-! ### VCL trees and `k`-VCL trees -/

-- The address in a VCL tree of the node reached from the root along `m` edges labelled by zeros
-- and then along the edges whose labels are the labels of `v ∈ ({0,1}^{m+1})^s`, each followed by
-- zeros.
private def kvclPad (m : ℕ) (v : List (Fin (m + 1) → Bool)) : List (List Bool) :=
  (List.ofFn fun i : Fin m => List.replicate (i.val + 1) false) ++
    List.ofFn fun t : Fin v.length => List.ofFn fun i : Fin (m + 1 + t.val) =>
      if h : i.val < m + 1 then v[t] ⟨i.val, h⟩ else false

private theorem length_kvclPad (m : ℕ) (v : List (Fin (m + 1) → Bool)) :
    (kvclPad m v).length = m + v.length := by
  simp [kvclPad]

private theorem isVCLAddress_kvclPad (m : ℕ) (v : List (Fin (m + 1) → Bool)) :
    IsVCLAddress (kvclPad m v) := by
  intro l hl
  have hl' : l < m + v.length := by rwa [length_kvclPad] at hl
  simp only [kvclPad, List.getElem_append, List.length_ofFn]
  split_ifs with hlm
  · simp
  · simp only [List.getElem_ofFn, List.length_ofFn]
    omega

private theorem kvclPad_take (m : ℕ) (v : List (Fin (m + 1) → Bool)) (s : ℕ) :
    kvclPad m (v.take s) = (kvclPad m v).take (m + s) := by
  refine List.ext_getElem (by simp [length_kvclPad]) fun l h1 h2 => ?_
  rw [List.getElem_take]
  simp only [kvclPad, List.getElem_append, List.length_ofFn]
  split_ifs with hlm
  · rfl
  · simp [List.getElem_take]

private theorem getElem_kvclPad (m : ℕ) (v : List (Fin (m + 1) → Bool)) (s : ℕ)
    (hs : s < v.length) (j : Fin (m + 1)) (h1 : m + s < (kvclPad m v).length)
    (h2 : j.val < ((kvclPad m v)[m + s]'h1).length) :
    ((kvclPad m v)[m + s]'h1)[j.val]'h2 = v[s] j := by
  simp only [kvclPad]
  simp only [Order.lt_add_one_iff, Fin.getElem_fin, List.length_ofFn, le_add_iff_nonneg_right,
    zero_le, List.getElem_append_right, add_tsub_cancel_left, List.getElem_ofFn, Fin.eta,
    dite_eq_ite, Bool.ite_false_right, Bool.and_eq_right_iff_imp, decide_eq_true_eq]
  intro _
  exact Nat.lt_succ_iff.1 j.isLt

-- For `k = m + 1`: start at the node at level `m` reached along edges labelled by zeros, keep the
-- first `k` points of every node below it, and follow the edges whose labels extend the given ones
-- by zeros.
private theorem hasKVCLTree_succ_of_hasInfiniteVCLTree {H : ConceptClass X Bool}
    (hT : hasInfiniteVCLTree H) (m : ℕ) : HasKVCLTree H (m + 1) ⊤ := by
  obtain ⟨x, hx⟩ := hT
  refine ⟨fun v j => x ⟨kvclPad m v.1, isVCLAddress_kvclPad m _, by simp⟩
    ⟨j.val, by rw [length_kvclPad]; omega⟩, fun y _ => ?_⟩
  obtain ⟨h, hH, hh⟩ := hx (kvclPad m y) (isVCLAddress_kvclPad m y) (by simp)
  refine ⟨h, hH, fun s j => ?_⟩
  have hl : m + s.val < (kvclPad m y).length := by rw [length_kvclPad]; omega
  have hj : j.val < ((kvclPad m y).take (m + s.val)).length + 1 := by
    rw [List.length_take, length_kvclPad]
    omega
  have := hh ⟨m + s.val, hl⟩ ⟨j.val, hj⟩
  rw [vcl_node_congr (x := x) (kvclPad_take m y s.val).symm _
    ⟨isVCLAddress_kvclPad m _, by simp⟩ j.val hj (by rw [length_kvclPad]; omega)] at this
  rw [this, getElem_kvclPad m y s.val s.isLt j]

/-- **An infinite VCL tree gives infinite `k`-VCL trees.** If a class `H` of Boolean concepts has an
infinite VCL tree, then it shatters an infinite `k`-VCL tree for every `k`: for `k ≥ 1`, start at a
node at level `k - 1`, keep the first `k` points of every node below it, and follow the edges whose
labels extend the given ones by zeros.

Source: derived here; O. Bousquet, S. Hanneke, S. Moran, J. Shafer and I. Tolstikhin, *Fine-Grained
Distribution-Dependent Learning Curves*, COLT 2023, numbering of arXiv:2208.14615v2 (the version
read): Section 3, p. 17, which places the `d`-VCL trees between the `1`-VCL trees and the infinite
VCL trees, there called strong VCL trees (Definitions 2.12 and 2.13, p. 11). -/
theorem hasKVCLTree_of_hasInfiniteVCLTree {H : ConceptClass X Bool} (hT : hasInfiniteVCLTree H)
    (k : ℕ) : HasKVCLTree H k ⊤ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact (hasKVCLTree_succ_of_hasInfiniteVCLTree hT 0).of_le (Nat.zero_le 1)
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    exact hasKVCLTree_succ_of_hasInfiniteVCLTree hT m

/-- **Classes with an infinite VCL tree have infinite VCL dimension.** If a class `H` of Boolean
concepts has an infinite VCL tree, then `VCL(H) = ∞`.

Source: derived here; O. Bousquet, S. Hanneke, S. Moran, J. Shafer and I. Tolstikhin, *Fine-Grained
Distribution-Dependent Learning Curves*, COLT 2023, numbering of arXiv:2208.14615v2 (the version
read): Section 1.1, footnote 2, p. 5, which treats the classes with an infinite strong VCL tree as a
case of `VCL(H) = ∞`. -/
theorem vclDimension_eq_top_of_hasInfiniteVCLTree {H : ConceptClass X Bool}
    (hT : hasInfiniteVCLTree H) : vclDimension H = ⊤ :=
  vclDimension_eq_top_iff.2 (hasKVCLTree_of_hasInfiniteVCLTree hT)

/-! ### An example -/

/-- **All concepts on an infinite domain.** If `X` is infinite, the class of all Boolean concepts on
`X` has an infinite VCL tree: label the nodes by pairwise distinct points, and realize each finite
path by a concept that takes the prescribed labels at the points met along it.

Source: O. Bousquet, S. Hanneke, S. Moran, R. van Handel and A. Yehudayoff, *A Theory of Universal
Learning*, STOC 2021, numbering of arXiv:2011.04483v1 (the version read): Example 2.5, p. 12, which
states it for `X = ℕ`; derived here: the statement for every infinite `X`. -/
theorem hasInfiniteVCLTree_univ [Infinite X] :
    hasInfiniteVCLTree (Set.univ : ConceptClass X Bool) := by
  classical
  obtain ⟨e, he⟩ : ∃ e : List (List Bool) × ℕ → X, Function.Injective e :=
    ⟨Infinite.natEmbedding X ∘ Encodable.encode,
      (Infinite.natEmbedding X).injective.comp Encodable.encode_injective⟩
  refine ⟨fun u i => e (u.1, i.val), fun y hy hyd => ?_⟩
  let f : Fin y.length × ℕ → X := fun p => e (y.take p.1.val, p.2)
  have hf : Function.Injective f := by
    rintro ⟨k, i⟩ ⟨k', i'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (he h)
    have hk : k.val = k'.val := by
      have := congrArg List.length h1
      rwa [List.length_take_of_le (Nat.le_of_lt k.isLt),
        List.length_take_of_le (Nat.le_of_lt k'.isLt)] at this
    exact Prod.ext (Fin.ext hk) h2
  let g : Fin y.length × ℕ → Bool := fun p =>
    if hp : p.2 < (y[p.1.val]).length then (y[p.1.val])[p.2] else false
  refine ⟨Function.extend f g fun _ => false, Set.mem_univ _, fun k i => ?_⟩
  change Function.extend f g (fun _ => false) (f (k, i.val)) = _
  have hi : i.val < (y[k.val]).length := lt_of_lt_of_eq i.isLt (by
    rw [List.length_take_of_le (Nat.le_of_lt k.isLt), hy k.val k.isLt])
  rw [hf.extend_apply]
  simp [g, hi]

end Cslib.MachineLearning.Littlestone
