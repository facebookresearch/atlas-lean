/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.Infix
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount
public import MathlibExt.Probability.BranchingProcess.TotalProgeny

/-!
# Finite patterns in size-conditioned Galton–Watson trees

A plane tree is encoded by its list of out-degrees in preorder. A complete fringe subtree is a
contiguous block which is itself a tree word. Taking the undirected graph of the block before
matching the pattern forgets both root and child order. It does not allow pruning any children.
Weights count ordered trees, not graph isomorphism classes or embeddings of the pattern.

## References

* F. Bienvenu and M. Steel, *0–1 laws for pattern occurrences in phylogenetic trees and
  networks*, Bull. Math. Biol. 86 (2024), 94, https://doi.org/10.1007/s11538-024-01316-x.
* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations
  and condensation*, Probab. Surv. 9 (2012), 103–252, https://doi.org/10.1214/11-PS188.
-/

@[expose] public section

namespace GaltonWatsonPattern

open scoped BigOperators
open List

/-- The net change in the number of pending vertices on reading the offspring word `w` is
`sum w - length w`, in the integers. The exploration starts with one pending root.

Sources: Janson (2012), §15, (15.5), https://doi.org/10.1214/11-PS188. -/
def balance (w : List ℕ) : ℤ := (w.sum : ℤ) - w.length

private theorem balance_append (u v : List ℕ) : balance (u ++ v) = balance u + balance v := by
  simp only [balance, List.sum_append, List.length_append, Nat.cast_add]
  omega

private theorem balance_cons (d : ℕ) (w : List ℕ) : balance (d :: w) = d - 1 + balance w := by
  simp only [balance, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
  omega

/-- A list of natural out-degrees, read in preorder, codes one rooted ordered tree when its
balance ends at `-1` and every proper prefix has nonnegative balance. The empty list is excluded.

Sources: Janson (2012), Lemma 15.2, https://doi.org/10.1214/11-PS188. -/
def IsTreeWord (w : List ℕ) : Prop :=
  balance w = -1 ∧ ∀ k : Fin w.length, 0 ≤ balance (w.take k.val)

/-- If two preorder offspring words each code one tree and the first is a prefix of the second,
they are equal: the first visit to balance `-1` marks the end of the entire subtree.

Sources: Janson (2012), Lemma 15.2 and proof of Theorem 7.12 in §17,
https://doi.org/10.1214/11-PS188. -/
theorem eq_of_treeWord_prefix {u v : List ℕ} (hu : IsTreeWord u) (hv : IsTreeWord v)
    (h : u <+: v) : u = v := by
  obtain ⟨s, rfl⟩ := h
  cases s with
  | nil => simp
  | cons a s =>
    have hk : u.length < (u ++ a :: s).length := by simp
    have hnn := hv.2 ⟨u.length, hk⟩
    have ht : (u ++ a :: s).take u.length = u := by simp
    rw [ht, hu.1] at hnn
    omega

/-- The preorder out-degrees of an ordered full binary tree are `[0]` at a leaf and `2` followed
by the left and right offspring words at a branch. Leaf labels are ignored.

Sources: Janson (2012), §15, the depth-first degree sequence, https://doi.org/10.1214/11-PS188. -/
def binaryDegrees {α : Type*} : MathlibExt.Biology.Phylogenetics.TreeCount.PlaneTree α → List ℕ
  | .leaf _ => [0]
  | .node l r => 2 :: (binaryDegrees l ++ binaryDegrees r)

/-- The preorder offspring word of every finite ordered full binary tree has terminal balance
`-1` and nonnegative balance on every proper prefix, independently of its leaf labels.

Sources: Janson (2012), Lemma 15.2, https://doi.org/10.1214/11-PS188. -/
theorem isTreeWord_binaryDegrees {α : Type*}
    (t : MathlibExt.Biology.Phylogenetics.TreeCount.PlaneTree α) :
    IsTreeWord (binaryDegrees t) := by
  induction t with
  | leaf a =>
    change IsTreeWord [0]
    unfold IsTreeWord balance
    decide
  | node l r hl hr =>
    change IsTreeWord (2 :: (binaryDegrees l ++ binaryDegrees r))
    constructor
    · rw [balance_cons, balance_append, hl.1, hr.1]
      decide
    · rintro ⟨k, hk⟩
      cases k with
      | zero => exact Int.le_refl 0
      | succ k =>
        change 0 ≤ balance (2 :: (binaryDegrees l ++ binaryDegrees r).take k)
        rw [balance_cons, List.take_append, balance_append]
        by_cases h : k < (binaryDegrees l).length
        · have hn : 0 ≤ balance ((binaryDegrees l).take k) := hl.2 ⟨k, h⟩
          rw [Nat.sub_eq_zero_of_le h.le, List.take_zero]
          change 0 ≤ (2 : ℤ) - 1 + (balance ((binaryDegrees l).take k) + 0)
          omega
        · rw [List.take_of_length_le (by omega), hl.1]
          simp only [List.length_cons, List.length_append] at hk
          have hn : 0 ≤ balance ((binaryDegrees r).take (k - (binaryDegrees l).length)) :=
            hr.2 ⟨_, by omega⟩
          omega

/-- In the preorder word `w`, position `i` reaches `j` if `i ≤ j` and none of the first `j-i`
nonempty prefixes starting at `i` exhausts the pending child slots. On tree words and valid
positions this is descent, including equality.

Sources: Janson (2012), §17, proof of Theorem 7.12, https://doi.org/10.1214/11-PS188. -/
def reaches (w : List ℕ) (i j : ℕ) : Prop :=
  i ≤ j ∧ ∀ k : Fin (j - i), 0 ≤ balance ((w.drop i).take (k.val + 1))

/-- On the positions of a tree word `w`, the undirected tree joins a vertex to each child.
Position `i` is an ancestor of `j ≥ i` when the exploration starting at `i` still has a pending
vertex after each of the first `1,…,j-i` steps. The parent is the last strict ancestor in preorder.
The same formula defines a graph for other words, without claiming it is a tree.

Sources: Janson (2012), Lemma 15.2 and §17 (fringe-subtree coding),
https://doi.org/10.1214/11-PS188; the parent formula is derived from this coding. -/
def wordGraph (w : List ℕ) : SimpleGraph (Fin w.length) :=
  SimpleGraph.fromRel fun i j => i < j ∧ reaches w i j ∧
    ∀ k : Fin w.length, i < k → k < j → ¬ reaches w k j

/-- The (unrooted, unordered) finite pattern `τ` occurs in a host tree word `w` when a contiguous
block `u` is itself a complete tree word and its undirected tree is isomorphic to `τ`. For a valid
host this selects a vertex with all its descendants, not an arbitrary subgraph.

Sources: Bienvenu and Steel (2024), Theorem 12, https://doi.org/10.1007/s11538-024-01316-x;
Janson (2012), §17, proof of Theorem 7.12, https://doi.org/10.1214/11-PS188 (fringe convention). -/
def Occurs {V : Type*} (τ : SimpleGraph V) (w : List ℕ) : Prop :=
  ∃ u, IsTreeWord u ∧ Nonempty (τ ≃g wordGraph u) ∧ u <:+: w

/-- For an offspring distribution `p` on the naturals, an unrooted pattern is realizable if
some ordering and rooting of it has every out-degree in the support of `p`. Equivalently one
may choose a tree word with isomorphic underlying graph and positive mass at each of its degrees.

Sources: Bienvenu and Steel (2024), Definition 11, https://doi.org/10.1007/s11538-024-01316-x. -/
def Realizable {V : Type*} (p : PMF ℕ) (τ : SimpleGraph V) : Prop :=
  ∃ u, IsTreeWord u ∧ Nonempty (τ ≃g wordGraph u) ∧ ∀ d ∈ u, p d ≠ 0

/-- The product of the offspring atom masses `p d` over the entries `d` of `w`, in the reals.
For a tree word this is the unconditioned probability of that particular ordered tree.

Sources: Bienvenu and Steel (2024), §3.1.2, https://doi.org/10.1007/s11538-024-01316-x. -/
noncomputable def wordWeight (p : PMF ℕ) (w : List ℕ) : ℝ := (w.map (fun d => (p d).toReal)).prod

private theorem weight_ne_zero_iff (p : PMF ℕ) (w : List ℕ) :
    wordWeight p w ≠ 0 ↔ ∀ d ∈ w, p d ≠ 0 := by
  induction w with
  | nil => simp [wordWeight]
  | cons a w ih =>
    change (p a).toReal * wordWeight p w ≠ 0 ↔ _
    simp [ih, ENNReal.toReal_eq_zero_iff, p.apply_ne_top]

/-- A tuple of `n` out-degrees is a preorder tree word precisely when its total plus one is `n`
and the exploration from one ancestor stays positive at every time strictly before `n`.

Sources: Janson (2012), Lemma 15.2 and (15.5), https://doi.org/10.1214/11-PS188. -/
theorem isTreeWord_ofFn_iff {n : ℕ} (x : Fin n → ℕ) :
    IsTreeWord (List.ofFn x) ↔ (∑ i, x i) + 1 = n ∧
      MathlibExt.Probability.GaltonWatson.IsFirstPassage 1 n x := by
  simp only [IsTreeWord, balance, List.sum_ofFn, List.length_ofFn, List.sum_take_ofFn,
    List.length_take, MathlibExt.Probability.GaltonWatson.IsFirstPassage, Finset.mem_range]
  constructor
  · rintro ⟨ht, hp⟩
    refine ⟨by omega, fun k hk => ?_⟩
    have h : 0 ≤ ((∑ i : Fin n with i.val < k, x i : ℕ) : ℤ) - (min k n : ℕ) :=
      hp ⟨k, by simpa only [List.length_ofFn] using hk⟩
    rw [min_eq_left hk.le] at h
    omega
  · rintro ⟨ht, hp⟩
    refine ⟨by omega, fun k => ?_⟩
    have hk : k.val < n := by simpa only [List.length_ofFn] using k.isLt
    have h := hp k.val hk
    rw [min_eq_left hk.le]
    omega

/-- At size `n`, sum the ordered tree weights satisfying the event `E`. The sum ranges over the
length-`n` tuples of nonnegative degrees of sum `n-1` whose preorder word is a tree word. With
`E = Set.univ` this is the probability of total progeny `n`; at size zero the sum is zero.

Sources: Bienvenu and Steel (2024), §3.1.2, https://doi.org/10.1007/s11538-024-01316-x;
Janson (2012), §15, https://doi.org/10.1214/11-PS188. -/
noncomputable def treeMass (p : PMF ℕ) (n : ℕ) (E : Set (List ℕ)) : ℝ := by
  classical
  exact ∑ x ∈ (Finset.Nat.antidiagonalTuple n (n - 1)).filter
    (fun x => IsTreeWord (List.ofFn x) ∧ List.ofFn x ∈ E), wordWeight p (List.ofFn x)

/-- The conditional probability of seeing at least one complete fringe copy of `τ`, root and
child order ignored, is its size-`n` event mass divided by the size-`n` mass. This denotes a
conditional law only at positive-mass sizes; at all other sizes the ratio is zero by convention.

Sources: Bienvenu and Steel (2024), §3.1.2 and Theorem 12,
https://doi.org/10.1007/s11538-024-01316-x. -/
noncomputable def occurrenceProbability {V : Type*} (p : PMF ℕ) (τ : SimpleGraph V) (n : ℕ) : ℝ :=
  treeMass p n {w | Occurs τ w} / treeMass p n Set.univ

/-- If no rooting of the pattern has all out-degrees in the support of the offspring law `p`,
the probability of its fringe occurrence is zero at every size (including zero-mass sizes under
the zero convention). This direction needs no criticality or moment hypotheses.

Sources: Bienvenu and Steel (2024), Theorem 12(i), https://doi.org/10.1007/s11538-024-01316-x. -/
theorem occurrenceProbability_eq_zero {V : Type*} {p : PMF ℕ} {τ : SimpleGraph V}
    (hτ : ¬ Realizable p τ) (n : ℕ) : occurrenceProbability p τ n = 0 := by
  classical
  suffices h : treeMass p n {w | Occurs τ w} = 0 by simp [occurrenceProbability, h]
  unfold treeMass
  apply Finset.sum_eq_zero
  intro x hx
  obtain ⟨u, hu, e, hin⟩ := (Finset.mem_filter.mp hx).2.2
  by_contra hw
  apply hτ ⟨u, hu, e, ?_⟩
  intro d hd
  exact (weight_ne_zero_iff _ _).1 hw d (hin.subset hd)

/-- For an offspring distribution `p` and size `n`, `n` times the size-`n` tree mass equals the
product weight of all length-`n` offspring tuples whose sum plus one is `n`. This is the
one-ancestor Kemperman (Otter–Dwass) identity, including `0 = 0` at size zero.

Sources: Janson (2012), Corollary 15.4 and Theorem 15.5, https://doi.org/10.1214/11-PS188. -/
theorem mul_treeMass_eq_bridgeWeight (p : PMF ℕ) (n : ℕ) :
    (n : ℝ) * treeMass p n Set.univ =
      MathlibExt.Probability.GaltonWatson.walkWeight (fun d => (p d).toReal) 1 n := by
  classical
  have h : treeMass p n Set.univ =
      MathlibExt.Probability.GaltonWatson.hittingWeight (fun d => (p d).toReal) 1 n := by
    simp only [treeMass, Set.mem_univ, and_true, isTreeWord_ofFn_iff, wordWeight,
      List.map_ofFn, List.prod_ofFn, Function.comp_apply,
      MathlibExt.Probability.GaltonWatson.hittingWeight]
  rw [h]
  simpa only [Nat.cast_one, one_mul] using
    MathlibExt.Probability.GaltonWatson.natCast_mul_hittingWeight (fun d => (p d).toReal) 1 n

end GaltonWatsonPattern
