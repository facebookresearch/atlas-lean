/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.Vector
public import Mathlib.Data.List.Infix
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount
import MathlibExt.Combinatorics.Lists.RaneyCycleLemma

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

Sources: Janson (2012), §14, (14.3), https://doi.org/10.1214/11-PS188. -/
def balance (w : List ℕ) : ℤ := (w.sum : ℤ) - w.length

private theorem balance_append (u v : List ℕ) : balance (u ++ v) = balance u + balance v := by
  simp only [balance, List.sum_append, List.length_append, Nat.cast_add]
  omega

private theorem balance_cons (d : ℕ) (w : List ℕ) : balance (d :: w) = d - 1 + balance w := by
  simp only [balance, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
  omega

/-- A list of natural out-degrees, read in preorder, codes one rooted ordered tree when its
balance ends at `-1` and every proper prefix has nonnegative balance. The empty list is excluded.

Sources: Janson (2012), Lemma 14.2, https://doi.org/10.1214/11-PS188. -/
def IsTreeWord (w : List ℕ) : Prop :=
  balance w = -1 ∧ ∀ k : Fin w.length, 0 ≤ balance (w.take k.val)

/-- If two preorder offspring words each code one tree and the first is a prefix of the second,
they are equal: the first visit to balance `-1` marks the end of the entire subtree.

Sources: Janson (2012), Lemma 14.2 and proof of Theorem 7.12 in §16,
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

Sources: Janson (2012), §14, the depth-first degree sequence, https://doi.org/10.1214/11-PS188. -/
def binaryDegrees {α : Type*} : MathlibExt.Biology.Phylogenetics.TreeCount.PlaneTree α → List ℕ
  | .leaf _ => [0]
  | .node l r => 2 :: (binaryDegrees l ++ binaryDegrees r)

/-- The preorder offspring word of every finite ordered full binary tree has terminal balance
`-1` and nonnegative balance on every proper prefix, independently of its leaf labels.

Sources: Janson (2012), Lemma 14.2, https://doi.org/10.1214/11-PS188. -/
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

Sources: Janson (2012), §16, proof of Theorem 7.12, https://doi.org/10.1214/11-PS188. -/
def reaches (w : List ℕ) (i j : ℕ) : Prop :=
  i ≤ j ∧ ∀ k : Fin (j - i), 0 ≤ balance ((w.drop i).take (k.val + 1))

/-- On the positions of a tree word `w`, the undirected tree joins a vertex to each child.
Position `i` is an ancestor of `j ≥ i` when the exploration starting at `i` still has a pending
vertex after each of the first `1,…,j-i` steps. The parent is the last strict ancestor in preorder.
The same formula defines a graph for other words, without claiming it is a tree.

Sources: Janson (2012), Lemma 14.2 and §16 (fringe-subtree coding),
https://doi.org/10.1214/11-PS188; the parent formula is derived from this coding. -/
def wordGraph (w : List ℕ) : SimpleGraph (Fin w.length) :=
  SimpleGraph.fromRel fun i j => i < j ∧ reaches w i j ∧
    ∀ k : Fin w.length, i < k → k < j → ¬ reaches w k j

/-- The (unrooted, unordered) finite pattern `τ` occurs in a host tree word `w` when a contiguous
block `u` is itself a complete tree word and its undirected tree is isomorphic to `τ`. For a valid
host this selects a vertex with all its descendants, not an arbitrary subgraph.

Sources: Bienvenu and Steel (2024), Theorem 12, https://doi.org/10.1007/s11538-024-01316-x;
Janson (2012), §16, proof of Theorem 7.12, https://doi.org/10.1214/11-PS188 (fringe convention). -/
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

/-- At size `n`, sum the ordered tree weights satisfying the event `E`. Words are indexed by
length-`n` vectors of degrees less than `n`: every tree word of length `n` has degree sum `n-1`.
With `E = Set.univ` this is the probability of total progeny `n`.

Sources: Bienvenu and Steel (2024), §3.1.2, https://doi.org/10.1007/s11538-024-01316-x;
Janson (2012), §14, https://doi.org/10.1214/11-PS188. -/
noncomputable def treeMass (p : PMF ℕ) (n : ℕ) (E : Set (List ℕ)) : ℝ := by
  classical
  exact ∑ v : List.Vector (Fin n) n, let w := v.val.map Fin.val
    if IsTreeWord w ∧ w ∈ E then wordWeight p w else 0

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
  intro v _
  dsimp only
  split_ifs with h
  · obtain ⟨u, hu, e, hin⟩ := h.2
    by_contra hw
    apply hτ ⟨u, hu, e, ?_⟩
    intro d hd
    exact (weight_ne_zero_iff _ _).1 hw d (hin.subset hd)
  · rfl

private theorem sum_steps (w : List ℕ) : (w.map (fun (d : ℕ) => (d : ℤ) - 1)).sum = balance w := by
  induction w with
  | nil => rfl
  | cons d w ih => simp only [List.map_cons, List.sum_cons, balance_cons, ih]

private theorem balance_rotate (w : List ℕ) (r : ℕ) : balance (w.rotate r) = balance w := by
  simp [balance, (w.rotate_perm r).sum_eq]

private theorem weight_rotate (p : PMF ℕ) (w : List ℕ) (r : ℕ) :
    wordWeight p (w.rotate r) = wordWeight p w :=
  ((w.rotate_perm r).map _).prod_eq

/-- When the sum of the out-degrees is one less than the word length, exactly one cyclic cut
(indexed by positions, not by distinct strings) is a preorder tree word.

Sources: Janson (2012), Corollary 14.4, https://doi.org/10.1214/11-PS188. -/
theorem existsUnique_treeWord_rotate (w : List ℕ) (hw : balance w = -1) :
    ∃! r : Fin w.length, IsTreeWord (w.rotate r.val) := by
  let a := w.map (fun (d : ℕ) => (d : ℤ) - 1)
  have ha : a.length = w.length := by simp [a]
  have hp (r t : ℕ) : ((a.rotate r).take t).sum = balance ((w.rotate r).take t) := by
    rw [← sum_steps, List.map_take, List.map_rotate]
  obtain ⟨r, hr, uniq⟩ := MetaMathlibExt.raney_cycle_lemma_sum_neg_one_general a
    ((sum_steps w).trans hw)
  refine ⟨r.cast ha, ⟨(balance_rotate _ _).trans hw, ?_⟩, ?_⟩
  · intro k
    rw [← hp]
    exact hr _ (by simpa [ha] using k.isLt)
  · rintro s ⟨-, hs⟩
    have he := uniq (s.cast ha.symm) (fun t ht => by
      rw [hp]
      exact hs ⟨t, by simpa [ha] using ht⟩)
    exact Fin.ext (congrArg (@Fin.val a.length) he)

private def rotateVector {n : ℕ} (r : Fin n) : Equiv.Perm (List.Vector (Fin n) n) where
  toFun v := ⟨v.val.rotate r.val, by simp⟩
  invFun v := ⟨v.val.rotate (n - r.val), by simp⟩
  left_inv v := Subtype.ext (by
    change (v.val.rotate r.val).rotate (n - r.val) = v.val
    rw [List.rotate_rotate, show r.val + (n - r.val) = n by omega]
    simpa only [v.2] using List.rotate_length v.val)
  right_inv v := Subtype.ext (by
    change (v.val.rotate (n - r.val)).rotate r.val = v.val
    rw [List.rotate_rotate, Nat.sub_add_cancel r.isLt.le]
    simpa only [v.2] using List.rotate_length v.val)

/-- For an offspring law `p` and size `n`, `n` times the total mass of size-`n` trees equals the
total product weight of length-`n` words of net balance `-1`. For positive `n` this gives the
one-ancestor Kemperman (Otter–Dwass) formula, since such words have sum `n-1` and all degrees
less than `n`. At `n = 0` both sides are zero.

Sources: Janson (2012), Theorem 14.5, https://doi.org/10.1214/11-PS188. -/
theorem mul_treeMass_eq_bridgeWeight (p : PMF ℕ) (n : ℕ) :
    (n : ℝ) * treeMass p n Set.univ =
      ∑ v : List.Vector (Fin n) n, let w := v.val.map Fin.val
        if balance w = -1 then wordWeight p w else 0 := by
  classical
  let f (w : List ℕ) : ℝ := if IsTreeWord w then wordWeight p w else 0
  have hmass : treeMass p n Set.univ = ∑ v : List.Vector (Fin n) n, f (v.val.map Fin.val) := by
    simp [treeMass, f]
  calc
    _ = ∑ _r : Fin n, ∑ v : List.Vector (Fin n) n, f (v.val.map Fin.val) := by
      simp [hmass]
    _ = ∑ r : Fin n, ∑ v : List.Vector (Fin n) n, f ((v.val.map Fin.val).rotate r.val) := by
      apply Finset.sum_congr rfl
      intro r _
      have he := Equiv.sum_comp (rotateVector r)
        (fun v : List.Vector (Fin n) n => f (v.val.map Fin.val))
      change (∑ v : List.Vector (Fin n) n, f ((v.val.rotate r.val).map Fin.val)) =
        ∑ v : List.Vector (Fin n) n, f (v.val.map Fin.val) at he
      simpa only [List.map_rotate] using he.symm
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      let w := v.val.map Fin.val
      change (∑ r : Fin n, f (w.rotate r.val)) = if balance w = -1 then wordWeight p w else 0
      have hlen : w.length = n := by simp [w]
      by_cases hw : balance w = -1
      · obtain ⟨j, hj, hu⟩ := existsUnique_treeWord_rotate w hw
        rw [ite_eq_left hw, Finset.sum_eq_single (j.cast hlen)]
        · change (if IsTreeWord (w.rotate j.val) then wordWeight p (w.rotate j.val) else 0) = _
          simpa only [ite_eq_left hj] using weight_rotate p w j.val
        · intro b _ hb
          have hn : ¬ IsTreeWord (w.rotate b.val) := fun h =>
            hb (Fin.ext (congrArg (@Fin.val w.length) (hu (b.cast hlen.symm) h)))
          simp [f, hn]
        · simp
      · rw [ite_eq_right hw]
        apply Finset.sum_eq_zero
        intro b _
        have hn : ¬ IsTreeWord (w.rotate b.val) := fun h =>
          hw ((balance_rotate w b.val).symm.trans h.1)
        simp [f, hn]

end GaltonWatsonPattern
