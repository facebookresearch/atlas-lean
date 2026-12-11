/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Enumerative.CollessIndex
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Major and minor subtree-size sums

The two coordinates count the leaves on the larger and the smaller side, respectively,
with one contribution per inner vertex. A single bottom-up pass computes them together.
Ties require no choice. Labels and the order in which children are drawn do not affect the sums.

## References

* L. Knüver and M. Fischer, *Revealing the building blocks of tree balance: fundamental units
  of the Sackin and Colless Indices*, https://doi.org/10.1007/s00026-026-00860-8.
-/

@[expose] public section

namespace MathlibExt.Biology.Phylogenetics.TreeCount.PlaneTree

variable {α β : Type*}

/-- For a finite rooted binary tree, return the leaf count, the sum of larger child leaf counts
and the sum of smaller child leaf counts. A leaf gives `(1, 0, 0)`; a fork adds the two child
profiles and contributes the maximum and minimum of their counts. Each vertex is visited once.

Sources: Knüver and Fischer, §2.1 and Propositions 6–8, 10–12, doi:10.1007/s00026-026-00860-8. -/
def subtreeProfile : PlaneTree α → ℕ × ℕ × ℕ
  | .leaf _ => (1, 0, 0)
  | .node l r =>
    let (a, x, u) := subtreeProfile l
    let (b, y, v) := subtreeProfile r
    (a + b, x + y + max a b, u + v + min a b)

private theorem profile_count (t : PlaneTree α) : t.subtreeProfile.1 = t.leaves.card := by
  induction t with
  | leaf a => simp [subtreeProfile, leaves]
  | node l r hl hr => simpa [subtreeProfile, leaves] using congrArg₂ (· + ·) hl hr

/-- For a finite rooted binary tree, the major sum is the sum, over all inner vertices, of the
larger of the two child leaf counts; the empty sum for a leaf is zero.

Sources: Knüver and Fischer, §2.1, doi:10.1007/s00026-026-00860-8. -/
def majorSum (t : PlaneTree α) : ℕ := t.subtreeProfile.2.1

/-- For a finite rooted binary tree, the minor sum is the sum, over all inner vertices, of the
smaller of the two child leaf counts; the empty sum for a leaf is zero.

Sources: Knüver and Fischer, §2.1, doi:10.1007/s00026-026-00860-8. -/
def minorSum (t : PlaneTree α) : ℕ := t.subtreeProfile.2.2

private theorem major_node (l r : PlaneTree α) : (node l r).majorSum =
    l.majorSum + r.majorSum + max l.leaves.card r.leaves.card := by
  simp [majorSum, subtreeProfile, profile_count]

private theorem minor_node (l r : PlaneTree α) : (node l r).minorSum =
    l.minorSum + r.minorSum + min l.leaves.card r.leaves.card := by
  simp [minorSum, subtreeProfile, profile_count]

/-- For a finite rooted binary tree the Sackin index sums the numbers of descendant leaves of
all inner vertices. A leaf contributes zero, and a fork contributes its entire leaf count.

Sources: Knüver and Fischer, §2.1 (internal-vertex formula), doi:10.1007/s00026-026-00860-8. -/
def sackinIndex : PlaneTree α → ℕ
  | .leaf _ => 0
  | .node l r => sackinIndex l + sackinIndex r + (l.leaves.card + r.leaves.card)

/-- On any finite rooted binary tree, Sackin is the sum of the major and minor sums; Colless
plus the minor sum is the major sum. Hence the difference Colless minus Sackin is signed.

Sources: Knüver and Fischer, §2.1, doi:10.1007/s00026-026-00860-8. -/
theorem sackin_colless_decomposition (t : PlaneTree α) :
    t.sackinIndex = t.majorSum + t.minorSum ∧ t.collessIndex + t.minorSum = t.majorSum := by
  induction t with
  | leaf a => exact ⟨rfl, rfl⟩
  | node l r hl hr =>
    rw [sackinIndex, collessIndex_node, major_node, minor_node]
    rcases le_total l.leaves.card r.leaves.card with h | h
    · rw [Nat.dist_eq_sub_of_le h, max_eq_right h, min_eq_left h]; omega
    · rw [Nat.dist_eq_sub_of_le_right h, max_eq_left h, min_eq_right h]; omega

/-- For any finite rooted binary tree, Colless is the major sum minus the minor sum, and the
signed differences Colless minus Sackin and Sackin minus Colless equal minus and plus twice
the minor sum, respectively.

Sources: Knüver and Fischer, §2.1, Lemma 1 and Remark 1, doi:10.1007/s00026-026-00860-8. -/
theorem subtreeSum_differences (t : PlaneTree α) :
    t.collessIndex = t.majorSum - t.minorSum ∧
    (t.collessIndex : ℤ) - t.sackinIndex = -2 * t.minorSum ∧
    (t.sackinIndex : ℤ) - t.collessIndex = 2 * t.minorSum := by
  have := sackin_colless_decomposition t
  omega

/-- Relabeling the leaves of a finite rooted binary tree by any function preserves both sums.

Sources: Knüver and Fischer, §2.1 (tree shapes), doi:10.1007/s00026-026-00860-8. -/
theorem subtreeProfile_relabel (t : PlaneTree α) (f : α → β) :
    (t.relabel f).subtreeProfile = t.subtreeProfile := by
  induction t with
  | leaf a => rfl
  | node l r hl hr => simp only [relabel, subtreeProfile, hl, hr]

/-- On finite rooted binary trees, interchanging the children of any inner vertex preserves
all three profile coordinates, so the statistics do not depend on a planar drawing.

Sources: Knüver and Fischer, §2.1 (tree shapes), doi:10.1007/s00026-026-00860-8. -/
theorem Swap.subtreeProfile_eq {s t : PlaneTree α} (h : Swap s t) :
    s.subtreeProfile = t.subtreeProfile := by
  induction h with
  | root l r => simp only [subtreeProfile, add_comm, max_comm, min_comm]
  | left r _ ih => simp only [subtreeProfile, ih]
  | right l _ ih => simp only [subtreeProfile, ih]

/-- A finite rooted binary tree is a caterpillar if every inner vertex has a leaf child.
This includes a singleton; the clade of a child has one leaf precisely when it is a leaf.

Sources: Knüver and Fischer, §2.1 and Proposition 2, doi:10.1007/s00026-026-00860-8. -/
def IsCaterpillar : PlaneTree α → Prop
  | .leaf _ => True
  | .node l r => (l.leaves.card = 1 ∨ r.leaves.card = 1) ∧ IsCaterpillar l ∧ IsCaterpillar r

private theorem card_pos (t : PlaneTree α) : 0 < t.leaves.card :=
  Nat.pos_of_ne_zero fun h => t.leaves_ne_zero (Multiset.card_eq_zero.mp h)

/-- For any finite rooted binary tree with `n` leaves the minor sum is at least `n − 1`;
equality holds exactly on caterpillars, including the one-leaf tree.

Sources: Knüver and Fischer, Proposition 2, doi:10.1007/s00026-026-00860-8. -/
theorem minorSum_caterpillar (t : PlaneTree α) :
    t.leaves.card - 1 ≤ t.minorSum ∧ (t.minorSum = t.leaves.card - 1 ↔ t.IsCaterpillar) := by
  induction t with
  | leaf a => decide +revert
  | node l r hl hr =>
    simp only [minor_node, leaves, Multiset.card_add, IsCaterpillar, ← hl.2, ← hr.2]
    have := card_pos l
    have := card_pos r
    omega

/-- For any finite rooted binary tree with `n` leaves, the major sum is at most `n(n−1)/2`,
with equality exactly on caterpillars. The formula includes `n = 1`.

Sources: Knüver and Fischer, Theorem 4, doi:10.1007/s00026-026-00860-8. -/
theorem majorSum_caterpillar (t : PlaneTree α) :
    t.majorSum ≤ t.leaves.card * (t.leaves.card - 1) / 2 ∧
    (t.majorSum = t.leaves.card * (t.leaves.card - 1) / 2 ↔ t.IsCaterpillar) := by
  suffices h : ∀ s : PlaneTree α, 2 * s.majorSum + s.leaves.card ≤ s.leaves.card ^ 2 ∧
      (2 * s.majorSum + s.leaves.card = s.leaves.card ^ 2 ↔ s.IsCaterpillar) by
    have ht := h t
    have hp := card_pos t
    have he : t.leaves.card * (t.leaves.card - 1) + t.leaves.card = t.leaves.card ^ 2 := by
      rw [Nat.mul_sub, Nat.mul_one, sq]; exact Nat.sub_add_cancel (by nlinarith)
    have hd : t.leaves.card * (t.leaves.card - 1) % 2 = 0 := by
      rw [Nat.mul_mod]; omega
    omega
  intro s
  induction s with
  | leaf a => simp [majorSum, subtreeProfile, leaves, IsCaterpillar]
  | node l r hl hr =>
    simp only [major_node, leaves, Multiset.card_add, IsCaterpillar, ← hl.2, ← hr.2]
    have hpos := card_pos l
    have hq := card_pos r
    generalize l.leaves.card = a at *
    generalize r.leaves.card = b at *
    have hprod : max a b ≤ a * b := by
      rcases le_total a b with h | h
      · rw [max_eq_right h]; nlinarith only [Nat.mul_le_mul_right b hpos]
      · rw [max_eq_left h]; nlinarith only [Nat.mul_le_mul_left a hq]
    have heq : max a b = a * b ↔ a = 1 ∨ b = 1 := by
      rcases le_total a b with h | h
      · rw [max_eq_right h]; constructor
        · intro e; by_contra! hn; nlinarith only [e, Nat.mul_le_mul_right b (show 2 ≤ a by omega), hq]
        · rintro (rfl | rfl) <;> simp_all
      · rw [max_eq_left h]; constructor
        · intro e; by_contra! hn; nlinarith only [e, Nat.mul_le_mul_left a (show 2 ≤ b by omega), hpos]
        · rintro (rfl | rfl) <;> simp_all
    rw [← heq, add_sq]
    constructor
    · nlinarith only [hl.1, hr.1, hprod]
    · constructor
      · intro e
        exact ⟨by nlinarith only [e, hl.1, hr.1, hprod],
          by nlinarith only [e, hl.1, hr.1, hprod], by nlinarith only [e, hl.1, hr.1, hprod]⟩
      · rintro ⟨h, il, ir⟩; nlinarith only [h, il, ir]

end MathlibExt.Biology.Phylogenetics.TreeCount.PlaneTree
