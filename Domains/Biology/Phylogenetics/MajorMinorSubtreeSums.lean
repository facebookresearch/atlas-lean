/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Enumerative.CollessIndex
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import MathlibExt.NumberTheory.Digits.BinaryDigitSum
public import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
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

/-- Evaluate a finite rooted binary tree's profile and count one visit per vertex. A leaf returns
`((1, 0, 0), 1)`. A fork evaluates each child once, adds their profiles with the larger and smaller
leaf counts as contributions to the two sums, and adds one to the combined visit count.

Sources: Knüver and Fischer, §2.1 and Propositions 6 and 10, doi:10.1007/s00026-026-00860-8.
The visit counter instruments the computation here. -/
def subtreeProfileWithVisits : PlaneTree α → (ℕ × ℕ × ℕ) × ℕ
  | .leaf _ => ((1, 0, 0), 1)
  | .node l r =>
    let ((a, x, u), i) := subtreeProfileWithVisits l
    let ((b, y, v), j) := subtreeProfileWithVisits r
    ((a + b, x + y + max a b, u + v + min a b), i + j + 1)

/-- For a finite rooted binary tree, return the leaf count, the sum of larger child leaf counts
and the sum of smaller child leaf counts, by taking the profile from the counted traversal.
A leaf gives `(1, 0, 0)`; a fork contributes the maximum and minimum of the child counts.

Sources: Knüver and Fischer, §2.1 and Propositions 6–8, 10–12, doi:10.1007/s00026-026-00860-8. -/
def subtreeProfile (t : PlaneTree α) : ℕ × ℕ × ℕ := t.subtreeProfileWithVisits.1

private theorem profile_leaf (a : α) : (leaf a).subtreeProfile = (1, 0, 0) := rfl

private theorem profile_node (l r : PlaneTree α) : (node l r).subtreeProfile =
    let a := l.subtreeProfile
    let b := r.subtreeProfile
    (a.1 + b.1, a.2.1 + b.2.1 + max a.1 b.1, a.2.2 + b.2.2 + min a.1 b.1) := rfl

private theorem profile_count (t : PlaneTree α) : t.subtreeProfile.1 = t.leaves.card := by
  induction t with
  | leaf a => rfl
  | node l r hl hr => simp only [profile_node, leaves, Multiset.card_add, hl, hr]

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
  simp [majorSum, profile_node, profile_count]

private theorem minor_node (l r : PlaneTree α) : (node l r).minorSum =
    l.minorSum + r.minorSum + min l.leaves.card r.leaves.card := by
  simp [minorSum, profile_node, profile_count]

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
  | node l r hl hr => simp only [relabel, profile_node, hl, hr]

/-- On finite rooted binary trees, interchanging the children of any inner vertex preserves
all three profile coordinates, so the statistics do not depend on a planar drawing.

Sources: Knüver and Fischer, §2.1 (tree shapes), doi:10.1007/s00026-026-00860-8. -/
theorem Swap.subtreeProfile_eq {s t : PlaneTree α} (h : Swap s t) :
    s.subtreeProfile = t.subtreeProfile := by
  induction h with
  | root l r => simp only [profile_node, add_comm, max_comm, min_comm]
  | left r _ ih => simp only [profile_node, ih]
  | right l _ ih => simp only [profile_node, ih]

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
  | leaf a => simp [minorSum, profile_leaf, leaves, IsCaterpillar]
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
      rcases Nat.mod_two_eq_zero_or_one t.leaves.card with h | h
      · simp [Nat.mul_mod, h]
      · have h' : (t.leaves.card - 1) % 2 = 0 := by omega
        simp [Nat.mul_mod, h']
    rw [← ht.2]
    omega
  intro s
  induction s with
  | leaf a => simp [majorSum, profile_leaf, leaves, IsCaterpillar]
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
        · intro e
          by_contra! hn
          nlinarith only [e, Nat.mul_le_mul_right b (show 2 ≤ a by omega), hq]
        · rintro (rfl | rfl) <;> simp_all
          omega
      · rw [max_eq_left h]; constructor
        · intro e
          by_contra! hn
          nlinarith only [e, Nat.mul_le_mul_left a (show 2 ≤ b by omega), hpos]
        · rintro (rfl | rfl) <;> simp_all
          omega
    rw [← heq, add_sq]
    constructor
    · nlinarith only [hl.1, hr.1, hprod]
    · constructor
      · intro e
        exact ⟨by nlinarith only [e, hl.1, hr.1, hprod],
          by nlinarith only [e, hl.1, hr.1, hprod], by nlinarith only [e, hl.1, hr.1, hprod]⟩
      · rintro ⟨h, il, ir⟩; nlinarith only [h, il, ir]

open Finset

-- Count all set bits in the half-open interval [0,n). This is the sharp minor-sum bound.
private def bitsBelow (n : ℕ) : ℕ := ∑ i ∈ range n, (Nat.digits 2 i).sum

private theorem bits_succ (n : ℕ) : bitsBelow (n + 1) = bitsBelow n + (Nat.digits 2 n).sum :=
  sum_range_succ _ _

private theorem weight_even (n : ℕ) : (Nat.digits 2 (2 * n)).sum = (Nat.digits 2 n).sum := by
  cases n with
  | zero => rfl
  | succ n => simp

private theorem bits_even (n : ℕ) : bitsBelow (2 * n) = 2 * bitsBelow n + n := by
  induction n with
  | zero => simp [bitsBelow]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, bits_succ, bits_succ (2 * n),
      MetaMathlibExt.hammingWeight_succ_of_even _ (even_two_mul n), weight_even, ih, bits_succ]
    omega

private theorem bits_odd (n : ℕ) : bitsBelow (2 * n + 1) = bitsBelow n + bitsBelow (n + 1) + n := by
  rw [bits_succ, bits_even, weight_even, bits_succ]; omega

-- Divide both arguments by two. For two odd arguments combine the two crossed pairs;
-- when the arguments are equal, the even recurrence gives equality directly.
private theorem bits_join (a b : ℕ) :
    bitsBelow a + bitsBelow b + min a b ≤ bitsBelow (a + b) := by
  by_cases ha : a = 0
  · simp [ha, bitsBelow]
  by_cases hb : b = 0
  · simp [hb, bitsBelow]
  by_cases he : a = b
  · subst b; rw [min_self, ← two_mul, ← two_mul a, bits_even]
  obtain ⟨x, hx | hx⟩ : ∃ x, a = 2 * x ∨ a = 2 * x + 1 := ⟨a / 2, by omega⟩
  all_goals obtain ⟨y, hy | hy⟩ : ∃ y, b = 2 * y ∨ b = 2 * y + 1 := ⟨b / 2, by omega⟩
  · rw [hx, hy, show 2 * x + 2 * y = 2 * (x + y) by omega, bits_even, bits_even, bits_even]
    have := bits_join x y; omega
  · rw [hx, hy, show 2 * x + (2 * y + 1) = 2 * (x + y) + 1 by omega,
      bits_even, bits_odd, bits_odd]
    have := bits_join x y
    have h := bits_join x (y + 1)
    rw [← Nat.add_assoc] at h; omega
  · rw [hx, hy, show 2 * x + 1 + 2 * y = 2 * (x + y) + 1 by omega,
      bits_odd, bits_even, bits_odd]
    have := bits_join x y
    have h := bits_join (x + 1) y
    rw [show x + 1 + y = x + y + 1 by omega] at h; omega
  · rw [hx, hy, show 2 * x + 1 + (2 * y + 1) = 2 * (x + y + 1) by omega,
      bits_odd, bits_odd, bits_even]
    have h := bits_join (x + 1) y
    have h' := bits_join x (y + 1)
    rw [show x + 1 + y = x + y + 1 by omega] at h
    rw [← Nat.add_assoc] at h'; omega
termination_by a + b
decreasing_by all_goals omega

private theorem bits_shift (k r : ℕ) (hr : r ≤ 2 ^ k) :
    bitsBelow (2 ^ k + r) = bitsBelow (2 ^ k) + bitsBelow r + r := by
  induction r with
  | zero => simp [bitsBelow]
  | succ r ih =>
    rw [← Nat.add_assoc, bits_succ, MetaMathlibExt.hammingWeight_two_pow_add k r (by omega),
      ih (by omega), bits_succ]; omega

private theorem bits_pow (k : ℕ) : 2 * bitsBelow (2 ^ k) = 2 ^ k * k :=
  MetaMathlibExt.two_mul_sum_hammingWeight_range_two_pow k

-- Reflection in a dyadic endpoint complements each bit in a block of fixed width.
private theorem bits_reflect (k u : ℕ) (hu : u ≤ 2 ^ k) :
    bitsBelow (2 ^ k - u) + u * k = bitsBelow (2 ^ k) + bitsBelow u := by
  induction k generalizing u with
  | zero =>
    rw [pow_zero] at hu
    obtain rfl | rfl : u = 0 ∨ u = 1 := by omega
    all_goals decide
  | succ k ih =>
    rw [pow_succ] at hu ⊢
    rw [show 2 ^ k * 2 = 2 ^ k + 2 ^ k by omega, bits_shift k _ le_rfl]
    by_cases h : u ≤ 2 ^ k
    · rw [show 2 ^ k + 2 ^ k - u = 2 ^ k + (2 ^ k - u) by omega,
        bits_shift k _ (Nat.sub_le _ _), Nat.mul_succ]
      have := ih u h; omega
    · let r := u - 2 ^ k
      have hr : r ≤ 2 ^ k := by dsimp [r]; omega
      have he : u = 2 ^ k + r := by dsimp [r]; omega
      rw [he, show 2 ^ k + 2 ^ k - (2 ^ k + r) = 2 ^ k - r by omega,
        bits_shift k r hr, Nat.mul_succ, Nat.add_mul]
      have := bits_pow k
      have := ih r hr
      omega

private theorem minor_bound (t : PlaneTree α) : t.minorSum ≤ bitsBelow t.leaves.card := by
  induction t with
  | leaf a => exact Nat.zero_le _
  | node l r hl hr =>
    simp only [minor_node, leaves, Multiset.card_add]
    have := bits_join l.leaves.card r.leaves.card; omega

private theorem sackin_line (k : ℕ) (t : PlaneTree α) :
    (k + 1) * t.leaves.card ≤ t.sackinIndex + 2 ^ k := by
  induction k generalizing t with
  | zero => cases t <;> simp [leaves, sackinIndex]; omega
  | succ k ih =>
    cases t with
    | leaf a => simpa [leaves, sackinIndex] using (Nat.lt_two_pow_self : k + 1 < 2 ^ (k + 1))
    | node l r =>
      simp only [leaves, Multiset.card_add, sackinIndex, pow_succ, Nat.succ_mul,
        Nat.mul_add] at ih ⊢
      have := ih l
      have := ih r
      omega

private theorem bits_halves (n : ℕ) :
    bitsBelow n = bitsBelow (n / 2) + bitsBelow ((n + 1) / 2) + n / 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [show (n + 1) / 2 = n / 2 by omega, ← two_mul]
    have h' := bits_even (n / 2)
    rwa [show 2 * (n / 2) = n by omega] at h'
  · have := bits_odd (n / 2)
    rwa [show 2 * (n / 2) + 1 = n by omega, ← show (n + 1) / 2 = n / 2+1 by omega] at this

-- Construct a tree by halving the leaf count. It simultaneously attains both estimates.
private theorem attainable (a : α) (k n : ℕ) (lo : 2 ^ k ≤ n) (hi : n ≤ 2 ^ (k + 1)) :
    ∃ t : PlaneTree α, t.leaves.card = n ∧ t.minorSum = bitsBelow n ∧
      t.sackinIndex + 2 ^ (k + 1) = (k + 2) * n := by
  induction k generalizing n with
  | zero =>
    obtain rfl | rfl : n = 1 ∨ n = 2 := by norm_num at lo hi; omega
    · exact ⟨leaf a, rfl, rfl, rfl⟩
    · exact ⟨node (leaf a) (leaf a), rfl, rfl, rfl⟩
  | succ k ih =>
    have hlo := lo
    have hhi := hi
    simp only [pow_succ] at hlo hhi
    obtain ⟨l, hl, ml, sl⟩ := ih (n / 2) (by omega) (by rw [pow_succ]; omega)
    obtain ⟨r, hr, mr, sr⟩ := ih ((n + 1) / 2) (by omega) (by rw [pow_succ]; omega)
    refine ⟨node l r, ?_, ?_, ?_⟩
    · simp only [leaves, Multiset.card_add, hl, hr]; omega
    · rw [minor_node, ml, mr, hl, hr, min_eq_left (by omega), ← bits_halves]
    · rw [sackinIndex, hl, hr, pow_succ (2 : ℕ) (k + 1), Nat.succ_mul]
      have he : (k + 2) * (n / 2) + (k + 2) * ((n + 1) / 2) = (k + 2) * n := by
        rw [← Nat.mul_add]; congr 1; omega
      omega

private def firstLabel : PlaneTree α → α
  | .leaf a => a
  | .node l _ => firstLabel l

/-- A statistic reaches its minimum at a finite rooted binary tree when no tree with the same
number of leaves has a smaller value. The comparison allows all leaf labels and child orders.

Sources: Knüver and Fischer, §2.1, doi:10.1007/s00026-026-00860-8. -/
def Minimizes {γ : Type*} [LE γ] (f : PlaneTree α → γ) (t : PlaneTree α) : Prop :=
  ∀ u, u.leaves.card = t.leaves.card → f t ≤ f u

private theorem optima (t : PlaneTree α) (k : ℕ) (lo : 2 ^ k ≤ t.leaves.card)
    (hi : t.leaves.card ≤ 2 ^ (k + 1)) :
    (Minimizes collessIndex t ↔ t.minorSum = bitsBelow t.leaves.card ∧
      t.sackinIndex + 2 ^ (k + 1) = (k + 2) * t.leaves.card) ∧
    (Minimizes majorSum t ↔ Minimizes collessIndex t) := by
  obtain ⟨s, hs, ms, ss⟩ := attainable t.firstLabel k _ lo hi
  have hl : (k + 2) * t.leaves.card ≤ t.sackinIndex + 2 ^ (k + 1) := sackin_line (k + 1) t
  have hsle : s.sackinIndex ≤ t.sackinIndex := by omega
  have hm := minor_bound t
  have ht := sackin_colless_decomposition t
  have h := sackin_colless_decomposition s
  have key : Minimizes collessIndex t ↔ t.minorSum = bitsBelow t.leaves.card ∧
      t.sackinIndex + 2 ^ (k + 1) = (k + 2) * t.leaves.card := by
    constructor
    · intro hc
      have hc' := hc s hs
      have v : s.sackinIndex = t.sackinIndex ∧ s.minorSum = t.minorSum := by
        constructor <;> linarith only [hc', hsle, hm, ms, h.1, h.2, ht.1, ht.2]
      exact ⟨v.2.symm.trans ms, v.1 ▸ ss⟩
    · rintro ⟨e, e'⟩ u hu
      have h₁ := minor_bound u
      have h₂ : (k + 2) * t.leaves.card ≤ u.sackinIndex + 2 ^ (k + 1) := hu ▸ sackin_line (k + 1) u
      have h₃ := sackin_colless_decomposition u
      rw [hu] at h₁
      linarith only [e, e', h₁, h₂, ht.1, ht.2, h₃.1, h₃.2]
  refine ⟨key, ?_⟩
  rw [key]
  constructor
  · intro ha
    have ha' := ha s hs
    have v : s.sackinIndex = t.sackinIndex ∧ s.minorSum = t.minorSum := by
      constructor <;> linarith only [ha', hsle, hm, ms, h.1, ht.1]
    exact ⟨v.2.symm.trans ms, v.1 ▸ ss⟩
  · rintro ⟨e, e'⟩ u hu
    have h₁ := minor_bound u
    have h₂ : (k + 2) * t.leaves.card ≤ u.sackinIndex + 2 ^ (k + 1) := hu ▸ sackin_line (k + 1) u
    have h₃ := sackin_colless_decomposition u
    rw [hu] at h₁
    linarith only [e, e', h₁, h₂, ht.1, h₃.1]

private theorem within_band (n : ℕ) (hn : 0 < n) :
    2 ^ Nat.log 2 n ≤ n ∧ n ≤ 2 ^ (Nat.log 2 n + 1) :=
  ⟨Nat.pow_log_le_self 2 hn.ne', (Nat.lt_pow_succ_log_self one_lt_two n).le⟩

/-- Among finite rooted binary trees with the same positive leaf count, the trees minimizing
the major sum are exactly those minimizing the Colless index.

Sources: Knüver and Fischer, Proposition 9, doi:10.1007/s00026-026-00860-8. -/
theorem minimizes_majorSum_iff (t : PlaneTree α) :
    Minimizes majorSum t ↔ Minimizes collessIndex t :=
  let h := within_band _ (card_pos t)
  (optima t _ h.1 h.2).2

/-- The minimum of Colless minus Sackin at leaf count `n`, given by minus twice the total
binary digit sum below `n`. At zero the empty tree has both indices zero by convention.

Sources: Knüver and Fischer, Lemma 1 and Proposition 3, doi:10.1007/s00026-026-00860-8.
The binary digit-sum expression is derived here from the recurrence. -/
def minCollessSubSackin (n : ℕ) : ℤ := -2 * ((∑ i ∈ range n, (Nat.digits 2 i).sum : ℕ) : ℤ)

private theorem min_eq_bits (n : ℕ) : minCollessSubSackin n = -2 * (bitsBelow n : ℤ) := rfl

/-- With the empty-tree convention at zero, the minima `d` of Colless minus Sackin satisfy
`d(0) = d(1) = 0`, `d(2n) = 2d(n) − 2n` and `d(2n+1) = d(n+1) + d(n) − 2n` for every
natural number `n`. Proposition 3 states the recurrences for `n ≥ 1`; at `n = 0` they follow
from the initial values `d(0) = d(1) = 0`.

Sources: Knüver and Fischer, Proposition 3, doi:10.1007/s00026-026-00860-8. -/
theorem minCollessSubSackin_recurrence (n : ℕ) :
    minCollessSubSackin 0 = 0 ∧ minCollessSubSackin 1 = 0 ∧
    minCollessSubSackin (2 * n) = 2 * minCollessSubSackin n - 2 * n ∧
    minCollessSubSackin (2 * n + 1) =
      minCollessSubSackin (n + 1) + minCollessSubSackin n - 2 * n := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp only [min_eq_bits, bits_even, bits_odd,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] <;> ring

/-- Every finite rooted binary tree satisfies the lower bound for Colless minus Sackin;
the bound is attained by some tree of the same size and by every Colless minimizer of that size.

Sources: Knüver and Fischer, Theorem 2, doi:10.1007/s00026-026-00860-8. -/
theorem colless_sub_sackin_bound (t : PlaneTree α) :
    minCollessSubSackin t.leaves.card ≤ (t.collessIndex : ℤ) - t.sackinIndex ∧
    (Minimizes collessIndex t → (t.collessIndex : ℤ) - t.sackinIndex =
      minCollessSubSackin t.leaves.card) ∧
    ∃ u : PlaneTree α, u.leaves.card = t.leaves.card ∧
      (u.collessIndex : ℤ) - u.sackinIndex = minCollessSubSackin t.leaves.card := by
  obtain ⟨lo, hi⟩ := within_band _ (card_pos t)
  obtain ⟨u, hu, mu, _⟩ := attainable t.firstLabel _ _ lo hi
  have h := (optima t _ lo hi).1.mp
  have hm := minor_bound t
  simp only [min_eq_bits, (subtreeSum_differences t).2.1]
  exact ⟨by omega, fun hc => by rw [(h hc).1], u, hu, by rw [(subtreeSum_differences u).2.1, mu]⟩

private def triangle (p n : ℕ) : ℕ := min (n % p) (p - n % p)

private theorem triangles_shift (k r : ℕ) :
    ∑ i ∈ range k, triangle (2 ^ (i + 1)) (2 ^ k + r) =
      ∑ i ∈ range k, triangle (2 ^ (i + 1)) r := by
  apply sum_congr rfl
  intro i hi
  have hd := Nat.pow_dvd_pow 2 (show i + 1 ≤ k from mem_range.mp hi)
  simp [triangle, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd]

private theorem triangle_full (k n : ℕ) (hn : n ≤ 2 ^ k) :
    2 * bitsBelow n + ∑ i ∈ range k, triangle (2 ^ (i + 1)) n = n * k := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at hn
    obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    all_goals decide
  | succ k ih =>
    rw [sum_range_succ, Nat.mul_succ]
    have hp := Nat.two_pow_pos k
    rw [pow_succ] at hn
    by_cases h : n ≤ 2 ^ k
    · have ht : triangle (2 ^ (k + 1)) n = n := by
        simp only [triangle, pow_succ, Nat.mod_eq_of_lt (by omega : n < 2 ^ k * 2)]
        omega
      rw [ht]; have := ih n h; omega
    · let r := n - 2 ^ k
      have hr : r ≤ 2 ^ k := by dsimp [r]; omega
      have en : n = 2 ^ k + r := by dsimp [r]; omega
      have ht : triangle (2 ^ (k + 1)) n = 2 ^ k - r := by
        by_cases e : n = 2 ^ k * 2
        · simp [triangle, pow_succ, e]; omega
        · simp only [triangle, pow_succ, Nat.mod_eq_of_lt (by omega : n < 2 ^ k * 2)]; omega
      rw [ht, en, bits_shift k r hr, triangles_shift, Nat.add_mul]
      have := ih r hr
      have := bits_pow k
      omega

/-- For a positive leaf count `n`, put `h = ⌈log₂ n⌉`. The minimum of Colless minus Sackin is
`2^h − n(h+1)` plus the sum, for `j = 1,…,h−1`, of `2^j` times the distance from `n / 2^j`
to the nearest integer. At one leaf the sum is empty.

Sources: Knüver and Fischer, Theorem 2, doi:10.1007/s00026-026-00860-8. -/
theorem minCollessSubSackin_closed {n : ℕ} (hn : 0 < n) :
    let h := Nat.clog 2 n
    (minCollessSubSackin n : ℝ) = (∑ i ∈ range (h - 1),
      (2 : ℝ) ^ (i + 1) * |(n : ℝ) / 2 ^ (i + 1) - round ((n : ℝ) / 2 ^ (i + 1))|) +
      2 ^ h - n * (h + 1 : ℕ) := by
  dsimp only
  by_cases h1 : n = 1
  · subst n; norm_num [min_eq_bits, bitsBelow, Nat.clog_of_right_le_one]
  let k := Nat.clog 2 n - 1
  have hk : Nat.clog 2 n = k + 1 := by
    dsimp [k]; have := Nat.clog_pos one_lt_two (by omega : 1 < n); omega
  have hlo : 2 ^ k < n := Nat.pow_pred_clog_lt_self 2 (by omega)
  have hhi := Nat.le_pow_clog one_lt_two n
  rw [hk] at hhi ⊢
  have ht : triangle (2 ^ (k + 1)) n = 2 ^ (k + 1) - n := by
    by_cases e : n = 2 ^ (k + 1)
    · simp [e, triangle]
    · simp only [triangle, Nat.mod_eq_of_lt (by omega : n < 2 ^ (k + 1))]
      rw [pow_succ]; omega
  have h := triangle_full (k + 1) n hhi
  rw [sum_range_succ, ht] at h
  have eqn : 2 * bitsBelow n + ∑ i ∈ range k, triangle (2 ^ (i + 1)) n + 2 ^ (k + 1) =
      n * (k + 2) := by rw [show k + 2 = (k + 1) + 1 by rfl, Nat.mul_succ]; omega
  have he : ∀ i : ℕ, (2 : ℝ) ^ (i + 1) *
      |(n : ℝ) / 2 ^ (i + 1) - round ((n : ℝ) / 2 ^ (i + 1))| = triangle (2 ^ (i + 1)) n := by
    intro i
    have hp : ((2 ^ (i + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (i + 1) := by norm_cast
    rw [← hp, abs_sub_round_div_natCast_eq, ← triangle]
    field_simp
  simp only [Nat.add_sub_cancel, he, min_eq_bits, Int.cast_mul, Int.cast_neg,
    Int.cast_ofNat, Int.cast_natCast, ← Nat.cast_sum]
  have eqR : (2 : ℝ) * bitsBelow n + (∑ i ∈ range k, triangle (2 ^ (i + 1)) n : ℕ) +
      2 ^ (k + 1) = n * ((k + 2 : ℕ) : ℝ) := by exact_mod_cast eqn
  linarith

-- If the larger child exceeds the dyadic breakpoint p, shifting it down by p reduces
-- the question to strict superadditivity on two positive summands.
private theorem not_above_half (k a b : ℕ) (hb : 0 < b) (h : 2 ^ k < a)
    (hu : a + b ≤ 2 ^ k + 2 ^ k) : bitsBelow a + bitsBelow b + b < bitsBelow (a + b) := by
  let x := a - 2 ^ k
  have ea : a = 2 ^ k + x := by dsimp [x]; omega
  have hx : 0 < x := by dsimp [x]; omega
  rw [ea, Nat.add_assoc (2 ^ k) x b, bits_shift k x (by omega), bits_shift k (x + b) (by omega)]
  have := bits_join x b; omega

-- For n strictly above 2p, an optimal split with larger side strictly below 2p cannot
-- have its smaller side below p. Reflect the two missing intervals in p and use bits_join.
private theorem not_below_quarter (k a b : ℕ) (ha : a < 2 ^ (k + 1))
    (hb : b < 2 ^ k) (hn : 2 ^ (k + 1) < a + b) :
    bitsBelow a + bitsBelow b + b < bitsBelow (a + b) := by
  let u := 2 ^ (k + 1) - a
  let z := b - u
  have hu : 0 < u := by dsimp [u]; omega
  have eu : a + u = 2 ^ (k + 1) := by dsimp [u]; omega
  have eb : z + u = b := by dsimp [z]; omega
  have ez : a + b = 2 ^ (k + 1) + z := by omega
  have hpow : 2 ^ k ≤ 2 ^ (k + 1) := by rw [pow_succ]; omega
  have h₁ := bits_reflect (k + 1) u (by omega)
  rw [show 2 ^ (k + 1) - u = a by omega, Nat.mul_succ] at h₁
  have h₂ := bits_reflect k b (by omega)
  have h₃ := bits_reflect k z (by omega)
  have h₄ := bits_join (2 ^ k - b) u
  rw [show 2 ^ k - b + u = 2 ^ k - z by omega] at h₄
  have em : z * k + u * k = b * k := by rw [← Nat.add_mul, eb]
  rw [ez, bits_shift (k + 1) z (by omega)]
  omega

/-- Two sizes form a Colless partition (with the larger size first) when some two
Colless-minimizing rooted binary tree shapes of those sizes join to a Colless minimizer.
Drawings with unit labels represent all shapes; the statistic is invariant under swaps.

Sources: Knüver and Fischer, §2.2.4 and Theorem 3, doi:10.1007/s00026-026-00860-8. -/
def IsCollessPartition (a b : ℕ) : Prop :=
  b ≤ a ∧ ∃ l r : PlaneTree Unit, l.leaves.card = a ∧ r.leaves.card = b ∧
    Minimizes collessIndex l ∧ Minimizes collessIndex r ∧ Minimizes collessIndex (node l r)

private theorem colless_minor (t : PlaneTree α) (h : Minimizes collessIndex t) :
    t.minorSum = bitsBelow t.leaves.card :=
  let q := within_band _ (card_pos t)
  ((optima t _ q.1 q.2).1.mp h).1

private theorem partition_of_band (k a b : ℕ) (hb : 2 ^ k ≤ b) (hab : b ≤ a)
    (ha : a ≤ 2 ^ (k + 1)) (e : bitsBelow a + bitsBelow b + b = bitsBelow (a + b)) :
    IsCollessPartition a b := by
  obtain ⟨l, hl, ml, sl⟩ := attainable () k a (by omega) ha
  obtain ⟨r, hr, mr, sr⟩ := attainable () k b hb (by omega)
  have hl' := optima l k (hl ▸ (by omega : 2 ^ k ≤ a)) (hl ▸ ha)
  have hr' := optima r k (hr ▸ hb) (hr ▸ (by omega : b ≤ 2 ^ (k + 1)))
  rw [hl] at hl'
  rw [hr] at hr'
  refine ⟨hab, l, r, hl, hr, hl'.1.mpr ⟨ml, sl⟩, hr'.1.mpr ⟨mr, sr⟩, ?_⟩
  have en : (node l r).leaves.card = a + b := by simp [leaves, hl, hr]
  have lo : 2 ^ (k + 1) ≤ a + b := by rw [pow_succ]; omega
  have hi : a + b ≤ 2 ^ (k + 1 + 1) := by rw [pow_succ _ (k + 1)]; omega
  apply (optima (node l r) (k + 1) (en ▸ lo) (en ▸ hi)).1.mpr
  rw [en, minor_node, sackinIndex, hl, hr, ml, mr, min_eq_right hab]
  refine ⟨e, ?_⟩
  rw [pow_succ _ (k + 1), Nat.succ_mul, Nat.mul_add]; omega

private theorem partition_split {a b : ℕ} (hb : 0 < b) (hab : b ≤ a) :
    bitsBelow a + bitsBelow b + b = bitsBelow (a + b) ↔
      IsCollessPartition a b ∨ a = 2 ^ (Nat.clog 2 (a + b) - 1) := by
  let k := Nat.clog 2 (a + b) - 1
  have hn : 1 < a + b := by omega
  have hk : Nat.clog 2 (a + b) = k + 1 := by
    dsimp [k]; have := Nat.clog_pos one_lt_two hn; omega
  have lo : 2 ^ k < a + b := Nat.pow_pred_clog_lt_self 2 hn
  have hi := Nat.le_pow_clog one_lt_two (a + b)
  rw [hk, pow_succ] at hi
  change _ ↔ IsCollessPartition a b ∨ a = 2 ^ k
  constructor
  · intro e
    by_cases eq : a = 2 ^ k
    · exact Or.inr eq
    have ha : a < 2 ^ k := by
      by_contra! h
      have := not_above_half k a b hb (by omega) (by omega); omega
    obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := by
      have hk0 : k ≠ 0 := by intro z; rw [z, pow_zero] at ha; omega
      exact ⟨k - 1, by omega⟩
    rw [hj] at ha lo
    have hq : 2 ^ j ≤ b := by
      by_contra! h
      have := not_below_quarter j a b ha h lo; omega
    exact Or.inl (partition_of_band j a b hq hab ha.le e)
  · rintro (⟨_, l, r, hl, hr, ml, mr, mn⟩ | e)
    · have eq := colless_minor (node l r) mn
      simpa only [minor_node, leaves, Multiset.card_add, colless_minor l ml, colless_minor r mr,
        hl, hr, min_eq_right hab] using eq
    · rw [e, bits_shift k b (by omega)]

/-- A rooted binary tree satisfies the admissible partition rule when at each inner vertex,
with ordered child sizes `a ≥ b`, either `(a,b)` is a Colless partition or
`a = 2^(⌈log₂(a+b)⌉−1)` (the echelon partition). A singleton satisfies the rule vacuously.

Sources: Knüver and Fischer, Theorem 3, doi:10.1007/s00026-026-00860-8. -/
def HasOptimalPartitions : PlaneTree α → Prop
  | .leaf _ => True
  | .node l r =>
    let a := max l.leaves.card r.leaves.card
    let b := min l.leaves.card r.leaves.card
    (IsCollessPartition a b ∨ a = 2 ^ (Nat.clog 2 (a + b) - 1)) ∧
      HasOptimalPartitions l ∧ HasOptimalPartitions r

private theorem partitions_iff (t : PlaneTree α) :
    t.HasOptimalPartitions ↔ t.minorSum = bitsBelow t.leaves.card := by
  induction t with
  | leaf a => exact iff_of_true trivial rfl
  | node l r hl hr =>
    have h := partition_split (a := max l.leaves.card r.leaves.card)
      (b := min l.leaves.card r.leaves.card) (lt_min (card_pos l) (card_pos r))
      (by omega)
    simp only [HasOptimalPartitions, ← h, hl, hr, minor_node, leaves, Multiset.card_add]
    have := minor_bound l
    have := minor_bound r
    have := bits_join l.leaves.card r.leaves.card
    rcases le_total l.leaves.card r.leaves.card with e | e
    · rw [min_eq_left e, max_eq_right e, add_comm r.leaves.card l.leaves.card]; omega
    · rw [min_eq_right e, max_eq_left e]; omega

/-- For any finite rooted binary tree, Colless minus Sackin is minimal among trees of its
leaf count exactly when every inner vertex uses a Colless or echelon partition. These are
also exactly the maximizers of the minor sum (expressed by minimizing its negative).

Sources: Knüver and Fischer, Lemma 1 and Theorem 3, doi:10.1007/s00026-026-00860-8. -/
theorem optimal_partitions_iff (t : PlaneTree α) :
    (Minimizes (fun u => (u.collessIndex : ℤ) - u.sackinIndex) t ↔ t.HasOptimalPartitions) ∧
    (Minimizes (fun u => -(u.minorSum : ℤ)) t ↔ t.HasOptimalPartitions) := by
  obtain ⟨lo, hi⟩ := within_band _ (card_pos t)
  obtain ⟨s, hs, ms, _⟩ := attainable t.firstLabel _ _ lo hi
  have hm := minor_bound t
  simp only [Minimizes, (subtreeSum_differences _).2.1, partitions_iff]
  constructor <;> constructor
  · intro h; have := h s hs; omega
  · intro e u hu; have h := minor_bound u; rw [hu] at h; omega
  · intro h; have := h s hs; omega
  · intro e u hu; have h := minor_bound u; rw [hu] at h; omega

/-- The fully balanced binary drawing of height `k` with all leaves labeled `a`: height zero
is one leaf, and each successive height joins two copies of the preceding drawing.

Sources: Knüver and Fischer, §2.1, doi:10.1007/s00026-026-00860-8. -/
def fullyBalancedDrawing (a : α) : ℕ → PlaneTree α
  | 0 => .leaf a
  | k + 1 => .node (fullyBalancedDrawing a k) (fullyBalancedDrawing a k)

private theorem full_depth (a : α) (k : ℕ) : (fullyBalancedDrawing a k).AllLeavesAtDepth k := by
  induction k with
  | zero => exact .leaf a
  | succ k ih => exact .node ih ih

private theorem depth_minor {t : PlaneTree α} {k : ℕ} (h : t.AllLeavesAtDepth k) :
    t.minorSum = bitsBelow (2 ^ k) := by
  induction h with
  | leaf a => rfl
  | @node l r k hl hr il ir =>
    rw [minor_node, il, ir, hl.card_leaves, hr.card_leaves, min_self, pow_succ', bits_even]; omega

private theorem equal_halves {l r : PlaneTree α} {k : ℕ}
    (hn : (node l r).leaves.card = 2 ^ (k + 1))
    (he : (node l r).minorSum = bitsBelow (2 ^ (k + 1))) :
    l.leaves.card = 2 ^ k ∧ r.leaves.card = 2 ^ k ∧
    l.minorSum = bitsBelow (2 ^ k) ∧ r.minorSum = bitsBelow (2 ^ k) := by
  simp only [leaves, Multiset.card_add] at hn
  rw [minor_node] at he
  have el := minor_bound l
  have er := minor_bound r
  have hn' := hn
  rw [pow_succ] at hn'
  have bound (a b : ℕ) (hp : 0 < b) (e : a + b = 2 ^ (k + 1))
      (u : bitsBelow (a + b) ≤ bitsBelow a + bitsBelow b + min a b) : a ≤ 2 ^ k := by
    by_contra! h
    rw [pow_succ] at e
    have := not_above_half k a b hp h (by omega); omega
  have hl := bound _ _ (card_pos r) hn (by rw [hn]; omega)
  have hr := bound _ _ (card_pos l) ((add_comm _ _).trans hn) (by
    rw [add_comm r.leaves.card, hn, min_comm]; omega)
  have a : l.leaves.card = 2 ^ k := by omega
  have b : r.leaves.card = 2 ^ k := by omega
  rw [a, b, min_self, pow_succ', bits_even] at he
  rw [a] at el
  rw [b] at er
  exact ⟨a, b, by omega, by omega⟩

private theorem dyadic_minor {t : PlaneTree α} {k : ℕ} (hn : t.leaves.card = 2 ^ k)
    (h : t.minorSum = bitsBelow (2 ^ k)) : t.AllLeavesAtDepth k := by
  induction k generalizing t with
  | zero =>
    cases t with
    | leaf a => exact .leaf a
    | node l r => simp [leaves] at hn; have := card_pos l; have := card_pos r; omega
  | succ k ih =>
    cases t with
    | leaf a => simp [leaves, pow_succ] at hn; omega
    | node l r =>
      obtain ⟨el, er, ml, mr⟩ := equal_halves hn h
      exact .node (ih el ml) (ih er mr)

/-- In a fully balanced rooted binary tree of height `k` (every leaf has depth `k`),
both subtree sums equal `2^(k−1) k`, also zero when `k = 0`.

Sources: Knüver and Fischer, Proposition 5 and Theorem 4, doi:10.1007/s00026-026-00860-8. -/
theorem AllLeavesAtDepth.subtreeSums {t : PlaneTree α} {k : ℕ} (h : t.AllLeavesAtDepth k) :
    t.majorSum = 2 ^ (k - 1) * k ∧ t.minorSum = 2 ^ (k - 1) * k := by
  have hd := (sackin_colless_decomposition t).2
  rw [h.collessIndex_eq_zero, zero_add] at hd
  have hm := depth_minor h
  have p := bits_pow k
  cases k with
  | zero => simp_all
  | succ k =>
    have e : 2 ^ (k + 1) * (k + 1) = 2 * (2 ^ k * (k + 1)) := by rw [pow_succ', Nat.mul_assoc]
    rw [e] at p
    simp only [Nat.add_sub_cancel]
    omega

private def comb (a : α) : ℕ → PlaneTree α
  | 0 => .leaf a
  | n + 1 => .node (comb a n) (.leaf a)

private theorem comb_spec (a : α) (n : ℕ) :
    (comb a n).leaves.card = n + 1 ∧ (comb a n).IsCaterpillar := by
  induction n with
  | zero => exact ⟨rfl, trivial⟩
  | succ n ih => simp [comb, leaves, IsCaterpillar, ih]

private theorem caterpillar_extrema (t : PlaneTree α) :
    ((∀ u : PlaneTree α, u.leaves.card = t.leaves.card → u.majorSum ≤ t.majorSum) ↔
      t.IsCaterpillar) ∧ (Minimizes minorSum t ↔ t.IsCaterpillar) := by
  let s := comb t.firstLabel (t.leaves.card - 1)
  have cs := comb_spec t.firstLabel (t.leaves.card - 1)
  have hs : s.leaves.card = t.leaves.card := cs.1.trans (by have := card_pos t; omega)
  have ma := (majorSum_caterpillar s).2.mpr cs.2
  have mi := (minorSum_caterpillar s).2.mpr cs.2
  rw [hs] at ma mi
  constructor <;> constructor
  · intro e; apply (majorSum_caterpillar t).2.mp
    exact le_antisymm (majorSum_caterpillar t).1 (ma ▸ e s hs)
  · intro h u hu; rw [(majorSum_caterpillar t).2.mpr h, ← hu]; exact (majorSum_caterpillar u).1
  · intro e; apply (minorSum_caterpillar t).2.mp
    exact le_antisymm ((e s hs).trans_eq mi) (minorSum_caterpillar t).1
  · intro h u hu; rw [(minorSum_caterpillar t).2.mpr h, ← hu]; exact (minorSum_caterpillar u).1

private theorem balanced_extrema (t : PlaneTree α) (k : ℕ) (hn : t.leaves.card = 2 ^ k) :
    (Minimizes majorSum t ↔ t.AllLeavesAtDepth k) ∧
    ((∀ u : PlaneTree α, u.leaves.card = t.leaves.card → u.minorSum ≤ t.minorSum) ↔
      t.AllLeavesAtDepth k) := by
  have hs := full_depth t.firstLabel k
  have cn := hs.card_leaves.trans hn.symm
  rw [minimizes_majorSum_iff]
  constructor <;> constructor
  · intro h
    exact allLeavesAtDepth_iff.mpr
      ⟨Nat.eq_zero_of_le_zero ((h _ cn).trans_eq hs.collessIndex_eq_zero), hn⟩
  · intro h u _; rw [h.collessIndex_eq_zero]; exact Nat.zero_le _
  · intro h
    apply dyadic_minor hn
    exact le_antisymm (hn ▸ minor_bound t) ((depth_minor hs).symm ▸ h _ cn)
  · intro h u hu; rw [depth_minor h, ← hn, ← hu]; exact minor_bound u

/-- A shape statistic is an imbalance index if its maximizers at every positive leaf count
are exactly the caterpillars, and its minimizers at `2^k` leaves are exactly the fully balanced
trees of height `k`. The reverse order, or equivalently negation, defines a balance index.
The predicate tests extrema on drawings; shape invariance is separate.

Sources: Knüver and Fischer, §2.1, doi:10.1007/s00026-026-00860-8. -/
def HasImbalanceExtrema (f : PlaneTree α → ℤ) : Prop :=
  (∀ t, (∀ u, u.leaves.card = t.leaves.card → f u ≤ f t) ↔ t.IsCaterpillar) ∧
  ∀ t k, t.leaves.card = 2 ^ k → (Minimizes f t ↔ t.AllLeavesAtDepth k)

/-- On finite rooted binary tree shapes the major sum and Colless minus Sackin have the
imbalance extrema; the minor sum and Sackin minus Colless have the reverse extrema. This covers
all positive leaf counts for caterpillars and all powers of two for fully balanced trees.

Sources: Knüver and Fischer, Theorems 1 and 4, doi:10.1007/s00026-026-00860-8. -/
theorem subtreeSum_balance_indices :
    HasImbalanceExtrema (fun t : PlaneTree α => (t.majorSum : ℤ)) ∧
    HasImbalanceExtrema (fun t : PlaneTree α => (t.collessIndex : ℤ) - t.sackinIndex) ∧
    HasImbalanceExtrema (fun t : PlaneTree α => -(t.minorSum : ℤ)) ∧
    HasImbalanceExtrema (fun t : PlaneTree α => -((t.sackinIndex : ℤ) - t.collessIndex)) := by
  have major : HasImbalanceExtrema (fun t : PlaneTree α => (t.majorSum : ℤ)) := by
    refine ⟨fun t => ?_, fun t k hn => ?_⟩
    · simpa only [Int.ofNat_le] using (caterpillar_extrema t).1
    · simpa only [Minimizes, Int.ofNat_le] using (balanced_extrema t k hn).1
  have minor : HasImbalanceExtrema (fun t : PlaneTree α => -(t.minorSum : ℤ)) := by
    refine ⟨fun t => ?_, fun t k hn => ?_⟩
    · simpa only [Minimizes, neg_le_neg_iff, Int.ofNat_le] using (caterpillar_extrema t).2
    · simpa only [Minimizes, neg_le_neg_iff, Int.ofNat_le] using (balanced_extrema t k hn).2
  have signed : HasImbalanceExtrema
      (fun t : PlaneTree α => (t.collessIndex : ℤ) - t.sackinIndex) := by
    simpa only [HasImbalanceExtrema, Minimizes, (subtreeSum_differences _).2.1, neg_mul,
      neg_le_neg_iff, mul_le_mul_iff_right₀ (by decide : (0 : ℤ) < 2)] using minor
  exact ⟨major, signed, minor, by simpa only [neg_sub] using signed⟩

/-- For a positive leaf count `n`, the echelon tree is a leaf at `n = 1`. Otherwise join the
fully balanced tree on `p = 2^(⌈log₂ n⌉−1)` leaves to the echelon tree on `n−p` leaves.

Sources: Knüver and Fischer, §2.1 and Proposition 4, doi:10.1007/s00026-026-00860-8. -/
def echelonTree (n : {m : ℕ // 0 < m}) : PlaneTree Unit :=
  if h : 1 < n.val then
    let k := Nat.clog 2 n.val - 1
    .node (fullyBalancedDrawing () k)
      (echelonTree ⟨n.val - 2 ^ k, Nat.sub_pos_of_lt (Nat.pow_pred_clog_lt_self 2 h)⟩)
  else .leaf ()
termination_by n.val
decreasing_by
  apply Nat.sub_lt n.property (Nat.two_pow_pos _)

/-- The computation rule for the echelon tree at a positive size `n`: the singleton case
returns a leaf; above one, split off the fully balanced drawing of height `⌈log₂ n⌉−1`.

Sources: Knüver and Fischer, §2.1, doi:10.1007/s00026-026-00860-8. -/
theorem echelonTree_unfold (n : {m : ℕ // 0 < m}) :
    echelonTree n = if h : 1 < n.val then
      let k := Nat.clog 2 n.val - 1
      node (fullyBalancedDrawing () k)
        (echelonTree ⟨n.val - 2 ^ k, Nat.sub_pos_of_lt (Nat.pow_pred_clog_lt_self 2 h)⟩)
    else leaf () := by
  rw [echelonTree]

private theorem echelon_spec (n : {m : ℕ // 0 < m}) :
    (echelonTree n).leaves.card = n.val ∧ (echelonTree n).minorSum = bitsBelow n.val := by
  rw [echelonTree]
  split
  · rename_i h
    let k := Nat.clog 2 n.val - 1
    have hk : Nat.clog 2 n.val = k + 1 := by dsimp [k]; have := Nat.clog_pos one_lt_two h; omega
    have hp : 2 ^ k < n.val := Nat.pow_pred_clog_lt_self 2 h
    have hu := Nat.le_pow_clog one_lt_two n.val
    rw [hk, pow_succ] at hu
    let r : {m : ℕ // 0 < m} := ⟨n.val - 2 ^ k, Nat.sub_pos_of_lt hp⟩
    have ih := echelon_spec r
    have hh := full_depth () k
    change (node (fullyBalancedDrawing () k) (echelonTree r)).leaves.card = n.val ∧
      (node (fullyBalancedDrawing () k) (echelonTree r)).minorSum = bitsBelow n.val
    simp only [leaves, Multiset.card_add, hh.card_leaves, ih.1, minor_node, depth_minor hh, ih.2]
    have e : 2 ^ k + r.val = n.val := by dsimp [r]; omega
    have le : r.val ≤ 2 ^ k := by dsimp [r]; omega
    exact ⟨e, by simpa only [min_eq_right le, e] using (bits_shift k r.val le).symm⟩
  · rename_i h
    have he : n.val = 1 := by have := n.property; omega
    rw [he]; exact ⟨rfl, rfl⟩
termination_by n.val
decreasing_by exact Nat.sub_lt n.property (Nat.two_pow_pos _)

/-- For each positive `n`, the `n`-leaf echelon tree minimizes Colless minus Sackin and
maximizes the minor sum among all shapes of the same size.

Sources: Knüver and Fischer, Proposition 4, doi:10.1007/s00026-026-00860-8. -/
theorem echelonTree_optimal (n : {m : ℕ // 0 < m}) :
    (echelonTree n).leaves.card = n.val ∧
    Minimizes (fun t => (t.collessIndex : ℤ) - t.sackinIndex) (echelonTree n) ∧
    Minimizes (fun t => -(t.minorSum : ℤ)) (echelonTree n) := by
  obtain ⟨hn, hm⟩ := echelon_spec n
  have h := (partitions_iff _).mpr (hn ▸ hm : (echelonTree n).minorSum = _)
  exact ⟨hn, (optimal_partitions_iff _).1.mpr h, (optimal_partitions_iff _).2.mpr h⟩

/-- A path from a subtree to the root, listed bottom-up. At each step join the current tree
to the sibling in the frame, on the left for `true` and on the right for `false`.

Sources: Knüver and Fischer, §2.1 (locality), doi:10.1007/s00026-026-00860-8. -/
def plugSubtree : List (Bool × PlaneTree α) → PlaneTree α → PlaneTree α
  | [], t => t
  | (true, r) :: p, t => plugSubtree p (.node t r)
  | (false, l) :: p, t => plugSubtree p (.node l t)

private theorem local_sums (p : List (Bool × PlaneTree α)) (s t : PlaneTree α)
    (h : s.leaves.card = t.leaves.card) :
    (plugSubtree p s).majorSum + t.majorSum = (plugSubtree p t).majorSum + s.majorSum ∧
    (plugSubtree p s).minorSum + t.minorSum = (plugSubtree p t).minorSum + s.minorSum := by
  induction p generalizing s t with
  | nil => exact ⟨add_comm _ _, add_comm _ _⟩
  | cons f p ih =>
    obtain ⟨b, u⟩ := f
    cases b with
    | false =>
      have eq := ih (node u s) (node u t) (by simp [leaves, h])
      simp only [plugSubtree]
      simp only [major_node, minor_node, h] at eq; omega
    | true =>
      have eq := ih (node s u) (node t u) (by simp [leaves, h])
      simp only [plugSubtree]
      simp only [major_node, minor_node, h] at eq; omega

/-- Replacing any pending subtree of a finite rooted binary tree by another with the same
number of leaves changes each of the two sums and both signed differences by just the change
on the replaced subtree. Frames in `p` describe all siblings on the path to the root.

Sources: Knüver and Fischer, Propositions 7 and 11, doi:10.1007/s00026-026-00860-8. -/
theorem subtreeSums_local (p : List (Bool × PlaneTree α)) (s t : PlaneTree α)
    (h : s.leaves.card = t.leaves.card) :
    let u := plugSubtree p s
    let v := plugSubtree p t
    (u.majorSum : ℤ) - v.majorSum = (s.majorSum : ℤ) - t.majorSum ∧
    (u.minorSum : ℤ) - v.minorSum = (s.minorSum : ℤ) - t.minorSum ∧
    ((u.collessIndex : ℤ) - u.sackinIndex) - ((v.collessIndex : ℤ) - v.sackinIndex) =
      ((s.collessIndex : ℤ) - s.sackinIndex) - ((t.collessIndex : ℤ) - t.sackinIndex) ∧
    ((u.sackinIndex : ℤ) - u.collessIndex) - ((v.sackinIndex : ℤ) - v.collessIndex) =
      ((s.sackinIndex : ℤ) - s.collessIndex) - ((t.sackinIndex : ℤ) - t.collessIndex) := by
  dsimp only
  have := local_sums p s t h
  simp only [(subtreeSum_differences _).2.1, (subtreeSum_differences _).2.2]; omega

/-- For a finite rooted binary tree take the visit count from the traversal that computes the
subtree profile. Each leaf and each fork contributes one visit.

Sources: Knüver and Fischer, Propositions 6 and 10, doi:10.1007/s00026-026-00860-8.
The exact visit count for this evaluation is derived here. -/
def profileVisits (t : PlaneTree α) : ℕ := t.subtreeProfileWithVisits.2

/-- On a finite rooted binary tree with `n` leaves the profile computation visits `2n−1`
vertices. Its symmetric binary recursion does constant work per visit in the unit-cost
arithmetic model; the two signed differences use just the minor coordinate of its result.

Sources: Knüver and Fischer, Propositions 6, 8, 10 and 12, doi:10.1007/s00026-026-00860-8.
The exact visit count is derived here. -/
theorem profileVisits_eq (t : PlaneTree α) : t.profileVisits = 2 * t.leaves.card - 1 := by
  induction t with
  | leaf a => rfl
  | node l r hl hr =>
    change l.profileVisits + r.profileVisits + 1 = _
    simp only [leaves, Multiset.card_add, hl, hr]
    have := card_pos l
    have := card_pos r
    omega

/-- For a finite rooted binary tree with `n` leaves, Sackin index `S` and Colless index `C`,
the counted traversal returns `((n, (S+C)/2, (S−C)/2), 2n−1)`: both subtree-size sums and the
exact number of visits are coordinates of a single result. The divisions are exact in `ℕ`.

Sources: Knüver and Fischer, §2.1 and Propositions 6 and 10, doi:10.1007/s00026-026-00860-8.
The paired specification and exact count are derived here. -/
theorem subtreeProfileWithVisits_eq (t : PlaneTree α) : t.subtreeProfileWithVisits =
    ((t.leaves.card, (t.sackinIndex + t.collessIndex) / 2, (t.sackinIndex - t.collessIndex) / 2),
      2 * t.leaves.card - 1) := by
  have h := sackin_colless_decomposition t
  refine Prod.ext (Prod.ext (profile_count t) (Prod.ext ?_ ?_)) (profileVisits_eq t)
  · change t.majorSum = (t.sackinIndex + t.collessIndex) / 2; omega
  · change t.minorSum = (t.sackinIndex - t.collessIndex) / 2; omega

end MathlibExt.Biology.Phylogenetics.TreeCount.PlaneTree
