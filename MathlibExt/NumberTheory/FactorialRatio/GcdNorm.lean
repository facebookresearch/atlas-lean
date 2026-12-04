/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Ring.RingNF

/-!
# Gcd-sum quadratic form on integer multisets

This module defines the algebraic gcd sum directly. The quadratic form is one
twelfth of the sum of `gcd(a, b)^2 / (a * b)` over all ordered pairs, counted
with multiplicity. Zero entries contribute zero by totalized division.
The sawtooth L² integral identity in equation (2.1) is outside the module's
formalized scope.

Adapted from the Formal-Math repository's formalization of K. Soundararajan,
*Integral factorial ratios* (2019), arXiv:1901.05133, equations (2.1) and (3.1)
and the sharp bound for length two in §4.
-/

@[expose] public section

namespace Int

/-- The signed rational coefficient `gcd(a, b)^2 / (a * b)` in the gcd sum. -/
def gcdRatio (a b : ℤ) : ℚ :=
  (Int.gcd a b : ℚ) ^ 2 / ((a : ℚ) * b)

/-- The gcd coefficient is symmetric. -/
theorem gcdRatio_comm (a b : ℤ) : gcdRatio a b = gcdRatio b a := by
  simp only [gcdRatio, Int.gcd_comm a b, mul_comm (a : ℚ) (b : ℚ)]

/-- A zero first entry contributes zero. -/
@[simp] theorem gcdRatio_zero_left (b : ℤ) : gcdRatio 0 b = 0 := by
  simp [gcdRatio]

/-- A zero second entry contributes zero. -/
@[simp] theorem gcdRatio_zero_right (a : ℤ) : gcdRatio a 0 = 0 := by
  simp [gcdRatio]

/-- A nonzero entry contributes one on the diagonal. -/
theorem gcdRatio_self {a : ℤ} (ha : a ≠ 0) : gcdRatio a a = 1 := by
  rw [gcdRatio, Int.gcd_self, Nat.cast_natAbs, Int.cast_abs, sq_abs, pow_two, div_self]
  exact mul_ne_zero (Int.cast_ne_zero.mpr ha) (Int.cast_ne_zero.mpr ha)

/-- The coefficient of a coprime pair is its reciprocal product. -/
theorem gcdRatio_of_gcd_eq_one {a b : ℤ} (h : Int.gcd a b = 1) :
    gcdRatio a b = 1 / ((a : ℚ) * b) := by
  simp [gcdRatio, h]

/-- Negating the second entry negates the coefficient. -/
@[simp] theorem gcdRatio_neg_right (a b : ℤ) : gcdRatio a (-b) = -gcdRatio a b := by
  simp [gcdRatio, div_neg]

/-- Negating the first entry negates the coefficient. -/
@[simp] theorem gcdRatio_neg_left (a b : ℤ) : gcdRatio (-a) b = -gcdRatio a b := by
  rw [gcdRatio_comm, gcdRatio_neg_right, gcdRatio_comm b a]

/-- A common nonzero scale leaves the coefficient unchanged. -/
theorem gcdRatio_smul {k a b : ℤ} (hk : k ≠ 0) :
    gcdRatio (k * a) (k * b) = gcdRatio a b := by
  have hk' : (k : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hk
  rw [gcdRatio, gcdRatio, Int.gcd_mul_left, Nat.cast_mul, mul_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs]
  push_cast
  rw [show (k : ℚ) * a * (k * b) = (k : ℚ) ^ 2 * ((a : ℚ) * b) by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero _ hk')

end Int

namespace Multiset

/-- Sum of the signed gcd coefficients over all pairs, one entry from each multiset. -/
def gcdCrossSum (m n : Multiset ℤ) : ℚ :=
  (m.map fun a ↦ (n.map (Int.gcdRatio a)).sum).sum

/-- The gcd-sum quadratic form, with the normalization by `1 / 12`. -/
def gcdNorm (m : Multiset ℤ) : ℚ :=
  gcdCrossSum m m / 12

/-- The cross sum is additive in its first multiset. -/
theorem gcdCrossSum_add_left (m n s : Multiset ℤ) :
    gcdCrossSum (m + n) s = gcdCrossSum m s + gcdCrossSum n s := by
  simp [gcdCrossSum, Multiset.map_add, Multiset.sum_add]

/-- The cross sum is additive in its second multiset. -/
theorem gcdCrossSum_add_right (m n s : Multiset ℤ) :
    gcdCrossSum m (n + s) = gcdCrossSum m n + gcdCrossSum m s := by
  simp only [gcdCrossSum, Multiset.map_add, Multiset.sum_add]
  exact Multiset.sum_map_add

/-- The cross sum of two singletons is the coefficient of their entries. -/
@[simp] theorem gcdCrossSum_singleton (a b : ℤ) :
    gcdCrossSum {a} {b} = Int.gcdRatio a b := by
  simp [gcdCrossSum]

/-- Swapping the two multisets preserves the cross sum. -/
theorem gcdCrossSum_comm (m n : Multiset ℤ) : gcdCrossSum m n = gcdCrossSum n m := by
  induction m using Multiset.induction with
  | empty => simp [gcdCrossSum]
  | cons a s ih =>
    rw [← Multiset.singleton_add, gcdCrossSum_add_left, gcdCrossSum_add_right, ih]
    simp [gcdCrossSum, Int.gcdRatio_comm a]

/-- The empty multiset has gcd norm zero. -/
@[simp] theorem gcdNorm_zero : gcdNorm (0 : Multiset ℤ) = 0 := by
  simp [gcdNorm, gcdCrossSum]

/-- The gcd norm of a nonzero singleton is `1 / 12`. -/
theorem gcdNorm_singleton {a : ℤ} (ha : a ≠ 0) : gcdNorm {a} = 1 / 12 := by
  rw [gcdNorm, gcdCrossSum_singleton, Int.gcdRatio_self ha]

/-- The gcd norm of a sum is the sum of the two norms plus one sixth of their cross sum. -/
theorem gcdNorm_add (m n : Multiset ℤ) :
    gcdNorm (m + n) = gcdNorm m + gcdNorm n + gcdCrossSum m n / 6 := by
  simp only [gcdNorm, gcdCrossSum_add_left, gcdCrossSum_add_right, gcdCrossSum_comm n m]
  ring

/-- Negating every entry of the second multiset negates the cross sum. -/
theorem gcdCrossSum_map_neg_right (m n : Multiset ℤ) :
    gcdCrossSum m (n.map (-·)) = -gcdCrossSum m n := by
  simp [gcdCrossSum, Multiset.map_map, Multiset.sum_map_neg]

/-- Negating every entry of the first multiset negates the cross sum. -/
theorem gcdCrossSum_map_neg_left (m n : Multiset ℤ) :
    gcdCrossSum (m.map (-·)) n = -gcdCrossSum m n := by
  rw [gcdCrossSum_comm, gcdCrossSum_map_neg_right, gcdCrossSum_comm n m]

/-- Inserting a pair of opposite integers preserves the gcd norm. -/
theorem gcdNorm_insert_pair (a : ℤ) (m : Multiset ℤ) :
    gcdNorm ({a} + {-a} + m) = gcdNorm m := by
  have hneg (n : Multiset ℤ) : gcdCrossSum {-a} n = -gcdCrossSum {a} n := by
    simpa using gcdCrossSum_map_neg_left ({a} : Multiset ℤ) n
  have hcancel (n : Multiset ℤ) : gcdCrossSum ({a} + {-a} + m) n = gcdCrossSum m n := by
    simp only [gcdCrossSum_add_left, hneg, add_neg_cancel, zero_add]
  rw [gcdNorm, gcdNorm, hcancel, gcdCrossSum_comm m, hcancel]

/-- Scaling both multisets by the same nonzero integer leaves the cross sum unchanged. -/
theorem gcdCrossSum_smul {k : ℤ} (hk : k ≠ 0) (m n : Multiset ℤ) :
    gcdCrossSum (m.map (k * ·)) (n.map (k * ·)) = gcdCrossSum m n := by
  simp [gcdCrossSum, Multiset.map_map, Int.gcdRatio_smul hk]

/-- Scaling all entries by a nonzero integer preserves the gcd norm. -/
theorem gcdNorm_smul {k : ℤ} (hk : k ≠ 0) (m : Multiset ℤ) :
    gcdNorm (m.map (k * ·)) = gcdNorm m := by
  rw [gcdNorm, gcdNorm, gcdCrossSum_smul hk]

/-- Adding and subtracting the second multiset's entries cancels the two cross terms. -/
theorem gcdNorm_add_sign_sum (m n : Multiset ℤ) :
    gcdNorm (m + n) + gcdNorm (m + n.map (-·)) = 2 * (gcdNorm m + gcdNorm n) := by
  have hneg : gcdNorm (n.map (-·)) = gcdNorm n := by
    simpa using gcdNorm_smul (k := -1) (by simp) n
  rw [gcdNorm_add, gcdNorm_add, hneg, gcdCrossSum_map_neg_right]
  ring

/-- No entry has its opposite in the multiset. In particular, zero is excluded. -/
def NoOppositePairs (m : Multiset ℤ) : Prop :=
  ∀ a ∈ m, -a ∉ m

/-- Every entry of a multiset with no opposite pairs is nonzero. -/
theorem NoOppositePairs.ne_zero {m : Multiset ℤ} (h : NoOppositePairs m) {a : ℤ} (ha : a ∈ m) :
    a ≠ 0 := by
  rintro rfl
  exact h 0 ha (by simpa using ha)

/-- A singleton has no opposite pairs exactly when its entry is nonzero. -/
@[simp] theorem noOppositePairs_singleton {a : ℤ} :
    NoOppositePairs ({a} : Multiset ℤ) ↔ a ≠ 0 := by
  constructor
  · exact fun h ↦ h.ne_zero (by simp)
  · intro ha b hb hneg
    simp only [Multiset.mem_singleton] at hb hneg
    omega

/-- A pair satisfies `NoOppositePairs` when both entries are nonzero and their sum is nonzero. -/
theorem noOppositePairs_pair {a b : ℤ} :
    NoOppositePairs ({a, b} : Multiset ℤ) ↔ a ≠ 0 ∧ b ≠ 0 ∧ b ≠ -a := by
  constructor
  · intro h
    refine ⟨h.ne_zero (by simp), h.ne_zero (by simp), ?_⟩
    intro hab
    exact h a (by simp) (by simp [← hab])
  · rintro ⟨ha, hb, hab⟩ x hx hneg
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx hneg
    rcases hx with rfl | rfl <;> rcases hneg with h | h <;> omega

/-- Removing opposite pairs from a zero-free multiset preserves gcd norm, sum and cardinality parity. -/
theorem exists_le_noOppositePairs_gcdNorm_eq (m : Multiset ℤ) (hz : ∀ x ∈ m, x ≠ 0) :
    ∃ n : Multiset ℤ, NoOppositePairs n ∧ gcdNorm n = gcdNorm m ∧
      n.card % 2 = m.card % 2 ∧ n ≤ m ∧ n.sum = m.sum := by
  induction m using Multiset.strongInductionOn with
  | _ m ih =>
    by_cases hnd : NoOppositePairs m
    · exact ⟨m, hnd, rfl, rfl, le_rfl, rfl⟩
    simp only [NoOppositePairs, not_forall, not_not] at hnd
    obtain ⟨a, ha, hneg⟩ := hnd
    have ha0 := hz a ha
    obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem ha
    have hneg' : -a ∈ s := (Multiset.mem_cons.mp hneg).resolve_left (by omega)
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hneg'
    have hlt : t < a ::ₘ (-a) ::ₘ t := lt_trans (Multiset.lt_cons_self _ _) (Multiset.lt_cons_self _ _)
    obtain ⟨n, hn, hnorm, hparity, hsub, hsum⟩ :=
      ih t hlt (fun x hx ↦ hz x (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx)))
    refine ⟨n, hn, ?_, ?_, hsub.trans hlt.le, ?_⟩
    · rw [hnorm, ← Multiset.singleton_add, ← Multiset.singleton_add, ← add_assoc, gcdNorm_insert_pair]
    · simp only [Multiset.card_cons]
      omega
    · simpa using hsum

/-- The gcd norm of two nonzero entries in terms of their cross coefficient. -/
theorem gcdNorm_pair {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    gcdNorm ({a, b} : Multiset ℤ) = (1 + Int.gcdRatio a b) / 6 := by
  change gcdNorm ({a} + {b}) = _
  rw [gcdNorm_add, gcdNorm_singleton ha, gcdNorm_singleton hb, gcdCrossSum_singleton]
  ring

/-- The pair `{1, -2}` attains the lower bound for two entries with no opposite pairs. -/
theorem gcdNorm_one_neg_two : gcdNorm ({1, -2} : Multiset ℤ) = 1 / 12 := by
  rw [gcdNorm_pair (by decide) (by decide), Int.gcdRatio_of_gcd_eq_one (Int.gcd_one_left (-2))]
  norm_num

/-- A two-entry multiset satisfying `NoOppositePairs` has gcd norm at least `1 / 12`.
The bound is attained by `{1, -2}`, as shown by `gcdNorm_one_neg_two`. -/
theorem le_gcdNorm_of_card_eq_two {m : Multiset ℤ} (hcard : m.card = 2) (hnd : NoOppositePairs m) :
    1 / 12 ≤ gcdNorm m := by
  obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp hcard
  obtain ⟨ha, hb, hab⟩ := noOppositePairs_pair.mp hnd
  obtain ⟨d, u, v, hd, huv, hu, hv⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left b ha)
  have hu0 : u ≠ 0 := by
    intro h
    exact ha (by simp [hu, h])
  have hv0 : v ≠ 0 := by
    intro h
    exact hb (by simp [hv, h])
  have hne : v ≠ -u := by
    intro h
    exact hab (by rw [hv, hu, h, neg_mul])
  have hscale : Int.gcdRatio a b = Int.gcdRatio u v := by
    conv_lhs => rw [hu, hv, mul_comm u, mul_comm v]
    exact Int.gcdRatio_smul (Nat.cast_ne_zero.mpr hd.ne')
  rw [gcdNorm_pair ha hb, hscale, Int.gcdRatio_of_gcd_eq_one huv]
  have hprod : u * v ≠ 0 := mul_ne_zero hu0 hv0
  have hunit : u * v ≠ -1 := by
    intro h
    rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one' h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hne
  have hrecip : -(1 / 2 : ℚ) ≤ 1 / ((u : ℚ) * v) := by
    rcases lt_or_gt_of_ne hprod with hp | hp
    · have hp' : (u : ℚ) * v < 0 := by exact_mod_cast hp
      have hle : u * v ≤ -2 := by omega
      have hle' : (u : ℚ) * v ≤ -2 := by exact_mod_cast hle
      apply (le_div_iff_of_neg hp').mpr
      linarith
    · have hp' : (0 : ℚ) < (u : ℚ) * v := by exact_mod_cast hp
      linarith [one_div_pos.mpr hp']
  linarith

end Multiset
