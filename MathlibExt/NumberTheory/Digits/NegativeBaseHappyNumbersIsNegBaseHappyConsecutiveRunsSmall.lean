/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Digits.NegativeBaseHappyNumbersIsNegBaseHappyNegTwoIff
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.Digits.NegativeBaseHappyNumbers

/-!
# Consecutive happy numbers in four negative bases

Proves arbitrarily long consecutive happy runs in bases `-4`, `-6`, `-8`, and `-10`.
Positive shifts and digit-square iterates merge pairs using congruences modulo `|b| + 1`.
Finite checks supply the congruences for these four bases. Induction on cardinality gives
positive good finite sets, and applying goodness to a positive interval gives the happy run.

Statements from Helen G. Grundman, *Closing an Open Problem on Negative Base Happy Numbers*, The
Fibonacci Quarterly 62 (2024), no. 2, 125–129.
-/

namespace MetaMathlibExt

private theorem peel (B a : ℤ) (hB : 2 ≤ B) :
    negBaseSqDigitSum (-B) a = (a % (-B)) ^ 2 + negBaseSqDigitSum (-B) (a / (-B)) := by
  have hd0 := Int.emod_nonneg a (by omega : -B ≠ 0)
  have hd1 : a % (-B) < B := by
    rw [Int.emod_neg]
    exact Int.emod_lt_of_pos _ (by omega)
  conv_lhs => rw [← Int.mul_ediv_add_emod a (-B)]
  exact digitSum_cons hB hd0 hd1

private theorem square_sum_bounds (B a : ℤ) (hB : 2 ≤ B) :
    0 ≤ negBaseSqDigitSum (-B) a ∧
      (a ≠ 0 → 0 < negBaseSqDigitSum (-B) a) ∧
      negBaseSqDigitSum (-B) a ≤ (B - 1) ^ 2 * (digitRank a : ℤ) := by
  induction hn : digitRank a using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    by_cases ha : a = 0
    · simp only [ha, negBaseSqDigitSum_zero, le_refl, ne_eq, not_true_eq_false,
        false_implies, true_and]
      exact mul_nonneg (sq_nonneg _) (Int.natCast_nonneg _)
    have hd0 := Int.emod_nonneg a (by omega : -B ≠ 0)
    have hd1 : a % (-B) < B := by
      rw [Int.emod_neg]
      exact Int.emod_lt_of_pos _ (by omega)
    have he := Int.mul_ediv_add_emod a (-B)
    have hr := digitRank_lt hB hd0 hd1 (he ▸ ha)
    rw [he, hn] at hr
    obtain ⟨hq0, hqp, hqb⟩ := ih _ hr (a / (-B)) rfl
    rw [peel B a hB]
    refine ⟨add_nonneg (sq_nonneg _) hq0, ?_, ?_⟩
    · intro _
      by_cases hq : a / (-B) = 0
      · have hd : a % (-B) ≠ 0 := by
          intro hd
          simp [hq, hd] at he
          exact ha he.symm
        exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hd) hq0
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (hqp hq)
    · have hr' : (digitRank (a / (-B)) : ℤ) + 1 ≤ digitRank a := by
        exact_mod_cast (by omega : digitRank (a / (-B)) + 1 ≤ digitRank a)
      have hs : (a % (-B)) ^ 2 ≤ (B - 1) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (B - 1)]

private theorem preserve_difference (B : ℤ) (hB : 2 ≤ B) (m : ℕ) (a z x : ℤ)
    (ha : digitRank a ≤ m) (hz : digitRank z ≤ m) :
    negBaseSqDigitSum (-B) (a + (-B) ^ m * x) -
        negBaseSqDigitSum (-B) (z + (-B) ^ m * x) =
      negBaseSqDigitSum (-B) a - negBaseSqDigitSum (-B) z := by
  induction m generalizing a z with
  | zero =>
    have hzero (t : ℤ) (ht : digitRank t ≤ 0) : t = 0 := by
      have := Int.natAbs_eq_zero (a := t)
      unfold digitRank at ht
      omega
    simp only [hzero a ha, hzero z hz, sub_self]
  | succ m ih =>
    have rem (t : ℤ) : 0 ≤ t % (-B) ∧ t % (-B) < B := by
      refine ⟨Int.emod_nonneg _ (by omega), ?_⟩
      rw [Int.emod_neg]
      exact Int.emod_lt_of_pos _ (by omega)
    have rank (t : ℤ) (ht : digitRank t ≤ m + 1) : digitRank (t / (-B)) ≤ m := by
      by_cases ht0 : t = 0
      · simp only [ht0, Int.zero_ediv, digitRank, Int.natAbs_zero]
        norm_num
      · have he := Int.mul_ediv_add_emod t (-B)
        have hr := digitRank_lt hB (rem t).1 (rem t).2 (he ▸ ht0)
        rw [he] at hr
        omega
    have decomposition (t : ℤ) :
        t + (-B) ^ (m + 1) * x =
          -B * (t / (-B) + (-B) ^ m * x) + t % (-B) := by
      conv_lhs => rw [← Int.mul_ediv_add_emod t (-B)]
      rw [pow_succ]
      ring
    have hi := ih (a / (-B)) (z / (-B)) (rank a ha) (rank z hz)
    rw [decomposition a, decomposition z, digitSum_cons hB (rem a).1 (rem a).2,
      digitSum_cons hB (rem z).1 (rem z).2]
    nlinarith [peel B a hB, peel B z hB]

private theorem quotient_abs_bound (B a : ℤ) (hB : 2 ≤ B) :
    B * |a / (-B)| ≤ |a| + B - 1 := by
  let d := a % (-B)
  let q := a / (-B)
  have hd0 : 0 ≤ d := Int.emod_nonneg _ (by omega)
  have hd1 : d ≤ B - 1 := by
    dsimp [d]
    rw [Int.emod_neg]
    have := Int.emod_lt_of_pos a (by omega : 0 < B)
    omega
  have he : -B * q + d = a := Int.mul_ediv_add_emod a (-B)
  have hh : B * |q| = |a - d| := by
    rw [← he, add_sub_cancel_right, abs_mul, abs_neg, abs_of_nonneg (by omega : 0 ≤ B)]
  have h := abs_sub a d
  rw [abs_of_nonneg hd0] at h
  change B * |q| ≤ _
  omega

private theorem small_decrease (B a : ℤ) (hB : B = 4 ∨ B = 6)
    (ha : 6 * B ^ 2 ≤ |a|) : negBaseSqDigitSum (-B) a < |a| := by
  have hB2 : 2 ≤ B := by omega
  let q1 := a / (-B)
  let q2 := q1 / (-B)
  let q3 := q2 / (-B)
  have h1 := quotient_abs_bound B a hB2
  have h2 := quotient_abs_bound B q1 hB2
  have h3 := quotient_abs_bound B q2 hB2
  have hb3 := (square_sum_bounds B q3 hB2).2.2
  have hr3 : (digitRank q3 : ℤ) ≤ 2 * |q3| + 1 := by
    have hn := Int.natCast_natAbs q3
    unfold digitRank
    split <;> simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] <;> omega
  have digit_bound (x : ℤ) : (x % (-B)) ^ 2 ≤ (B - 1) ^ 2 := by
    have hd0 := Int.emod_nonneg x (by omega : -B ≠ 0)
    have hd1 : x % (-B) < B := by
      rw [Int.emod_neg]
      exact Int.emod_lt_of_pos _ (by omega)
    nlinarith
  rw [peel B a hB2, peel B q1 hB2, peel B q2 hB2]
  change (a % (-B)) ^ 2 + ((q1 % (-B)) ^ 2 +
    ((q2 % (-B)) ^ 2 + negBaseSqDigitSum (-B) q3)) < |a|
  have hb := digit_bound a
  have hb1 := digit_bound q1
  have hb2 := digit_bound q2
  change B * |q1| ≤ _ at h1
  change B * |q2| ≤ _ at h2
  change B * |q3| ≤ _ at h3
  rcases hB with rfl | rfl <;> norm_num only at * <;> nlinarith

private theorem small_stay (B a : ℤ) (hB : B = 4 ∨ B = 6)
    (ha0 : 0 ≤ a) (ha1 : a < 6 * B ^ 2) :
    negBaseSqDigitSum (-B) a < 6 * B ^ 2 := by
  rcases hB with rfl | rfl
  · have h : ∀ x : Fin 96, negBaseSqDigitSum (-4) (x.val : ℤ) < 96 := by decide +kernel
    have hn : a.toNat < 96 := by omega
    simpa only [Int.toNat_of_nonneg ha0, show (6 : ℤ) * 4 ^ 2 = 96 by norm_num]
      using h ⟨a.toNat, hn⟩
  · have h : ∀ x : Fin 216, negBaseSqDigitSum (-6) (x.val : ℤ) < 216 := by decide +kernel
    have hn : a.toNat < 216 := by omega
    simpa only [Int.toNat_of_nonneg ha0, show (6 : ℤ) * 6 ^ 2 = 216 by norm_num]
      using h ⟨a.toNat, hn⟩

private theorem small_common_iterate (B : ℤ) (hB : B = 4 ∨ B = 6) (T : Finset ℤ)
    (hT : ∀ t ∈ T, 0 < t) :
    ∃ k : ℕ, 0 < k ∧ ∀ t ∈ T,
      (negBaseSqDigitSum (-B))^[k] t < 6 * B ^ 2 := by
  have hB2 : 2 ≤ B := by omega
  have single (a : ℤ) (ha : 0 < a) :
      ∃ k : ℕ, 0 < k ∧ (negBaseSqDigitSum (-B))^[k] a < 6 * B ^ 2 := by
    induction hn : a.natAbs using Nat.strong_induction_on generalizing a with
    | ind n ih =>
      by_cases ha1 : a < 6 * B ^ 2
      · exact ⟨1, one_pos, by
          simpa only [Function.iterate_one] using small_stay B a hB ha.le ha1⟩
      have hsa := (square_sum_bounds B a hB2).2.1 ha.ne'
      have hdec : negBaseSqDigitSum (-B) a < a := by
        simpa only [abs_of_pos ha] using small_decrease B a hB (by
          rw [abs_of_pos ha]
          omega)
      have hr : (negBaseSqDigitSum (-B) a).natAbs < n := by
        have hx := Int.natCast_natAbs a
        have hy := Int.natCast_natAbs (negBaseSqDigitSum (-B) a)
        rw [abs_of_pos ha, hn] at hx
        rw [abs_of_pos hsa] at hy
        omega
      obtain ⟨k, hk, hs⟩ := ih _ hr _ hsa rfl
      refine ⟨k + 1, by omega, ?_⟩
      simpa only [Function.iterate_succ_apply] using hs
  have stable (x : ℤ) (hx : 0 ≤ x) (hx1 : x < 6 * B ^ 2) (m : ℕ) :
      (negBaseSqDigitSum (-B))^[m] x < 6 * B ^ 2 := by
    induction m with
    | zero => exact hx1
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      apply small_stay B _ hB
      · cases m with
        | zero => exact hx
        | succ m =>
          rw [Function.iterate_succ_apply']
          exact (square_sum_bounds B _ hB2).1
      · exact ih
  induction T using Finset.induction with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a T _ ih =>
    have ha : 0 < a := hT a (Finset.mem_insert_self _ _)
    have hs : ∀ t ∈ T, 0 < t := fun t ht => hT t (Finset.mem_insert_of_mem ht)
    obtain ⟨ka, hka, hsa⟩ := single a ha
    obtain ⟨kt, hkt, hst⟩ := ih hs
    refine ⟨ka + kt, by omega, ?_⟩
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · rw [Nat.add_comm, Function.iterate_add_apply]
      apply stable _ _ hsa
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hka.ne'
      rw [Function.iterate_succ_apply']
      exact (square_sum_bounds B _ hB2).1
    · rw [Function.iterate_add_apply]
      apply stable _ _ (hst t ht)
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkt.ne'
      rw [Function.iterate_succ_apply']
      exact (square_sum_bounds B _ hB2).1

private def reductionBound (B : ℤ) : ℤ :=
  if B = 4 ∨ B = 6 then 6 * B ^ 2 else 2 * B ^ 2

private theorem common_iterate (B : ℤ) (hB : B = 4 ∨ B = 6 ∨ B = 8 ∨ B = 10)
    (T : Finset ℤ) (hT : ∀ t ∈ T, 0 < t) :
    ∃ k : ℕ, 0 < k ∧ ∀ t ∈ T,
      (negBaseSqDigitSum (-B))^[k] t < reductionBound B := by
  by_cases hs : B = 4 ∨ B = 6
  · simpa only [reductionBound, ite_eq_left hs] using small_common_iterate B hs T hT
  · simpa only [reductionBound, ite_eq_right hs, neg_sq] using
      exists_iterate_negBaseSqDigitSum_lt (-B) (by omega) T hT

private inductive Operation (B : ℤ) : (ℤ → ℤ) → Prop
  | ident : Operation B id
  | succ : Operation B (fun x => x + 1)
  | square : Operation B (negBaseSqDigitSum (-B))
  | comp {f g : ℤ → ℤ} : Operation B f → Operation B g → Operation B (f ∘ g)

private theorem operation_positive (B : ℤ) (hB : 2 ≤ B) (f : ℤ → ℤ)
    (hf : Operation B f) (a : ℤ) (ha : 0 < a) : 0 < f a := by
  induction hf generalizing a with
  | ident => exact ha
  | succ => change 0 < a + 1; omega
  | square => exact (square_sum_bounds B a hB).2.1 ha.ne'
  | comp _ _ ihf ihg => exact ihf _ (ihg a ha)

private theorem operation_pullback (B : ℤ) (hB : 2 ≤ B) (f : ℤ → ℤ)
    (hf : Operation B f) (T : Finset ℤ) (hT : ∀ t ∈ T, 0 < t)
    (hg : IsNegBaseGood (-B) (T.image f)) : IsNegBaseGood (-B) T := by
  induction hf generalizing T with
  | ident => simpa using hg
  | succ =>
    exact isNegBaseGood_of_image_comp (-B) (by omega) T hT [false] (by simpa using hg)
  | square =>
    exact isNegBaseGood_of_image_comp (-B) (by omega) T hT [true] (by simpa using hg)
  | comp hf hg' ihf ihg =>
    apply ihg T hT
    apply ihf (T.image _) (by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
      exact operation_positive B hB _ hg' t (hT t ht))
    simpa only [Finset.image_image] using hg

private theorem operation_shift (B : ℤ) (n : ℕ) :
    Operation B (fun x => x + (n : ℤ)) := by
  induction n with
  | zero =>
    convert Operation.ident (B := B) using 1
    ext x
    simp
  | succ n ih =>
    convert Operation.comp Operation.succ ih using 1
    ext x
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, add_assoc]

private theorem operation_iterate (B : ℤ) (k : ℕ) :
    Operation B (negBaseSqDigitSum (-B))^[k] := by
  induction k with
  | zero => exact Operation.ident
  | succ k ih =>
    convert Operation.comp Operation.square ih using 1
    ext x
    exact Function.iterate_succ_apply' _ _ _

private theorem square_one (B : ℤ) (hB : 2 ≤ B) : negBaseSqDigitSum (-B) 1 = 1 := by
  simpa only [mul_zero, zero_add, one_pow, negBaseSqDigitSum_zero, add_zero] using
    digitSum_cons (q := 0) hB zero_le_one (by omega : 1 < B)

private theorem power_lower_bound (B : ℤ) (hB : 2 ≤ B) (m : ℕ) :
    (m : ℤ) < (-B) ^ (2 * m) := by
  have hab : (B.natAbs : ℤ) = B := by
    rw [Int.natCast_natAbs, abs_of_nonneg (by omega : 0 ≤ B)]
  have hn : 2 ≤ B.natAbs := by omega
  have hp := Nat.lt_pow_self (n := m) (a := B.natAbs ^ 2) (by nlinarith)
  rw [pow_mul, neg_sq, ← hab]
  exact_mod_cast hp

private theorem merge_modulo (B a z : ℤ) (hB : 2 ≤ B)
    (hz : z ≡ a [ZMOD B + 1]) :
    ∃ n : ℕ, negBaseSqDigitSum (-B) (a + n) = negBaseSqDigitSum (-B) (z + n) := by
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hz.symm
  let p := -B * m
  let q := m
  let k := digitRank p + digitRank q + (a - p).natAbs + 1
  have hp : digitRank p ≤ 2 * k := by dsimp [k]; omega
  have hq : digitRank q ≤ 2 * k := by dsimp [k]; omega
  let P := (-B) ^ (2 * k)
  have hP : (k : ℤ) < P := power_lower_bound B hB k
  have hn : 0 ≤ p + P - a := by
    have hh := le_abs_self (a - p)
    have hh' := Int.natCast_natAbs (a - p)
    have hka : (a - p).natAbs < k := by dsimp [k]; omega
    exact_mod_cast (by omega : 0 ≤ p + P - a)
  have hncast : ((p + P - a).toNat : ℤ) = p + P - a := Int.toNat_of_nonneg hn
  refine ⟨(p + P - a).toNat, ?_⟩
  rw [hncast, show a + (p + P - a) = p + P by ring,
    show z + (p + P - a) = q + P by dsimp [p, q]; linarith]
  have hsp : negBaseSqDigitSum (-B) p = negBaseSqDigitSum (-B) q := by
    have h := digitSum_cons (B := B) (q := m) (d := 0) hB le_rfl (by omega)
    norm_num only [add_zero, zero_add] at h
    exact h
  have h := preserve_difference B hB (2 * k) p q 1 hp hq
  simp only [mul_one, hsp, sub_self] at h
  exact sub_eq_zero.mp h

private theorem singleton_good (B a : ℤ) (hB : 2 ≤ B) :
    IsNegBaseGood (-B) {a} := by
  intro u hu
  obtain ⟨hu0, k, hk, hku⟩ := hu
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let m := a.natAbs + 1
  let x := (-B) ^ (2 * m) * u
  have hp : (m : ℤ) < (-B) ^ (2 * m) := power_lower_bound B hB m
  have hn : 0 < x - a := by
    have hu1 : 1 ≤ u := by omega
    have ha := le_abs_self a
    have ha' := Int.natCast_natAbs a
    dsimp [m] at hp
    dsimp [x]
    nlinarith
  have hzero (j : ℕ) :
      negBaseSqDigitSum (-B) ((-B) ^ j * u) = negBaseSqDigitSum (-B) u := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_assoc]
      have h := digitSum_cons (q := (-B) ^ j * u) (d := 0) hB le_rfl (by omega)
      norm_num only [add_zero, zero_add] at h
      exact h.trans ih
  refine ⟨x - a, hn, k + 1, hk, ?_⟩
  intro t ht
  have ht' : t = a := Finset.mem_singleton.mp ht
  rw [ht', add_sub_cancel, Function.iterate_succ_apply]
  change (negBaseSqDigitSum (-B))^[k] (negBaseSqDigitSum (-B) ((-B) ^ (2 * m) * u)) = u
  rw [hzero]
  simpa only [Function.iterate_succ_apply] using hku

private def witnesses4 : List ℤ :=
  [96, 98, 98, 103, 100, 96, 98, 105, 112, 96, 101, 97, 152, 108, 96, 96,
   96, 98, 100, 99, 96, 98, 100, 99, 96, 98, 105, 111, 108, 97, 97, 97,
   212, 101, 96, 96, 136, 101, 96, 96, 120, 100, 96, 96, 104, 106, 112, 103,
   100, 97, 97, 103, 100, 96, 98, 105, 120, 96, 101, 97, 104, 106, 96, 96,
   96, 98, 98, 103, 100, 96, 98, 105, 156, 96, 101, 97, 136, 112, 96, 96,
   96, 98, 103, 102, 104, 97, 97, 103, 100, 97, 97, 115, 112, 96, 99, 98]

private theorem congruence4 (v : ℤ) (hv0 : 0 ≤ v) (hv1 : v < 96) :
    ∃ x : ℤ, 96 ≤ x ∧
      negBaseSqDigitSum (-4) (x + v) ≡ negBaseSqDigitSum (-4) x [ZMOD 5] := by
  have h : ∀ v : Fin 96, 96 ≤ witnesses4.getD v.val 0 ∧
      negBaseSqDigitSum (-4) (witnesses4.getD v.val 0 + (v.val : ℤ)) ≡
        negBaseSqDigitSum (-4) (witnesses4.getD v.val 0) [ZMOD 5] := by decide +kernel
  have hn : v.toNat < 96 := by omega
  refine ⟨witnesses4.getD v.toNat 0, ?_⟩
  simpa only [Int.toNat_of_nonneg hv0] using h ⟨v.toNat, hn⟩

private def witnesses6 : List ℤ :=
  [216, 219, 238, 218, 220, 219, 228, 220, 219, 216, 216, 218, 288, 226, 216, 222,
   222, 216, 222, 225, 216, 224, 220, 216, 252, 220, 219, 216, 216, 221, 264, 218,
   218, 220, 219, 217, 294, 262, 222, 220, 219, 217, 240, 238, 228, 226, 225, 223,
   264, 216, 217, 217, 228, 224, 288, 216, 217, 217, 219, 217, 222, 225, 233, 224,
   220, 219, 264, 220, 219, 216, 216, 223, 762, 217, 239, 232, 217, 229, 246, 216,
   217, 217, 218, 230, 234, 217, 223, 223, 217, 223, 228, 217, 235, 230, 217, 225,
   300, 216, 217, 217, 222, 218, 270, 223, 216, 219, 221, 216, 258, 218, 218, 232,
   231, 229, 246, 216, 217, 217, 218, 230, 234, 217, 223, 223, 217, 223, 228, 217,
   235, 230, 217, 225, 252, 216, 217, 217, 222, 218, 318, 223, 216, 219, 221, 216,
   330, 218, 218, 220, 219, 217, 240, 238, 228, 226, 225, 223, 246, 216, 217, 217,
   228, 224, 264, 216, 217, 217, 219, 217, 222, 225, 235, 224, 220, 219, 246, 220,
   219, 216, 216, 263, 294, 217, 220, 219, 217, 221, 258, 218, 218, 221, 227, 220,
   216, 219, 224, 218, 224, 220, 216, 219, 220, 218, 221, 221, 234, 218, 218, 227,
   238, 226, 222, 216, 217, 217, 220, 219]

private theorem congruence6 (v : ℤ) (hv0 : 0 ≤ v) (hv1 : v < 216) :
    ∃ x : ℤ, 216 ≤ x ∧
      negBaseSqDigitSum (-6) (x + v) ≡ negBaseSqDigitSum (-6) x [ZMOD 7] := by
  have h : ∀ v : Fin 216, 216 ≤ witnesses6.getD v.val 0 ∧
      negBaseSqDigitSum (-6) (witnesses6.getD v.val 0 + (v.val : ℤ)) ≡
        negBaseSqDigitSum (-6) (witnesses6.getD v.val 0) [ZMOD 7] := by decide +kernel
  have hn : v.toNat < 216 := by omega
  refine ⟨witnesses6.getD v.toNat 0, ?_⟩
  simpa only [Int.toNat_of_nonneg hv0] using h ⟨v.toNat, hn⟩

private def witnesses8 : List ℤ :=
  [128, 132, 134, 128, 142, 130, 128, 133, 128, 132, 136, 128, 134, 130, 128, 131,
   256, 134, 128, 137, 131, 133, 132, 128, 144, 148, 133, 129, 129, 133, 132, 130,
   320, 142, 133, 129, 129, 139, 158, 131, 136, 134, 128, 135, 131, 131, 136, 128,
   128, 132, 138, 128, 133, 130, 128, 139, 152, 129, 130, 130, 134, 144, 129, 131,
   200, 134, 128, 133, 131, 141, 133, 128, 160, 133, 132, 137, 137, 133, 132, 130,
   152, 150, 133, 129, 129, 137, 149, 129, 208, 149, 129, 167, 154, 129, 140, 129,
   160, 147, 129, 137, 137, 129, 132, 130, 152, 141, 133, 129, 129, 154, 133, 132,
   160, 133, 132, 159, 135, 141, 130, 135, 152, 130, 135, 137, 130, 133, 132, 130]

private theorem congruence8 (v : ℤ) (hv0 : 0 ≤ v) (hv1 : v < 128) :
    ∃ x : ℤ, 128 ≤ x ∧
      negBaseSqDigitSum (-8) (x + v) ≡ negBaseSqDigitSum (-8) x [ZMOD 9] := by
  have h : ∀ v : Fin 128, 128 ≤ witnesses8.getD v.val 0 ∧
      negBaseSqDigitSum (-8) (witnesses8.getD v.val 0 + (v.val : ℤ)) ≡
        negBaseSqDigitSum (-8) (witnesses8.getD v.val 0) [ZMOD 9] := by decide +kernel
  have hn : v.toNat < 128 := by omega
  refine ⟨witnesses8.getD v.toNat 0, ?_⟩
  simpa only [Int.toNat_of_nonneg hv0] using h ⟨v.toNat, hn⟩

private def witnesses10 : List ℤ :=
  [200, 205, 208, 204, 218, 203, 214, 202, 206, 205, 240, 206, 205, 215, 201, 201,
   213, 219, 214, 202, 600, 228, 201, 212, 212, 209, 206, 201, 209, 223, 230, 200,
   202, 206, 205, 202, 216, 215, 203, 224, 290, 201, 212, 208, 215, 200, 200, 219,
   201, 211, 220, 201, 217, 212, 212, 200, 200, 205, 201, 213, 260, 200, 202, 206,
   205, 202, 213, 217, 238, 202, 210, 215, 201, 214, 230, 213, 225, 201, 206, 205,
   300, 206, 205, 220, 201, 201, 210, 208, 208, 209, 230, 202, 203, 203, 200, 233,
   202, 200, 205, 203, 410, 208, 206, 205, 208, 217, 203, 206, 205, 203, 260, 208,
   206, 205, 212, 209, 203, 205, 209, 221, 340, 200, 202, 206, 205, 202, 210, 208,
   208, 209, 370, 202, 203, 203, 200, 224, 202, 200, 202, 208, 230, 203, 213, 213,
   203, 233, 208, 204, 202, 208, 390, 203, 220, 221, 203, 210, 210, 208, 208, 209,
   390, 202, 203, 203, 200, 209, 202, 200, 209, 214, 250, 200, 202, 206, 205, 202,
   204, 206, 205, 203, 240, 208, 206, 205, 213, 206, 203, 227, 207, 207, 220, 204,
   204, 200, 218, 207, 209, 209, 200, 201]

private theorem congruence10 (v : ℤ) (hv0 : 0 ≤ v) (hv1 : v < 200) :
    ∃ x : ℤ, 200 ≤ x ∧
      negBaseSqDigitSum (-10) (x + v) ≡ negBaseSqDigitSum (-10) x [ZMOD 11] := by
  have h : ∀ v : Fin 200, 200 ≤ witnesses10.getD v.val 0 ∧
      negBaseSqDigitSum (-10) (witnesses10.getD v.val 0 + (v.val : ℤ)) ≡
        negBaseSqDigitSum (-10) (witnesses10.getD v.val 0) [ZMOD 11] := by decide +kernel
  have hn : v.toNat < 200 := by omega
  refine ⟨witnesses10.getD v.toNat 0, ?_⟩
  simpa only [Int.toNat_of_nonneg hv0] using h ⟨v.toNat, hn⟩

private theorem difference_congruence (B v : ℤ) (hB : B = 4 ∨ B = 6 ∨ B = 8 ∨ B = 10)
    (hv0 : 0 < v) (hv1 : v < reductionBound B) :
    ∃ x : ℤ, reductionBound B ≤ x ∧
      negBaseSqDigitSum (-B) (x + v) ≡ negBaseSqDigitSum (-B) x [ZMOD B + 1] := by
  rcases hB with rfl | rfl | rfl | rfl
  · norm_num only [reductionBound] at hv1 ⊢
    exact congruence4 v hv0.le hv1
  · norm_num only [reductionBound] at hv1 ⊢
    exact congruence6 v hv0.le hv1
  · norm_num only [reductionBound] at hv1 ⊢
    exact congruence8 v hv0.le hv1
  · norm_num only [reductionBound] at hv1 ⊢
    exact congruence10 v hv0.le hv1

private theorem merge_bounded (B a z : ℤ) (hB : B = 4 ∨ B = 6 ∨ B = 8 ∨ B = 10)
    (ha : 0 < a) (hza : a < z) (hz1 : z < reductionBound B) :
    ∃ f : ℤ → ℤ, Operation B f ∧ f a = f z := by
  let v := z - a
  have hv0 : 0 < v := by dsimp [v]; omega
  have hv1 : v < reductionBound B := by dsimp [v]; omega
  obtain ⟨x, hx, hc⟩ := difference_congruence B v hB hv0 hv1
  let n := (x - a).toNat
  have hn : (n : ℤ) = x - a := Int.toNat_of_nonneg (by omega)
  have hmod : negBaseSqDigitSum (-B) (z + n) ≡
      negBaseSqDigitSum (-B) (a + n) [ZMOD B + 1] := by
    rw [hn, show a + (x - a) = x by ring,
      show z + (x - a) = x + v by dsimp [v]; ring]
    exact hc
  obtain ⟨m, hm⟩ := merge_modulo B (negBaseSqDigitSum (-B) (a + n))
    (negBaseSqDigitSum (-B) (z + n)) (by omega) hmod
  refine ⟨negBaseSqDigitSum (-B) ∘ (fun t => t + (m : ℤ)) ∘
      negBaseSqDigitSum (-B) ∘ (fun t => t + (n : ℤ)), ?_, hm⟩
  exact Operation.comp Operation.square (Operation.comp (operation_shift B m)
    (Operation.comp Operation.square (operation_shift B n)))

private theorem merge_pair (B a z : ℤ) (hB : B = 4 ∨ B = 6 ∨ B = 8 ∨ B = 10)
    (ha : 0 < a) (hz : 0 < z) :
    ∃ f : ℤ → ℤ, Operation B f ∧ f a = f z := by
  have hpos : ∀ t ∈ ({a, z} : Finset ℤ), 0 < t := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> assumption
  obtain ⟨k, _, hk⟩ := common_iterate B hB {a, z} hpos
  let A := (negBaseSqDigitSum (-B))^[k] a
  let Z := (negBaseSqDigitSum (-B))^[k] z
  have hA0 : 0 < A := operation_positive B (by omega) _ (operation_iterate B k) a ha
  have hZ0 : 0 < Z := operation_positive B (by omega) _ (operation_iterate B k) z hz
  have hA1 : A < reductionBound B := hk a (by simp)
  have hZ1 : Z < reductionBound B := hk z (by simp)
  rcases lt_trichotomy A Z with hAZ | hAZ | hZA
  · obtain ⟨f, hf, h⟩ := merge_bounded B A Z hB hA0 hAZ hZ1
    exact ⟨f ∘ (negBaseSqDigitSum (-B))^[k],
      Operation.comp hf (operation_iterate B k), h⟩
  · exact ⟨(negBaseSqDigitSum (-B))^[k], operation_iterate B k, hAZ⟩
  · obtain ⟨f, hf, h⟩ := merge_bounded B Z A hB hZ0 hZA hA1
    exact ⟨f ∘ (negBaseSqDigitSum (-B))^[k],
      Operation.comp hf (operation_iterate B k), h.symm⟩

private theorem finite_good (B : ℤ) (hB : B = 4 ∨ B = 6 ∨ B = 8 ∨ B = 10) (T : Finset ℤ)
    (hT : ∀ t ∈ T, 0 < t) : IsNegBaseGood (-B) T := by
  induction hn : T.card using Nat.strong_induction_on generalizing T with
  | ind n ih =>
    by_cases hsmall : T.card ≤ 1
    · rcases T.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · intro u _
        exact ⟨1, one_pos, 1, one_pos, by simp⟩
      · have hsub : T ⊆ {a} := by
          intro t ht
          exact Finset.mem_singleton.mpr (Finset.card_le_one.mp hsmall t ht a ha)
        intro u hu
        obtain ⟨m, hm, k, hk, h⟩ := singleton_good B a (by omega) u hu
        exact ⟨m, hm, k, hk, fun t ht => h t (hsub ht)⟩
    · obtain ⟨a, ha, z, hz, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
      obtain ⟨f, hf, haz⟩ := merge_pair B a z hB (hT a ha) (hT z hz)
      have hlt : (T.image f).card < T.card := by
        have hle := Finset.card_image_le (s := T) (f := f)
        by_contra h
        have heq : (T.image f).card = T.card := by omega
        exact hne (Finset.card_image_iff.mp heq ha hz haz)
      have hpos : ∀ t ∈ T.image f, 0 < t := by
        intro t ht
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
        exact operation_positive B (by omega) f hf a (hT a ha)
      have hg : IsNegBaseGood (-B) (T.image f) := ih _ (by omega) _ hpos rfl
      exact operation_pullback B (by omega) f hf T hT hg

@[expose] public section

/-- **Arbitrarily long runs of consecutive happy numbers in bases $-4$, $-6$, $-8$, $-10$.** Let
$b \in \{-4, -6, -8, -10\}$. For every natural number $N$ there is an integer $n$ such that
$n + i$ is $b$-happy for every $0 \le i < N$.

This is part (3) of the Grundman–Harris theorem.

Source: Helen G. Grundman, *Closing an Open Problem on Negative Base Happy Numbers*, The Fibonacci
Quarterly 62 (2024), Article 62-2/grundman11162023, Theorem 1.1. -/
public theorem isNegBaseHappy_consecutive_runs_small (b : ℤ)
    (hb : b = -4 ∨ b = -6 ∨ b = -8 ∨ b = -10) (N : ℕ) :
    ∃ n : ℤ, ∀ i < N, IsNegBaseHappy b (n + i)
    := by
  let T := (Finset.range N).image (fun i : ℕ => (i : ℤ) + 1)
  have hT : ∀ t ∈ T, 0 < t := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    omega
  have hB : -b = 4 ∨ -b = 6 ∨ -b = 8 ∨ -b = 10 := by omega
  have hg : IsNegBaseGood b T := by
    simpa only [neg_neg] using finite_good (-b) hB T hT
  have hcycle : (1 : ℤ) ∈ negBaseSqDigitCycles b := by
    refine ⟨one_pos, 1, one_pos, ?_⟩
    simpa only [Function.iterate_one, neg_neg] using square_one (-b) (by omega)
  obtain ⟨n, _, k, hk, h⟩ := hg 1 hcycle
  refine ⟨n + 1, ?_⟩
  intro i hi
  refine ⟨k, hk, ?_⟩
  have ht : (i : ℤ) + 1 ∈ T := Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
  simpa only [add_assoc, add_comm, add_left_comm] using h _ ht

end

end MetaMathlibExt
