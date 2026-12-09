/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Digits.NegativeBaseHappyNumbersIsNegBaseHappyNegTwoIff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Card

/-!
# Arithmetic progressions of happy numbers in odd negative bases

For odd `b ≤ -3`, we prove that there are arbitrarily long finite arithmetic progressions of
`b`-happy integers with common difference `2`. The proof makes finite sets of positive integers
of the same parity good by merging pairs with digit-block translations and inducting on the
cardinality of the set.

Statements from Helen G. Grundman, *Closing an Open Problem on Negative Base Happy Numbers*, The
Fibonacci Quarterly 62 (2024), no. 2, 125–129.
-/

namespace MetaMathlibExt

private def blockMin (B : ℤ) : ℕ → ℤ
  | 0 => 0
  | m + 1 => -B * (blockMin B m + B ^ m - 1)

private theorem block_bounds (B : ℤ) (hB : 2 ≤ B) (m : ℕ) :
    blockMin B m ≤ 0 ∧ 0 ≤ blockMin B m + B ^ m - 1 := by
  induction m with
  | zero => simp [blockMin]
  | succ m ih =>
    have hp : 0 < B ^ m := pow_pos (by omega) _
    constructor
    · change -B * (blockMin B m + B ^ m - 1) ≤ 0
      exact mul_nonpos_of_nonpos_of_nonneg (by omega) ih.2
    · simp only [blockMin, pow_succ]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ B by omega) ih.1]

private theorem sum_block (B : ℤ) (hB : 2 ≤ B) (m : ℕ) (a x : ℤ)
    (ha : blockMin B m ≤ a) (ha' : a ≤ blockMin B m + B ^ m - 1) :
    negBaseSqDigitSum (-B) (a + (-B) ^ m * x) =
      negBaseSqDigitSum (-B) a + negBaseSqDigitSum (-B) x := by
  induction m generalizing a with
  | zero =>
    have haz : a = 0 := by
      simp only [blockMin, pow_zero] at ha ha'
      omega
    simp [haz, negBaseSqDigitSum_zero]
  | succ m ih =>
    let q := a / (-B)
    let r := a % (-B)
    have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
    have hrB : r < B := by
      dsimp [r]
      rw [Int.emod_neg]
      exact Int.emod_lt_of_pos _ (by omega)
    have he : -B * q + r = a := Int.mul_ediv_add_emod a (-B)
    have hq : blockMin B m ≤ q := by
      simp only [blockMin, pow_succ] at ha'
      by_contra! h
      have hh : q ≤ blockMin B m - 1 := by omega
      nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ B by omega)]
    have hq' : q ≤ blockMin B m + B ^ m - 1 := by
      simp only [blockMin] at ha
      by_contra! h
      have hh : blockMin B m + B ^ m ≤ q := by omega
      nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ B by omega)]
    rw [show a + (-B) ^ (m + 1) * x = -B * (q + (-B) ^ m * x) + r by
      rw [pow_succ, ← he]; ring]
    rw [digitSum_cons hB hr0 hrB, ih q hq hq', ← add_assoc,
      ← digitSum_cons hB hr0 hrB, he]

private theorem sum_properties (B : ℤ) (hB : 3 ≤ B) (hodd : Odd B) (a : ℤ) :
    (a ≠ 0 → 0 < negBaseSqDigitSum (-B) a) ∧
      negBaseSqDigitSum (-B) a % 2 = a % 2 := by
  induction h : digitRank a using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    by_cases haz : a = 0
    · simp [haz, negBaseSqDigitSum_zero]
    let q := a / (-B)
    let r := a % (-B)
    have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
    have hrB : r < B := by
      dsimp [r]
      rw [Int.emod_neg]
      exact Int.emod_lt_of_pos _ (by omega)
    have he : -B * q + r = a := Int.mul_ediv_add_emod a (-B)
    have hlt := digitRank_lt (by omega : 2 ≤ B) hr0 hrB (he ▸ haz)
    rw [he, h] at hlt
    obtain ⟨hqpos, hqmod⟩ := ih _ hlt q rfl
    have hs : negBaseSqDigitSum (-B) a = r ^ 2 + negBaseSqDigitSum (-B) q := by
      rw [← he]
      exact digitSum_cons (by omega) hr0 hrB
    constructor
    · intro _
      rw [hs]
      by_cases hqz : q = 0
      · rw [hqz, negBaseSqDigitSum_zero, add_zero]
        apply sq_pos_of_ne_zero
        intro hrz
        simp [hqz, hrz] at he
        exact haz he.symm
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (hqpos hqz)
    · have hbmod : (-B) % 2 = 1 := by
        obtain ⟨k, hk⟩ := hodd
        omega
      rw [hs, ← he]
      simp only [Int.add_emod, Int.sq_emod_two, hqmod, Int.mul_emod, hbmod,
        one_mul, Int.emod_emod, add_comm]

private theorem pair_congr_at (B : ℤ) (hB : 3 ≤ B) (hodd : Odd B)
    (a d : ℤ) (hd : 0 < d) (heven : Even d) (m : ℕ) (hm : Odd m)
    (hpow : d ≤ B ^ m) :
    ∃ n : ℤ, 0 ≤ n ∧
      (B + 1) ∣ negBaseSqDigitSum (-B) (a + n + d) -
        negBaseSqDigitSum (-B) (a + n) := by
  let A := blockMin B m + B ^ m - 1
  let C := blockMin B m + d - 1
  have hA0 : 0 ≤ A := (block_bounds B (by omega) m).2
  have hpow0 : 1 ≤ B ^ m := by
    have := pow_pos (show 0 < B by omega) m
    omega
  have hAn : blockMin B m ≤ A := by dsimp [A]; omega
  have hCn : blockMin B m ≤ C := by dsimp [C]; omega
  have hCx : C ≤ blockMin B m + B ^ m - 1 := by dsimp [C]; omega
  have hpm : (-B) ^ m = -(B ^ m) := hm.neg_pow B
  have hoddpow : B ^ m % 2 = 1 := Int.odd_iff.mp (hodd.pow)
  have hdm : d % 2 = 0 := Int.even_iff.mp heven
  have hsmC := (sum_properties B hB hodd C).2
  have hsmA := (sum_properties B hB hodd A).2
  have hE : Even (negBaseSqDigitSum (-B) C - negBaseSqDigitSum (-B) A - 1) := by
    apply Int.even_iff.mpr
    have hCA : C - A = d - B ^ m := by dsimp [C, A]; ring
    omega
  obtain ⟨z, hz⟩ := hE
  obtain ⟨k, hk⟩ := hodd
  have hk0 : 0 < k + 1 := by omega
  let c := z % (k + 1)
  have hc0 : 0 ≤ c := Int.emod_nonneg _ (by omega)
  have hck : c < k + 1 := Int.emod_lt_of_pos _ hk0
  have hcB : c + 1 < B := by omega
  let t := (a.natAbs : ℤ) + 2
  let q := -B * t + c + 1
  have hqa : q ≤ -(a.natAbs : ℤ) - 1 := by
    dsimp [q, t]
    have haa : 0 ≤ (a.natAbs : ℤ) := Int.natCast_nonneg _
    nlinarith
  let x := A + (-B) ^ m * q
  have hxa : a ≤ x := by
    have haa : a ≤ (a.natAbs : ℤ) := Int.le_natAbs
    have hmul := mul_le_mul_of_nonneg_right hpow0 (show 0 ≤ -q by omega)
    dsimp [x]
    rw [hpm]
    nlinarith
  refine ⟨x - a, by omega, ?_⟩
  have hx : a + (x - a) = x := by ring
  have hx' : x + d = C + (-B) ^ m * (q - 1) := by
    dsimp [x, A, C]
    rw [hpm]
    ring
  rw [hx, hx', sum_block B (by omega) m C (q - 1) hCn hCx]
  have hsx : negBaseSqDigitSum (-B) x =
      negBaseSqDigitSum (-B) A + negBaseSqDigitSum (-B) q :=
    sum_block B (by omega) m A q hAn le_rfl
  rw [hsx]
  have hq : q = -B * t + (c + 1) := by dsimp [q]; ring
  have hq' : q - 1 = -B * t + c := by dsimp [q]; ring
  rw [hq', hq, digitSum_cons (by omega) hc0 (by omega),
    digitSum_cons (by omega) (by omega) hcB]
  refine ⟨z / (k + 1), ?_⟩
  have hzdiv := Int.mul_ediv_add_emod z (k + 1)
  calc
    negBaseSqDigitSum (-B) C + (c ^ 2 + negBaseSqDigitSum (-B) t) -
        (negBaseSqDigitSum (-B) A + ((c + 1) ^ 2 + negBaseSqDigitSum (-B) t)) =
        2 * (z - c) := by nlinarith [hz]
    _ = (B + 1) * (z / (k + 1)) := by
      rw [hk]
      dsimp [c]
      nlinarith [hzdiv]

private theorem rank_in_block (B : ℤ) (hB : 2 ≤ B) (m : ℕ) (a : ℤ)
    (ha : digitRank a ≤ m) :
    blockMin B m ≤ a ∧ a ≤ blockMin B m + B ^ m - 1 := by
  induction m generalizing a with
  | zero =>
    have haz : a = 0 := by
      have := Int.natAbs_eq_zero (a := a)
      unfold digitRank at ha
      omega
    simp [haz, blockMin]
  | succ m ih =>
    by_cases haz : a = 0
    · simpa [haz] using block_bounds B hB (m + 1)
    let q := a / (-B)
    let r := a % (-B)
    have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
    have hrB : r < B := by
      dsimp [r]
      rw [Int.emod_neg]
      exact Int.emod_lt_of_pos _ (by omega)
    have he : -B * q + r = a := Int.mul_ediv_add_emod a (-B)
    have hlt := digitRank_lt hB hr0 hrB (he ▸ haz)
    rw [he] at hlt
    obtain ⟨hq, hq'⟩ := ih q (by omega)
    simp only [blockMin, pow_succ]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hq' (show 0 ≤ B by omega)]
    · nlinarith [mul_le_mul_of_nonneg_left hq (show 0 ≤ B by omega)]

private theorem pair_congr (B : ℤ) (hB : 3 ≤ B) (hodd : Odd B)
    (a d : ℤ) (hd : 0 < d) (heven : Even d) :
    ∃ n : ℤ, 0 ≤ n ∧
      (B + 1) ∣ negBaseSqDigitSum (-B) (a + n + d) -
        negBaseSqDigitSum (-B) (a + n) := by
  let m := 2 * d.natAbs + 1
  have hm : Odd m := ⟨d.natAbs, rfl⟩
  have hmle : d ≤ (m : ℤ) := by
    have := Int.le_natAbs (a := d)
    dsimp [m]
    omega
  have htwo : (m : ℤ) < (2 : ℤ) ^ m := by exact_mod_cast (show m < 2 ^ m from Nat.lt_two_pow_self)
  have hbase : (2 : ℤ) ^ m ≤ B ^ m :=
    pow_le_pow_left₀ (by decide : (0 : ℤ) ≤ 2) (by omega : (2 : ℤ) ≤ B) m
  exact pair_congr_at B hB hodd a d hd heven m hm (by omega)

private theorem pair_equal_of_multiple (B : ℤ) (hB : 3 ≤ B) (a d : ℤ)
    (hd : (B + 1) ∣ d) :
    ∃ n : ℤ, 0 ≤ n ∧
      negBaseSqDigitSum (-B) (a + n + d) = negBaseSqDigitSum (-B) (a + n) := by
  obtain ⟨k, hk⟩ := hd
  let y := -B * k
  let m := 2 * (digitRank y + digitRank k + 1)
  have hy := rank_in_block B (by omega) m y (by dsimp [m]; omega)
  have hkr := rank_in_block B (by omega) m k (by dsimp [m]; omega)
  have hpm : 1 ≤ (-B) ^ m := by
    dsimp [m]
    rw [pow_mul]
    have hsq : 1 ≤ (-B) ^ 2 := by nlinarith
    exact one_le_pow₀ hsq
  let t := (a.natAbs : ℤ) + (y.natAbs : ℤ) + 1
  let x := y + (-B) ^ m * t
  have hxa : a ≤ x := by
    have haabs := Int.le_natAbs (a := a)
    have hyabs := Int.natCast_natAbs y
    have hyl : -(y.natAbs : ℤ) ≤ y := by omega
    have ht : 0 ≤ t := by dsimp [t]; omega
    have hmul := mul_le_mul_of_nonneg_right hpm ht
    dsimp [x, t] at *
    nlinarith
  refine ⟨x - a, by omega, ?_⟩
  have hx : a + (x - a) = x := by ring
  have hxd : x + d = k + (-B) ^ m * t := by
    rw [hk]
    dsimp [x, y]
    ring
  rw [hx, hxd, sum_block B (by omega) m k t hkr.1 hkr.2]
  have hsx := sum_block B (by omega) m y t hy.1 hy.2
  change negBaseSqDigitSum (-B) k + negBaseSqDigitSum (-B) t =
    negBaseSqDigitSum (-B) (y + (-B) ^ m * t)
  rw [hsx]
  have hsy : negBaseSqDigitSum (-B) y = negBaseSqDigitSum (-B) k := by
    dsimp [y]
    rw [show -B * k = -B * k + 0 by ring, digitSum_cons (by omega) le_rfl (by omega)]
    simp
  rw [hsy]

private theorem pair_merge (B : ℤ) (hB : 3 ≤ B) (hodd : Odd B)
    (a c : ℤ) (hpar : a % 2 = c % 2) :
    ∃ n₁ n₂ : ℤ, 0 ≤ n₁ ∧ 0 ≤ n₂ ∧
      negBaseSqDigitSum (-B) (negBaseSqDigitSum (-B) (a + n₁) + n₂) =
        negBaseSqDigitSum (-B) (negBaseSqDigitSum (-B) (c + n₁) + n₂) := by
  wlog hac : a < c generalizing a c
  · by_cases heq : a = c
    · subst c
      exact ⟨0, 0, le_rfl, le_rfl, rfl⟩
    obtain ⟨n₁, n₂, hn₁, hn₂, he⟩ := this c a hpar.symm (by omega)
    exact ⟨n₁, n₂, hn₁, hn₂, he.symm⟩
  have hd : Even (c - a) := Int.even_iff.mpr (by omega)
  obtain ⟨n₁, hn₁, hdiv⟩ := pair_congr B hB hodd a (c - a) (by omega) hd
  have hcd : a + n₁ + (c - a) = c + n₁ := by ring
  rw [hcd] at hdiv
  obtain ⟨n₂, hn₂, he⟩ := pair_equal_of_multiple B hB
    (negBaseSqDigitSum (-B) (a + n₁))
    (negBaseSqDigitSum (-B) (c + n₁) - negBaseSqDigitSum (-B) (a + n₁)) hdiv
  refine ⟨n₁, n₂, hn₁, hn₂, ?_⟩
  have heq : negBaseSqDigitSum (-B) (a + n₁) + n₂ +
      (negBaseSqDigitSum (-B) (c + n₁) - negBaseSqDigitSum (-B) (a + n₁)) =
      negBaseSqDigitSum (-B) (c + n₁) + n₂ := by ring
  rw [heq] at he
  exact he.symm

private theorem sum_mul_pow (B : ℤ) (hB : 2 ≤ B) (m : ℕ) (a : ℤ) :
    negBaseSqDigitSum (-B) ((-B) ^ m * a) = negBaseSqDigitSum (-B) a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show (-B) ^ (m + 1) * a = -B * ((-B) ^ m * a) + 0 by
      rw [pow_succ]; ring, digitSum_cons hB le_rfl (by omega)]
    simpa using ih

private theorem singleton_good (B : ℤ) (hB : 3 ≤ B) (a : ℤ) :
    IsNegBaseGood (-B) {a} := by
  intro u hu
  obtain ⟨hu0, m, hm, hcycle⟩ := hu
  let k := a.natAbs + 1
  have htwo : (k : ℤ) < (2 : ℤ) ^ k := by
    exact_mod_cast (show k < 2 ^ k from Nat.lt_two_pow_self)
  have hbase : (2 : ℤ) ^ k ≤ ((-B) ^ 2) ^ k :=
    pow_le_pow_left₀ (by decide : (0 : ℤ) ≤ 2) (by nlinarith : (2 : ℤ) ≤ (-B) ^ 2) k
  have hpow : a < (-B) ^ (2 * k) := by
    have haabs := Int.le_natAbs (a := a)
    have hkabs : (a.natAbs : ℤ) < (k : ℤ) := by dsimp [k]; omega
    rw [pow_mul]
    omega
  let y := (-B) ^ (2 * k) * u
  have hpow0 : 0 < (-B) ^ (2 * k) := by
    rw [pow_mul]
    exact pow_pos (by nlinarith) _
  have hay : a < y := by
    have hum : 1 ≤ u := by omega
    have hmul := mul_le_mul_of_nonneg_left hum hpow0.le
    dsimp [y]
    nlinarith
  refine ⟨y - a, by omega, m, hm, ?_⟩
  intro t ht
  have hta : t = a := Finset.mem_singleton.mp ht
  subst t
  rw [show a + (y - a) = y by ring]
  cases m with
  | zero => omega
  | succ m =>
    simpa only [Function.iterate_succ_apply, y, sum_mul_pow B (by omega)] using hcycle

private theorem shift_ops (b : ℤ) (n : ℕ) :
    ((List.replicate n false).map fun op =>
      if op then negBaseSqDigitSum b else fun t => t + 1).foldr (· ∘ ·) id =
      fun t => t + (n : ℤ) := by
  induction n with
  | zero => funext t; simp
  | succ n ih =>
    simp only [List.replicate_succ, List.map_cons, List.foldr_cons, Bool.false_eq_true,
      ite_false, ih]
    funext t
    simp [Nat.cast_add, Nat.cast_one, add_assoc]

private theorem good_pullback_shift (B : ℤ) (hB : 3 ≤ B) (T : Finset ℤ)
    (hT : ∀ t ∈ T, 0 < t) (n : ℤ) (hn : 0 ≤ n)
    (hgood : IsNegBaseGood (-B) (T.image fun t => negBaseSqDigitSum (-B) (t + n))) :
    IsNegBaseGood (-B) T := by
  apply isNegBaseGood_of_image_comp (-B) (by omega) T hT (true :: List.replicate n.toNat false)
  simp only [List.map_cons, List.foldr_cons, ite_true, shift_ops, Int.toNat_of_nonneg hn]
  simpa only [Function.comp_def] using hgood

private theorem same_parity_good (B : ℤ) (hB : 3 ≤ B) (hodd : Odd B)
    (T : Finset ℤ) (hT : ∀ t ∈ T, 0 < t)
    (hpar : ∀ a ∈ T, ∀ c ∈ T, a % 2 = c % 2) : IsNegBaseGood (-B) T := by
  induction h : T.card using Nat.strong_induction_on generalizing T with
  | ind n ih =>
    by_cases hsmall : T.card ≤ 1
    · obtain ⟨a, ha⟩ := Finset.card_le_one_iff_subset_singleton.mp hsmall
      intro u hu
      obtain ⟨m, hm, k, hk, hgood⟩ := singleton_good B hB a u hu
      exact ⟨m, hm, k, hk, fun t ht => hgood t (ha ht)⟩
    obtain ⟨a, ha, c, hc, hac⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
    obtain ⟨n₁, n₂, hn₁, hn₂, hmerge⟩ := pair_merge B hB hodd a c (hpar a ha c hc)
    let F := fun t => negBaseSqDigitSum (-B) (negBaseSqDigitSum (-B) (t + n₁) + n₂)
    let U := T.image F
    have hU : ∀ u ∈ U, 0 < u := by
      intro u hu
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
      have ht0 : 0 < t + n₁ := by have := hT t ht; omega
      have hs0 := (sum_properties B hB hodd (t + n₁)).1 ht0.ne'
      exact (sum_properties B hB hodd _).1 (by omega)
    have hUpar : ∀ u ∈ U, ∀ v ∈ U, u % 2 = v % 2 := by
      intro u hu v hv
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hv
      have ht1 := (sum_properties B hB hodd (t + n₁)).2
      have hs1 := (sum_properties B hB hodd (s + n₁)).2
      have ht2 := (sum_properties B hB hodd (negBaseSqDigitSum (-B) (t + n₁) + n₂)).2
      have hs2 := (sum_properties B hB hodd (negBaseSqDigitSum (-B) (s + n₁) + n₂)).2
      have hts := hpar t ht s hs
      dsimp [F]
      omega
    have hlt : U.card < n := by
      have hle : U.card ≤ T.card := Finset.card_image_le
      have hne : U.card ≠ T.card := by
        intro heq
        have hinj : Set.InjOn F T := Finset.card_image_iff.mp heq
        exact hac (hinj ha hc hmerge)
      omega
    have hgoodU := ih U.card hlt U hU hUpar rfl
    apply good_pullback_shift B hB T hT n₁ hn₁
    let V := T.image fun t => negBaseSqDigitSum (-B) (t + n₁)
    have hV : ∀ v ∈ V, 0 < v := by
      intro v hv
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hv
      exact (sum_properties B hB hodd _).1 (by have := hT t ht; omega)
    apply good_pullback_shift B hB V hV n₂ hn₂
    simpa only [V, U, F, Finset.image_image, Function.comp_def] using hgoodU

@[expose] public section

/-- **Arithmetic progressions of happy numbers in odd negative bases.** Let $b \le -3$ be an odd
integer. For every natural number $N$ there is an integer $n$ such that $n + 2i$ is $b$-happy for
every natural number $i < N$. Thus there are arbitrarily long finite arithmetic progressions with
common difference $2$ of $b$-happy integers.

This is part (4) of the theorem of Grundman and Harris.

Source: Helen G. Grundman, *Closing an Open Problem on Negative Base Happy Numbers*, The Fibonacci
Quarterly 62 (2024), Article 62-2/grundman11162023, Theorem 1.1. -/
public theorem isNegBaseHappy_two_consecutive_runs_odd (b : ℤ) (hb : b ≤ -3)
    (hodd : Odd b) (N : ℕ) :
    ∃ n : ℤ, ∀ i < N, IsNegBaseHappy b (n + 2 * i) := by
  let T : Finset ℤ := (Finset.range N).image fun (i : ℕ) => 1 + 2 * (i : ℤ)
  have hT : ∀ t ∈ T, 0 < t := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    omega
  have hpar : ∀ a ∈ T, ∀ c ∈ T, a % 2 = c % 2 := by
    intro a ha c hc
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc
    omega
  have hgood : IsNegBaseGood b T := by
    simpa only [neg_neg] using same_parity_good (-b) (by omega) hodd.neg T hT hpar
  have hs1 : negBaseSqDigitSum b 1 = 1 := by
    have hh := digitSum_cons (B := -b) (q := 0) (d := 1) (by omega) (by omega) (by omega)
    simpa [negBaseSqDigitSum_zero] using hh
  have hcycle : (1 : ℤ) ∈ negBaseSqDigitCycles b := ⟨by omega, 1, by omega, by simpa using hs1⟩
  obtain ⟨n, _, k, hk, h⟩ := hgood 1 hcycle
  refine ⟨n + 1, ?_⟩
  intro i hi
  refine ⟨k, hk, ?_⟩
  have hm : 1 + 2 * (i : ℤ) ∈ T := Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)
  simpa only [add_assoc, add_comm, add_left_comm] using h _ hm
end

end MetaMathlibExt
