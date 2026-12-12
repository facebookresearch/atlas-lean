/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Exact division of two additive shares by a public integer

For `n ≠ 0`, read `x : ZMod n` through its unsigned lift `x.val ∈ {0, …, n - 1}` and its signed
lift `x.val - 1{x.val ≥ n'} · n`, where `n' = ⌈n / 2⌉`. The signed lift is core's balanced residue
`Int.bmod x.val n` (`bmod_val_eq`), which reads the midpoint of an even modulus as `-(n / 2)`.
Dividing `x` by an integer `d` takes the floor quotient of the signed lift and reduces it modulo
`n` (`rdiv`); for `n = 0`, where `ZMod 0 = ℤ`, the same formula divides `|x|` instead. For additive
shares `a₀ + a₁ = a` of `ZMod n` and `0 < d < n`, the quotient of `a` is the sum of the shares'
quotients plus `corr · n¹ + 1 - C - B`, where `n = n¹ · d + n⁰` with `0 ≤ n⁰ < d`, `corr` compares
the signs of `a` and of the shares, `B` depends on the shares' signs and remainders modulo `d`, and
`C` also on `corr` (`rdiv_add_rdiv_add_correction`). For `n = 2 ^ ℓ` and `d = 2 ^ s` with
`0 < s < ℓ`, `rdiv · d` is arithmetic right shift by `s`, and the correction becomes
`corr · 2 ^ (ℓ - s)` plus the carry of the shares' low `s` bits
(`rdiv_pow_two_add_rdiv_pow_two_add_correction`).

The proof of general division follows the source's Appendix C. The signed lift of `a` is the sum
of the shares' signed lifts plus `corr · n` (`bmod_val_of_add_eq`). Splitting each lift into its
quotient and remainder by `d` leaves the remainder sum `A`, which lies between `-2d + 2` and
`2d - 2` (`remainderSum_mem_Icc`), so that its floor quotient by `d` is `1 - C`
(`fdiv_remainderSum`). The identity then holds in `ℤ` before the reduction modulo `n`
(`fdiv_add_fdiv_add_correction`). This is arithmetic correctness, not a protocol: computing shares
of `corr`, `B` and `C` is a separate matter.

Source: Rathee et al., *CrypTFlow2: Practical 2-Party Secure Inference*,
[§4.1, Equation (2), Theorem 4.1, Corollary 4.2 and
Appendix C](https://arxiv.org/abs/2010.06457v1).
-/

@[expose] public section

namespace Cslib.Crypto.PPML.ShareDivision

variable {n : ℕ}

-- The threshold `n' = ⌈n / 2⌉` (`ceilHalf_eq_ceil`): unsigned lifts at or above it read as
-- negative.
def ceilHalf (n : ℕ) : ℕ := (n + 1) / 2

-- The indicator `1{x_u ≥ n'}` of the unsigned lift `x_u = x.val`.
def negBit (x : ZMod n) : ℤ := if ceilHalf n ≤ x.val then 1 else 0

/-- **Signed division of a residue modulo a positive `n` by an integer.**
For `x : ZMod n` and `d : ℤ`, `rdiv x d` is the floor quotient `Int.fdiv (Int.bmod x.val n) d`,
cast to `ZMod n`, where `Int.fdiv` rounds the quotient toward `-∞` (it is `0` when `d = 0`). For
`n ≠ 0` this is signed division: `x.val ∈ {0, …, n - 1}` is the unsigned lift of `x`, and the
balanced residue `Int.bmod x.val n` is its signed lift, `x.val - n` if `x.val ≥ n'` and `x.val`
otherwise, for the threshold `n' = ⌈n / 2⌉`, computed as `(n + 1) / 2` in `ℕ`. For `n = 0` it is
not: `ZMod 0 = ℤ`, `x.val` is `x.natAbs` and `Int.bmod x.natAbs 0 = x.natAbs`, so `rdiv x d` is the
floor quotient of `|x|` by `d`, not signed floor division of `x`.

Source: Rathee et al., *CrypTFlow2: Practical 2-Party Secure Inference*,
[Equation (2)](https://arxiv.org/abs/2010.06457v1). -/
def rdiv (x : ZMod n) (d : ℤ) : ZMod n := ((((x.val : ℤ).bmod n).fdiv d : ℤ) : ZMod n)

-- The correction `corr`: `-1` when `a` reads as negative and both shares as nonnegative, `1` when
-- `a` reads as nonnegative and both shares as negative, and `0` otherwise.
def corr (a a₀ a₁ : ZMod n) : ℤ :=
  if ceilHalf n ≤ a.val ∧ a₀.val < ceilHalf n ∧ a₁.val < ceilHalf n then -1
  else if a.val < ceilHalf n ∧ ceilHalf n ≤ a₀.val ∧ ceilHalf n ≤ a₁.val then 1
  else 0

-- The remainder sum `A = a₀⁰ + a₁⁰ - (1{a₀ ≥ n'} + 1{a₁ ≥ n'} - corr) · n⁰`, where `a_b⁰` and
-- `n⁰` are the remainders of the lift of `a_b` and of `n` modulo `d`.
def remainderSum (d : ℤ) (a a₀ a₁ : ZMod n) : ℤ :=
  (a₀.val : ℤ) % d + (a₁.val : ℤ) % d - (negBit a₀ + negBit a₁ - corr a a₀ a₁) * ((n : ℤ) % d)

-- The term `B = idiv(a₀⁰ - 1{a₀ ≥ n'} · n⁰, d) + idiv(a₁⁰ - 1{a₁ ≥ n'} · n⁰, d)`.
def shareQuotients (d : ℤ) (a₀ a₁ : ZMod n) : ℤ :=
  ((a₀.val : ℤ) % d - negBit a₀ * ((n : ℤ) % d)).fdiv d +
    ((a₁.val : ℤ) % d - negBit a₁ * ((n : ℤ) % d)).fdiv d

-- The count `C = 1{A < d} + 1{A < 0} + 1{A < -d}`.
def comparisonCount (d : ℤ) (a a₀ a₁ : ZMod n) : ℤ :=
  (if remainderSum d a a₀ a₁ < d then 1 else 0) + (if remainderSum d a a₀ a₁ < 0 then 1 else 0) +
    if remainderSum d a a₀ a₁ < -d then 1 else 0

-- `n' = ⌈n / 2⌉`.
theorem ceilHalf_eq_ceil (n : ℕ) : (ceilHalf n : ℤ) = ⌈(n : ℚ) / 2⌉ := by
  have h := Rat.ceil_natCast_div_natCast n 2
  push_cast at h
  rw [h]
  unfold ceilHalf
  omega

-- For every `n`, the balanced residue of the unsigned lift is the signed lift
-- `x_u - 1{x_u ≥ n'} · n`, in the page's indicator.
theorem bmod_val_eq (x : ZMod n) : Int.bmod (x.val : ℤ) n = x.val - negBit x * n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [negBit, ceilHalf, Int.bmod]
  · have : NeZero n := ⟨hn.ne'⟩
    have hx := ZMod.val_lt x
    have hmod : (x.val : ℤ) % (n : ℤ) = x.val := Int.emod_eq_of_lt (by omega) (by omega)
    unfold negBit ceilHalf
    rw [Int.bmod_def, hmod]
    split_ifs <;> omega

-- The signed lift of `a = a₀ + a₁` is the sum of the shares' signed lifts plus `corr · n`.
theorem bmod_val_of_add_eq [NeZero n] {a a₀ a₁ : ZMod n} (ha : a₀ + a₁ = a) :
    Int.bmod (a.val : ℤ) n =
      Int.bmod (a₀.val : ℤ) n + Int.bmod (a₁.val : ℤ) n + corr a a₀ a₁ * n := by
  subst ha
  have h₀ := ZMod.val_lt a₀
  have h₁ := ZMod.val_lt a₁
  have hsum : (a₀ + a₁).val + (if n ≤ a₀.val + a₁.val then n else 0) = a₀.val + a₁.val := by
    split_ifs with h
    · exact (ZMod.val_add_val_of_le h).symm
    · rw [ZMod.val_add_of_lt (not_le.mp h), Nat.add_zero]
  simp only [bmod_val_eq]
  unfold negBit corr ceilHalf
  split_ifs at hsum ⊢ <;> omega

-- The floor quotient of a signed lift, split along `x_u = x_u¹ · d + x_u⁰` and `n = n¹ · d + n⁰`.
theorem fdiv_bmod_val (x : ZMod n) {d : ℤ} (hd : 0 < d) :
    (Int.bmod (x.val : ℤ) n).fdiv d = (x.val : ℤ) / d - negBit x * ((n : ℤ) / d) +
      ((x.val : ℤ) % d - negBit x * ((n : ℤ) % d)).fdiv d := by
  rw [Int.fdiv_eq_ediv_of_nonneg _ hd.le, Int.fdiv_eq_ediv_of_nonneg _ hd.le]
  have hx := Int.mul_ediv_add_emod (x.val : ℤ) d
  have hn := Int.mul_ediv_add_emod (n : ℤ) d
  have key : Int.bmod (x.val : ℤ) n = ((x.val : ℤ) % d - negBit x * ((n : ℤ) % d)) +
      ((x.val : ℤ) / d - negBit x * ((n : ℤ) / d)) * d := by
    rw [bmod_val_eq]
    linear_combination -hx + negBit x * hn
  rw [key, Int.add_mul_ediv_right _ _ hd.ne']
  ring

-- The same split for the signed lift of `a = a₀ + a₁`, whose remainder part is `A`.
theorem fdiv_bmod_val_of_add_eq [NeZero n] {d : ℤ} (hd : 0 < d) {a a₀ a₁ : ZMod n}
    (ha : a₀ + a₁ = a) :
    (Int.bmod (a.val : ℤ) n).fdiv d = (a₀.val : ℤ) / d + (a₁.val : ℤ) / d -
      (negBit a₀ + negBit a₁ - corr a a₀ a₁) * ((n : ℤ) / d) + (remainderSum d a a₀ a₁).fdiv d := by
  rw [Int.fdiv_eq_ediv_of_nonneg _ hd.le, Int.fdiv_eq_ediv_of_nonneg _ hd.le]
  have h₀ := Int.mul_ediv_add_emod (a₀.val : ℤ) d
  have h₁ := Int.mul_ediv_add_emod (a₁.val : ℤ) d
  have hn := Int.mul_ediv_add_emod (n : ℤ) d
  have key : Int.bmod (a.val : ℤ) n = remainderSum d a a₀ a₁ + ((a₀.val : ℤ) / d +
      (a₁.val : ℤ) / d - (negBit a₀ + negBit a₁ - corr a a₀ a₁) * ((n : ℤ) / d)) * d := by
    rw [bmod_val_of_add_eq ha]
    simp only [bmod_val_eq]
    unfold remainderSum
    linear_combination -h₀ - h₁ + (negBit a₀ + negBit a₁ - corr a a₀ a₁) * hn
  rw [key, Int.add_mul_ediv_right _ _ hd.ne']
  ring

-- For any residues, the remainder sum lies between `-2d + 2` and `2d - 2`.
theorem remainderSum_mem_Icc {d : ℤ} (hd : 0 < d) (a a₀ a₁ : ZMod n) :
    remainderSum d a a₀ a₁ ∈ Set.Icc (-2 * d + 2) (2 * d - 2) := by
  rw [Set.mem_Icc]
  have r₀ := Int.emod_nonneg (a₀.val : ℤ) hd.ne'
  have r₀' := Int.emod_lt_of_pos (a₀.val : ℤ) hd
  have r₁ := Int.emod_nonneg (a₁.val : ℤ) hd.ne'
  have r₁' := Int.emod_lt_of_pos (a₁.val : ℤ) hd
  have rn := Int.emod_nonneg (n : ℤ) hd.ne'
  have rn' := Int.emod_lt_of_pos (n : ℤ) hd
  unfold remainderSum corr negBit
  split_ifs <;> omega

-- On that range, the floor quotient of `A` by `d` is `1 - C`.
theorem fdiv_remainderSum {d : ℤ} (hd : 0 < d) (a a₀ a₁ : ZMod n) :
    (remainderSum d a a₀ a₁).fdiv d = 1 - comparisonCount d a a₀ a₁ := by
  obtain ⟨hlo, hhi⟩ := remainderSum_mem_Icc hd a a₀ a₁
  rw [Int.fdiv_eq_ediv_of_nonneg _ hd.le]
  unfold comparisonCount
  generalize remainderSum d a a₀ a₁ = A at hlo hhi ⊢
  rcases lt_or_ge A (-d) with h | h
  · rw [(Int.ediv_eq_iff_of_pos hd (y := -2)).2 ⟨by omega, by omega⟩]
    split_ifs <;> omega
  rcases lt_or_ge A 0 with h' | h'
  · rw [(Int.ediv_eq_iff_of_pos hd (y := -1)).2 ⟨by omega, by omega⟩]
    split_ifs <;> omega
  rcases lt_or_ge A d with h'' | h''
  · rw [(Int.ediv_eq_iff_of_pos hd (y := 0)).2 ⟨by omega, by omega⟩]
    split_ifs <;> omega
  · rw [(Int.ediv_eq_iff_of_pos hd (y := 1)).2 ⟨by omega, by omega⟩]
    split_ifs <;> omega

-- The identity before the reduction modulo `n`: it holds in `ℤ`, for every `d > 0`.
theorem fdiv_add_fdiv_add_correction [NeZero n] {d : ℤ} (hd : 0 < d) {a a₀ a₁ : ZMod n}
    (ha : a₀ + a₁ = a) :
    (Int.bmod (a₀.val : ℤ) n).fdiv d + (Int.bmod (a₁.val : ℤ) n).fdiv d +
        (corr a a₀ a₁ * ((n : ℤ) / d) + 1 - comparisonCount d a a₀ a₁ - shareQuotients d a₀ a₁) =
      (Int.bmod (a.val : ℤ) n).fdiv d := by
  rw [fdiv_bmod_val_of_add_eq hd ha, fdiv_remainderSum hd, fdiv_bmod_val a₀ hd,
    fdiv_bmod_val a₁ hd]
  unfold shareQuotients
  ring

/-- **Exact division of two additive shares by a public integer.**
Let `d` be an integer with `0 < d < n`, and let `a₀ + a₁ = a` in `ZMod n`; write `a_u`, `a₀`,
`a₁` also for the lifts `a.val`, `a₀.val`, `a₁.val ∈ {0, …, n - 1}`. Let `n' = ⌈n / 2⌉`, computed
as `(n + 1) / 2`; let `1{·}` be `1` when its condition holds and `0` otherwise; let `idiv` be
`Int.fdiv`, which rounds the quotient toward `-∞`, so that
`rdiv x d = idiv(x.val - 1{x.val ≥ n'} · n, d)` cast to `ZMod n` (the integer
`x.val - 1{x.val ≥ n'} · n` is `Int.bmod x.val n`). Let `n¹ = n / d` and `n⁰ = n % d`, so that
`n = n¹ · d + n⁰` with `0 ≤ n⁰ < d`, and let `a_b⁰ = a_b % d`. Let `corr` be `-1` if `a_u ≥ n'`,
`a₀ < n'` and `a₁ < n'`; `1` if `a_u < n'`, `a₀ ≥ n'` and `a₁ ≥ n'`; and `0` otherwise. With
`A = a₀⁰ + a₁⁰ - (1{a₀ ≥ n'} + 1{a₁ ≥ n'} - corr) · n⁰`,
`B = idiv(a₀⁰ - 1{a₀ ≥ n'} · n⁰, d) + idiv(a₁⁰ - 1{a₁ ≥ n'} · n⁰, d)` and
`C = 1{A < d} + 1{A < 0} + 1{A < -d}`, the identity
`rdiv a₀ d + rdiv a₁ d + (corr · n¹ + 1 - C - B) = rdiv a d` holds in `ZMod n`.

Source: Rathee et al., *CrypTFlow2: Practical 2-Party Secure Inference*,
[Theorem 4.1](https://arxiv.org/abs/2010.06457v1). -/
theorem rdiv_add_rdiv_add_correction {d : ℤ} (hd : 0 < d) (hdn : d < n) {a a₀ a₁ : ZMod n}
    (ha : a₀ + a₁ = a) :
    rdiv a₀ d + rdiv a₁ d +
        ((corr a a₀ a₁ * ((n : ℤ) / d) + 1 - comparisonCount d a a₀ a₁ - shareQuotients d a₀ a₁ :
          ℤ) : ZMod n) = rdiv a d := by
  have : NeZero n := ⟨by omega⟩
  unfold rdiv
  rw [← fdiv_add_fdiv_add_correction hd ha]
  push_cast
  ring

/-- **Exact arithmetic right shift of two additive shares.** For `0 < s < ℓ` and
`a₀ + a₁ = a` in `ZMod (2 ^ ℓ)`, arithmetic right shift is `rdiv x ((2 : ℤ) ^ s)`:
divide the signed two's-complement lift by `2 ^ s`, rounding toward negative infinity,
then reduce modulo `2 ^ ℓ`. The unsigned low part of share `aᵦ` is `aᵦ.val % 2 ^ s`.

The signed wrap-around correction `corr a a₀ a₁` is `-1` when `a` is negative and both
shares are nonnegative, `1` when `a` is nonnegative and both shares are negative, and
`0` otherwise; negativity means the unsigned lift is at least `2 ^ (ℓ - 1)`.
The sum of the shifted shares, `corr · 2 ^ (ℓ - s)`, and the low-part carry equals
the shift of `a` exactly, for every pair of shares, with no failure event or `±1` error.
This is the power-of-two specialization of `rdiv_add_rdiv_add_correction`. The restriction
`0 < s` is retained from the target statement. Corollary 4.2 does not state it explicitly, and
the proof does not use it, so the hypothesis is named `_hs`.

Source: Rathee et al., *CrypTFlow2: Practical 2-Party Secure Inference*,
[arXiv:2010.06457v1](https://arxiv.org/abs/2010.06457v1), rendered p. 8,
§4.1.1, Corollary 4.2; its protocol application is Algorithm 5, §4.2.1; ACM CCS 2020,
DOI 10.1145/3372297.3417274. -/
theorem rdiv_pow_two_add_rdiv_pow_two_add_correction
    (ℓ s : ℕ) (_hs : 0 < s) (hsℓ : s < ℓ) (a a₀ a₁ : ZMod (2 ^ ℓ))
    (ha : a₀ + a₁ = a) :
    rdiv a₀ ((2 : ℤ) ^ s) + rdiv a₁ ((2 : ℤ) ^ s) +
        ((corr a a₀ a₁ * (2 : ℤ) ^ (ℓ - s) +
          (if 2 ^ s ≤ a₀.val % 2 ^ s + a₁.val % 2 ^ s then 1 else 0) : ℤ) :
          ZMod (2 ^ ℓ)) =
      rdiv a ((2 : ℤ) ^ s) := by
  have hd : (0 : ℤ) < 2 ^ s := by positivity
  have hn : ((2 ^ ℓ : ℕ) : ℤ) = 2 ^ (ℓ - s) * 2 ^ s := by
    rw [← pow_add, Nat.sub_add_cancel hsℓ.le]
    norm_cast
  have hdn : (2 : ℤ) ^ s < ((2 ^ ℓ : ℕ) : ℤ) := by
    push_cast
    exact pow_lt_pow_right₀ (by norm_num) hsℓ
  have hq : ((2 ^ ℓ : ℕ) : ℤ) / 2 ^ s = 2 ^ (ℓ - s) := by
    rw [hn, Int.mul_ediv_cancel _ hd.ne']
  have hr : ((2 ^ ℓ : ℕ) : ℤ) % 2 ^ s = 0 := by
    rw [hn, Int.mul_emod_left]
  have hB : shareQuotients (2 ^ s) a₀ a₁ = 0 := by
    unfold shareQuotients
    rw [hr, mul_zero, sub_zero, mul_zero, sub_zero, Int.fdiv_eq_ediv_of_nonneg _ hd.le,
      Int.fdiv_eq_ediv_of_nonneg _ hd.le,
      Int.ediv_eq_zero_of_lt (Int.emod_nonneg _ hd.ne') (Int.emod_lt_of_pos _ hd),
      Int.ediv_eq_zero_of_lt (Int.emod_nonneg _ hd.ne') (Int.emod_lt_of_pos _ hd), add_zero]
  have hC : 1 - comparisonCount (2 ^ s) a a₀ a₁ =
      if 2 ^ s ≤ a₀.val % 2 ^ s + a₁.val % 2 ^ s then 1 else 0 := by
    have hA : remainderSum (2 ^ s) a a₀ a₁ = ((a₀.val % 2 ^ s + a₁.val % 2 ^ s : ℕ) : ℤ) := by
      unfold remainderSum
      rw [hr, mul_zero, sub_zero]
      norm_cast
    unfold comparisonCount
    rw [hA]
    have hcast : ((2 ^ s : ℕ) : ℤ) = 2 ^ s := by norm_cast
    split_ifs <;> omega
  rw [← rdiv_add_rdiv_add_correction hd hdn ha, hq, hB, ← hC]
  congr 2
  ring

end Cslib.Crypto.PPML.ShareDivision
