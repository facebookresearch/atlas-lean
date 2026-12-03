/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PPML.DReLUFromMSB
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Tactic.LinearCombination

/-!
# Exact division of two additive shares by a public integer

Read `x : ZMod n` through its unsigned lift `x.val`, in `{0, …, n - 1}` for `n ≠ 0`, and its
signed lift `x.val - 1{x.val ≥ n'} · n`, where `n' = ⌈n / 2⌉`. For odd `n` the signed lift is
Mathlib's `ZMod.valMinAbs` (`signedLift_eq_valMinAbs`), and for `n = 2 ^ ℓ` it is the
two's-complement reading `DReLUFromMSB.toSigned` (`signedLift_eq_toSigned`). Dividing `x` by an
integer `d` takes the floor quotient of the signed lift and reduces it modulo `n` (`rdiv`). For
additive shares `a₀ + a₁ = a` of `ZMod n` and `0 < d < n`, the quotient of `a` is the sum of the
shares' quotients plus `corr · n¹ + 1 - C - B`, where `n = n¹ · d + n⁰` with `0 ≤ n⁰ < d`, `corr`
compares the signs of `a` and of the shares, and `B` and `C` depend on the shares' remainders
modulo `d` (`rdiv_add_rdiv_add_correction`).

The proof follows the source's appendix. The signed lift of `a` is the sum of the shares' signed
lifts plus `corr · n` (`signedLift_of_add_eq`). Splitting each lift into its quotient and
remainder by `d` leaves the remainder sum `A`, which lies between `-2d + 2` and `2d - 2`
(`remainderSum_mem_Icc`), so that its floor quotient by `d` is `1 - C` (`fdiv_remainderSum`). The
identity then holds in `ℤ` before the reduction modulo `n` (`fdiv_add_fdiv_add_correction`). This
is arithmetic correctness, not a protocol: computing shares of `corr`, `B` and `C` is a separate
matter.

Source: Rathee et al., *CrypTFlow2: Practical 2-Party Secure Inference*,
[§4.1, Equation (2), Theorem 4.1 and Appendix C](https://arxiv.org/abs/2010.06457v1).
-/

@[expose] public section

namespace Cslib.Crypto.PPML.ShareDivision

variable {n : ℕ}

-- The threshold `n' = ⌈n / 2⌉` (`ceilHalf_eq_ceil`): unsigned lifts at or above it read as
-- negative.
def ceilHalf (n : ℕ) : ℕ := (n + 1) / 2

-- The indicator `1{x_u ≥ n'}` of the unsigned lift `x_u = x.val`.
def negBit (x : ZMod n) : ℤ := if ceilHalf n ≤ x.val then 1 else 0

-- The signed lift `x_u - 1{x_u ≥ n'} · n`.
def signedLift (x : ZMod n) : ℤ := x.val - negBit x * n

/-- **Signed division of a residue modulo `n` by an integer.**
For `x : ZMod n` and `d : ℤ`, `rdiv x d` is the floor quotient
`Int.fdiv (x.val - 1{x.val ≥ n'} · n) d`, cast to `ZMod n`. Here `x.val` is the unsigned lift of
`x`, in `{0, …, n - 1}` when `n ≠ 0` (for `n = 0`, `ZMod 0 = ℤ` and `x.val` is the absolute value
of `x`); the threshold `n' = ⌈n / 2⌉` is computed as `(n + 1) / 2` in `ℕ`; `1{·}` is `1` when its
condition holds and `0` otherwise; and `Int.fdiv` rounds the quotient toward `-∞` (it is `0` when
`d = 0`).

Source: Rathee et al., *CrypTFlow2: Practical 2-Party Secure Inference*,
[Equation (2)](https://arxiv.org/abs/2010.06457v1). -/
def rdiv (x : ZMod n) (d : ℤ) : ZMod n := ((signedLift x).fdiv d : ℤ)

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
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  · rw [show ceilHalf (2 * k) = k by unfold ceilHalf; omega, eq_comm, Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  · rw [show ceilHalf (2 * k + 1) = k + 1 by unfold ceilHalf; omega, eq_comm, Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith

-- For odd `n`, the signed lift is Mathlib's `ZMod.valMinAbs`. For even `n ≥ 2` the two differ at
-- `x.val = n / 2`, which `ZMod.valMinAbs` reads as `n / 2` and the signed lift as `-(n / 2)`.
theorem signedLift_eq_valMinAbs (hn : Odd n) (x : ZMod n) : signedLift x = x.valMinAbs := by
  obtain ⟨k, rfl⟩ := hn
  have := ZMod.val_lt x
  rw [ZMod.valMinAbs_def_pos]
  unfold signedLift negBit ceilHalf
  split_ifs <;> omega

-- For `n = 2 ^ ℓ`, the signed lift is the two's-complement reading `DReLUFromMSB.toSigned`.
theorem signedLift_eq_toSigned (ℓ : ℕ) (x : ZMod (2 ^ ℓ)) :
    signedLift x = DReLUFromMSB.toSigned ℓ x.val := by
  have : NeZero (2 ^ ℓ) := ⟨by positivity⟩
  have hx := ZMod.val_lt x
  unfold signedLift negBit ceilHalf DReLUFromMSB.toSigned
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  split_ifs <;> omega

-- The signed lift of `a = a₀ + a₁` is the sum of the shares' signed lifts plus `corr · n`.
theorem signedLift_of_add_eq [NeZero n] {a a₀ a₁ : ZMod n} (ha : a₀ + a₁ = a) :
    signedLift a = signedLift a₀ + signedLift a₁ + corr a a₀ a₁ * n := by
  subst ha
  have h₀ := ZMod.val_lt a₀
  have h₁ := ZMod.val_lt a₁
  have hsum : (a₀ + a₁).val + (if n ≤ a₀.val + a₁.val then n else 0) = a₀.val + a₁.val := by
    split_ifs with h
    · exact (ZMod.val_add_val_of_le h).symm
    · rw [ZMod.val_add_of_lt (not_le.mp h), Nat.add_zero]
  unfold signedLift negBit corr ceilHalf
  split_ifs at hsum ⊢ <;> omega

-- The floor quotient of a signed lift, split along `x_u = x_u¹ · d + x_u⁰` and `n = n¹ · d + n⁰`.
theorem fdiv_signedLift (x : ZMod n) {d : ℤ} (hd : 0 < d) :
    (signedLift x).fdiv d = (x.val : ℤ) / d - negBit x * ((n : ℤ) / d) +
      ((x.val : ℤ) % d - negBit x * ((n : ℤ) % d)).fdiv d := by
  rw [Int.fdiv_eq_ediv_of_nonneg _ hd.le, Int.fdiv_eq_ediv_of_nonneg _ hd.le]
  have hx := Int.mul_ediv_add_emod (x.val : ℤ) d
  have hn := Int.mul_ediv_add_emod (n : ℤ) d
  have key : signedLift x = ((x.val : ℤ) % d - negBit x * ((n : ℤ) % d)) +
      ((x.val : ℤ) / d - negBit x * ((n : ℤ) / d)) * d := by
    unfold signedLift
    linear_combination -hx + negBit x * hn
  rw [key, Int.add_mul_ediv_right _ _ hd.ne']
  ring

-- The same split for the signed lift of `a = a₀ + a₁`, whose remainder part is `A`.
theorem fdiv_signedLift_of_add_eq [NeZero n] {d : ℤ} (hd : 0 < d)
    {a a₀ a₁ : ZMod n} (ha : a₀ + a₁ = a) :
    (signedLift a).fdiv d = (a₀.val : ℤ) / d + (a₁.val : ℤ) / d -
      (negBit a₀ + negBit a₁ - corr a a₀ a₁) * ((n : ℤ) / d) + (remainderSum d a a₀ a₁).fdiv d := by
  rw [Int.fdiv_eq_ediv_of_nonneg _ hd.le, Int.fdiv_eq_ediv_of_nonneg _ hd.le]
  have h₀ := Int.mul_ediv_add_emod (a₀.val : ℤ) d
  have h₁ := Int.mul_ediv_add_emod (a₁.val : ℤ) d
  have hn := Int.mul_ediv_add_emod (n : ℤ) d
  have key : signedLift a = remainderSum d a a₀ a₁ + ((a₀.val : ℤ) / d + (a₁.val : ℤ) / d -
      (negBit a₀ + negBit a₁ - corr a a₀ a₁) * ((n : ℤ) / d)) * d := by
    rw [signedLift_of_add_eq ha]
    unfold signedLift remainderSum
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

private theorem ediv_eq_of_mul_le_of_lt {A d q : ℤ} (hd : 0 < d) (h₁ : q * d ≤ A)
    (h₂ : A < (q + 1) * d) : A / d = q := by
  have := (Int.le_ediv_iff_mul_le hd).2 h₁
  have := (Int.ediv_lt_iff_lt_mul hd).2 h₂
  omega

-- On that range, the floor quotient of `A` by `d` is `1 - C`.
theorem fdiv_remainderSum {d : ℤ} (hd : 0 < d) (a a₀ a₁ : ZMod n) :
    (remainderSum d a a₀ a₁).fdiv d = 1 - comparisonCount d a a₀ a₁ := by
  obtain ⟨hlo, hhi⟩ := remainderSum_mem_Icc hd a a₀ a₁
  rw [Int.fdiv_eq_ediv_of_nonneg _ hd.le]
  unfold comparisonCount
  generalize remainderSum d a a₀ a₁ = A at hlo hhi ⊢
  rcases lt_or_ge A (-d) with h | h
  · rw [ediv_eq_of_mul_le_of_lt hd (q := -2) (by omega) (by omega)]
    split_ifs <;> omega
  rcases lt_or_ge A 0 with h' | h'
  · rw [ediv_eq_of_mul_le_of_lt hd (q := -1) (by omega) (by omega)]
    split_ifs <;> omega
  rcases lt_or_ge A d with h'' | h''
  · rw [ediv_eq_of_mul_le_of_lt hd (q := 0) (by omega) (by omega)]
    split_ifs <;> omega
  · rw [ediv_eq_of_mul_le_of_lt hd (q := 1) (by omega) (by omega)]
    split_ifs <;> omega

-- The identity before the reduction modulo `n`: it holds in `ℤ`, for every `d > 0`.
theorem fdiv_add_fdiv_add_correction [NeZero n] {d : ℤ} (hd : 0 < d) {a a₀ a₁ : ZMod n}
    (ha : a₀ + a₁ = a) :
    (signedLift a₀).fdiv d + (signedLift a₁).fdiv d +
        (corr a a₀ a₁ * ((n : ℤ) / d) + 1 - comparisonCount d a a₀ a₁ - shareQuotients d a₀ a₁) =
      (signedLift a).fdiv d := by
  rw [fdiv_signedLift_of_add_eq hd ha, fdiv_remainderSum hd, fdiv_signedLift a₀ hd,
    fdiv_signedLift a₁ hd]
  unfold shareQuotients
  ring

/-- **Exact division of two additive shares by a public integer.**
Let `0 < d < n` and let `a₀ + a₁ = a` in `ZMod n`; write `a_u`, `a₀`, `a₁` also for the lifts
`a.val`, `a₀.val`, `a₁.val ∈ {0, …, n - 1}`. Let `n' = ⌈n / 2⌉`, computed as `(n + 1) / 2`; let
`1{·}` be `1` when its condition holds and `0` otherwise; let `idiv` be `Int.fdiv`, which rounds
the quotient toward `-∞`, so that `rdiv x d = idiv(x.val - 1{x.val ≥ n'} · n, d)` cast to
`ZMod n`. Let `n¹ = n / d` and `n⁰ = n % d`, so that `n = n¹ · d + n⁰` with `0 ≤ n⁰ < d`, and let
`a_b⁰ = a_b % d`. Let `corr` be `-1` if `a_u ≥ n'`, `a₀ < n'` and `a₁ < n'`; `1` if `a_u < n'`,
`a₀ ≥ n'` and `a₁ ≥ n'`; and `0` otherwise. With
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

end Cslib.Crypto.PPML.ShareDivision
