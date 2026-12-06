/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PPML.DReLUFromMSB
public import CSLibExt.Crypto.PPML.ShareDivision
public import Mathlib.Data.ZMod.Basic

/-!
# The sign of two additive shares over an odd modulus

For odd `n`, an element `a : ZMod n` counts as nonnegative when its lift `a.val` is below
`⌈n / 2⌉ = (n + 1) / 2`, and DReLU (`drelu`) is true exactly on those elements. Booleans stand
for bits, `true` for `1`, and `^^` is `⊕`.

Let `a₀, a₁ < n` be the lifts of two additive shares of `a`, so that `a₀ + a₁ ≡ a` modulo `n`.
Three comparisons of the integer `a₀ + a₁` decide DReLU of `a`: `wrap` against `n - 1`, `lt`
against `(n - 1) / 2` and `rt` against `n + (n - 1) / 2`. Without a wrap `a.val = a₀ + a₁` and
`drelu a = 1 ⊕ lt`; with one `a.val = a₀ + a₁ - n` and `drelu a = 1 ⊕ rt`. If
`a₀ > (n - 1) / 2` then `lt` is true, and if `a₀ ≤ (n - 1) / 2` then `rt` is false, so `a₀`
alone decides which of the two comparisons is constant in `a₁`.

In two's complement at width `ℓ ≥ 1`, DReLU is the complement of bit `ℓ - 1` of the residue
(`Cslib.Crypto.PPML.DReLUFromMSB.drelu_eq_not_msb`). For odd `n`, DReLU is the complement of one
fixed bit of the lift exactly when `n + 1` is a power of two: it is bit `1` for `n = 3` and bit
`2` for `n = 7`, while for `n = 5` no bit of the lift gives the sign.

For every `n > 0`, `drelu a` says whether core's signed residue `Int.bmod a.val n` is
nonnegative; `Int.bmod` reads the residues from `(n + 1) / 2` on as negative. At `n = 2 ^ ℓ` it is
two's-complement decoding (`BitVec.toInt_ofNat'`), so there `drelu` agrees with the DReLU of
`Cslib.Crypto.PPML.DReLUFromMSB`. For every `n`, `drelu a` also says that the sign indicator
`1{a.val ≥ (n + 1) / 2}` of `Cslib.Crypto.PPML.ShareDivision` (`ShareDivision.negBit`) is `0`, as
both use the threshold `(n + 1) / 2` (`drelu_eq_decide_negBit_eq_zero`).

This is arithmetic correctness of the case split, not a construction or a security proof of the
comparison protocols that evaluate it.

CrypTFlow2 states the convention, the case split and the constant comparison (§3.3, with
Algorithms 3 and 4), and DReLU as the complemented top bit in two's complement (§1 and §3.2); the
odd case of the bit question is not credited to it.

Source: Rathee et al., *CrypTFlow2: Practical 2-Party Secure Inference*, ACM CCS 2020,
[arXiv:2010.06457v1](https://arxiv.org/abs/2010.06457v1).
-/

@[expose] public section

namespace Cslib.Crypto.PPML.DReLUOddModulus

/-- **DReLU on residues modulo `n`.** For `a : ZMod n`, `drelu a` is true exactly when the lift
`a.val` is less than `(n + 1) / 2`, which is `⌈n / 2⌉`: CrypTFlow2's condition for `a` to count as
nonnegative in `ℤ_n`. Here `ZMod.val` is Mathlib's lift to `ℕ`, the representative in
`0, …, n - 1` for `n > 0` and the absolute value on `ZMod 0 = ℤ`.

Source: Rathee et al., *CrypTFlow2: Practical 2-Party Secure Inference*, ACM CCS 2020,
[arXiv:2010.06457v1](https://arxiv.org/abs/2010.06457v1), §3.3. -/
def drelu {n : ℕ} (a : ZMod n) : Bool := decide (a.val < (n + 1) / 2)

-- The wrap test: the sum of the two lifts exceeds `n - 1`.
def wrap (n a₀ a₁ : ℕ) : Bool := decide (n - 1 < a₀ + a₁)

-- The test of the sum of the two lifts against `(n - 1) / 2`.
def lt (n a₀ a₁ : ℕ) : Bool := decide ((n - 1) / 2 < a₀ + a₁)

-- The test of the sum of the two lifts against `n + (n - 1) / 2`.
def rt (n a₀ a₁ : ℕ) : Bool := decide (n + (n - 1) / 2 < a₀ + a₁)

-- The lift of the residue of a sum of two lifts: the sum itself without a wrap, and the sum
-- less `n` with one.
theorem val_natCast_add {n a₀ a₁ : ℕ} (h₀ : a₀ < n) (h₁ : a₁ < n) :
    ((a₀ + a₁ : ℕ) : ZMod n).val = if wrap n a₀ a₁ then a₀ + a₁ - n else a₀ + a₁ := by
  rw [ZMod.val_natCast, Nat.add_mod_eq_ite, Nat.mod_eq_of_lt h₀, Nat.mod_eq_of_lt h₁]
  simp only [wrap, decide_eq_true_eq, show n - 1 < a₀ + a₁ ↔ n ≤ a₀ + a₁ by omega]

-- DReLU from the three comparisons: `1 ⊕ lt` without a wrap, `1 ⊕ rt` with one. This holds for
-- every `n`, odd or not.
theorem drelu_eq_of_wrap {n a₀ a₁ : ℕ} (h₀ : a₀ < n) (h₁ : a₁ < n) {a : ZMod n}
    (ha : ((a₀ + a₁ : ℕ) : ZMod n) = a) :
    (wrap n a₀ a₁ = false → drelu a = (true ^^ lt n a₀ a₁)) ∧
      (wrap n a₀ a₁ = true → drelu a = (true ^^ rt n a₀ a₁)) := by
  subst ha
  rw [drelu, val_natCast_add h₀ h₁]
  constructor <;> intro hw <;> rw [hw] <;> simp only [wrap, decide_eq_false_iff_not,
    decide_eq_true_eq] at hw <;> simp only [Bool.false_eq_true, ↓reduceIte, lt, rt,
    Bool.true_xor, ← decide_not, decide_eq_decide] <;> omega

-- The comparison that party 0's lift makes constant: `lt` when `a₀ > (n - 1) / 2`, and `rt`
-- when `a₀ ≤ (n - 1) / 2` and `a₁ < n`.
theorem lt_or_rt_constant {n a₀ a₁ : ℕ} (h₁ : a₁ < n) :
    ((n - 1) / 2 < a₀ → lt n a₀ a₁ = true) ∧ (a₀ ≤ (n - 1) / 2 → rt n a₀ a₁ = false) := by
  constructor <;> intro h <;> simp only [lt, rt, decide_eq_true_eq, decide_eq_false_iff_not] <;>
    omega

-- For `x < 2 ^ (k + 1)`, bit `k` of `x` is set exactly when `x ≥ 2 ^ k`.
private theorem testBit_eq_decide {x k : ℕ} (hx : x < 2 ^ (k + 1)) :
    x.testBit k = decide (2 ^ k ≤ x) := by
  by_cases h : 2 ^ k ≤ x
  · rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h hx, decide_eq_true h]
  · rw [Nat.testBit_lt_two_pow (by omega), decide_eq_false h]

-- For odd `n`, DReLU is the complement of one fixed bit of the lift, for every residue, exactly
-- when `n + 1` is a power of two.
theorem exists_testBit_iff {n : ℕ} (hn : Odd n) :
    (∃ i : ℕ, ∀ a : ZMod n, drelu a = !a.val.testBit i) ↔ ∃ k : ℕ, n + 1 = 2 ^ k := by
  obtain ⟨j, rfl⟩ := hn
  constructor
  · rintro ⟨i, hi⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact ⟨1, rfl⟩
    have hm := hi ((j + 1 : ℕ) : ZMod (2 * j + 1))
    rw [drelu, ZMod.val_natCast_of_lt (by omega)] at hm
    have hbit : (j + 1).testBit i = true := by
      by_contra hb
      rw [Bool.not_eq_true] at hb
      rw [hb] at hm
      simp only [Bool.not_false, decide_eq_true_eq] at hm
      omega
    have hle := Nat.ge_two_pow_of_testBit hbit
    have hp := hi ((2 ^ i : ℕ) : ZMod (2 * j + 1))
    rw [drelu, ZMod.val_natCast_of_lt (by omega), Nat.testBit_two_pow_self] at hp
    simp only [Bool.not_true, decide_eq_false_iff_not] at hp
    exact ⟨i + 1, by rw [Nat.pow_succ]; omega⟩
  · rintro ⟨k, hk⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by
      rcases k with _ | k
      · simp at hk
      · rfl⟩
    have hk' : 2 ^ k = j + 1 := by rw [Nat.pow_succ] at hk; omega
    have : NeZero (2 * j + 1) := ⟨by omega⟩
    refine ⟨k, fun a => ?_⟩
    have hlt := a.val_lt
    rw [drelu, testBit_eq_decide (by rw [Nat.pow_succ]; omega), ← decide_not, decide_eq_decide]
    omega

-- For `n > 0`, `drelu a` says whether core's signed residue `Int.bmod a.val n` is nonnegative:
-- `Int.bmod` reads the residues from `(n + 1) / 2` on as negative.
theorem drelu_eq_decide_bmod_nonneg {n : ℕ} [NeZero n] (a : ZMod n) :
    drelu a = decide (0 ≤ Int.bmod (a.val : ℤ) n) := by
  have h := a.val_lt
  have hmod : (a.val : ℤ) % (n : ℤ) = a.val := Int.emod_eq_of_lt (by omega) (by omega)
  rw [drelu, Int.bmod_def, hmod, decide_eq_decide]
  split_ifs <;> omega

-- For every `n`, `drelu a` says that the sign indicator `1{a.val ≥ (n + 1) / 2}` of
-- `Cslib.Crypto.PPML.ShareDivision` (`ShareDivision.negBit`) is `0`: both use the threshold
-- `(n + 1) / 2`.
theorem drelu_eq_decide_negBit_eq_zero {n : ℕ} (a : ZMod n) :
    drelu a = decide (ShareDivision.negBit a = 0) := by
  rw [drelu, ShareDivision.negBit, ShareDivision.ceilHalf, decide_eq_decide]
  split_ifs <;> omega

-- At `n = 2 ^ ℓ`, `drelu` agrees with two's-complement DReLU (`DReLUFromMSB.drelu`) on every
-- natural representative, as two's-complement decoding is `Int.bmod` at `2 ^ ℓ`
-- (`BitVec.toInt_ofNat'`).
theorem drelu_natCast_two_pow (ℓ x : ℕ) :
    drelu (x : ZMod (2 ^ ℓ)) = DReLUFromMSB.drelu ℓ x := by
  rw [drelu_eq_decide_bmod_nonneg, ZMod.val_natCast, DReLUFromMSB.drelu, DReLUFromMSB.toSigned,
    BitVec.toInt_ofNat', Int.natCast_mod, Int.emod_bmod]

/-- **Sign test for additive shares over an odd modulus.** Let `n` be odd. Call `a : ZMod n`
nonnegative when its lift `a.val` is below `⌈n / 2⌉ = (n + 1) / 2`, so that `drelu a` is true
exactly then. Let `a₀, a₁ < n` be the lifts of two shares of `a`, with `a₀ + a₁ ≡ a` modulo `n`,
and let `wrap`, `lt` and `rt` be the Booleans `a₀ + a₁ > n - 1`, `a₀ + a₁ > (n - 1) / 2` and
`a₀ + a₁ > n + (n - 1) / 2`, with `true` for `1`.

1. If `wrap` is false then `drelu a = 1 ⊕ lt`, and if `wrap` is true then `drelu a = 1 ⊕ rt`.
2. If `a₀ > (n - 1) / 2` then `lt` is true, and if `a₀ ≤ (n - 1) / 2` then `rt` is false, so
   `a₀` alone decides which of the two tests is constant in `a₁`.
3. In two's complement at every width `ℓ ≥ 1`, DReLU (`DReLUFromMSB.drelu`) of every natural
   number `x` is the complement of bit `ℓ - 1` of `x % 2 ^ ℓ`. For odd `n`, there is a bit
   position `i` with `drelu a` the complement of bit `i` of `a.val` for every `a : ZMod n`
   exactly when `n + 1` is a power of two.

CrypTFlow2 states the convention for `drelu` and items 1 and 2 (§3.3), and the two's-complement
case of item 3 (§1 and §3.2); the odd case of item 3 is not credited to it.

Source: Rathee et al., *CrypTFlow2: Practical 2-Party Secure Inference*, ACM CCS 2020,
[arXiv:2010.06457v1](https://arxiv.org/abs/2010.06457v1). -/
theorem sign_test {n : ℕ} (hn : Odd n) :
    (∀ (a : ZMod n) (a₀ a₁ : ℕ), a₀ < n → a₁ < n → ((a₀ + a₁ : ℕ) : ZMod n) = a →
      (wrap n a₀ a₁ = false → drelu a = (true ^^ lt n a₀ a₁)) ∧
        (wrap n a₀ a₁ = true → drelu a = (true ^^ rt n a₀ a₁))) ∧
    (∀ a₀ a₁ : ℕ, a₀ < n → a₁ < n →
      ((n - 1) / 2 < a₀ → lt n a₀ a₁ = true) ∧ (a₀ ≤ (n - 1) / 2 → rt n a₀ a₁ = false)) ∧
    (∀ ℓ : ℕ, 0 < ℓ → ∀ x : ℕ, DReLUFromMSB.drelu ℓ x = !(x % 2 ^ ℓ).testBit (ℓ - 1)) ∧
    ((∃ i : ℕ, ∀ a : ZMod n, drelu a = !a.val.testBit i) ↔ ∃ k : ℕ, n + 1 = 2 ^ k) :=
  ⟨fun _ _ _ h₀ h₁ ha => drelu_eq_of_wrap h₀ h₁ ha,
    fun _ _ _ h₁ => lt_or_rt_constant h₁,
    fun _ hℓ x => by rw [DReLUFromMSB.drelu_eq_not_msb hℓ, DReLUFromMSB.msb_eq_testBit hℓ],
    exists_testBit_iff hn⟩

end Cslib.Crypto.PPML.DReLUOddModulus
