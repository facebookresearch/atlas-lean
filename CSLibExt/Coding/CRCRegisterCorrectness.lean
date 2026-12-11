/-
Copyright (c) 2026 Adam Kiezun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Kiezun
-/
module

public import CSLibExt.Coding.CRC
public import CSLibExt.Coding.CRCRegister
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# The CRC register computes the polynomial remainder

`CSLibExt.Coding.CRCRegister` defines the reflected CRC shift register on natural numbers. This module
proves that it computes the polynomial-level CRC `Cslib.CodingTheory.CRC.encode` over
`F₂ = ZMod 2`.

An `r`-bit register value `c` holds the polynomial `regPoly r c`, in which bit `i` of `c`, for `i < r`, is the
coefficient of `X^(r - 1 - i)`, and a reflected generator `P < 2^r` stands for the generator
`X^r + regPoly r P` of degree `r`. An octet string stands for `bytesPoly bytes`: the octets in
order, each least significant bit first, so bit 0 of the first octet is the coefficient of the highest power in the fixed-width encoding.
With `g = X^r + regPoly r P`:

* `regPoly_crcBit`: one step multiplies the register by `X` modulo `g`.
* `regPoly_crcBits_xor`: `n` steps after XORing an `n`-bit word `y` into the register `c` give
  `(X^n · c + X^r · y) mod g`.
* `regPoly_crcReg`: an octet string `m` of `k` octets takes the register `c` to
  `(X^(8k) · c + X^r · m) mod g`, and the zero register to `m · X^r mod g` (`regPoly_crcReg_zero`).
* `encode_bytesPoly`: the codeword `encode g m` is the message shifted up by `r` followed by the
  register run from zero, so the bit-level register computes the polynomial encoder.

Every register width is allowed, including widths below 8, where an octet XORed into the register
reaches above it. Preset registers and final XORs, as in CRC-32, are handled by linearity
(`regPoly_xor`).

Copied from Adam Kiezun's Lean formalization of the Internet checksum and CRCs.
-/

namespace Cslib.CodingTheory.CRC

open Polynomial

/-- The polynomial over `F₂` held by an `r`-bit reflected register `c`: bit `i` of `c`, for `i < r`, is the
coefficient of `X^(r - 1 - i)`. Bit 0 is the coefficient of `X^(r - 1)`, the highest fixed-width slot, and the other `r - 1` bits are
the register `c / 2` of width `r - 1`. -/
noncomputable def regPoly : ℕ → ℕ → (ZMod 2)[X]
  | 0, _ => 0
  | r + 1, c => (if c % 2 = 1 then X ^ r else 0) + regPoly r (c / 2)

/-- The polynomial over `F₂` of an octet string: the octets in order, each least significant bit
first, so bit 0 of the first octet is the coefficient of the highest power in the fixed-width encoding. -/
noncomputable def bytesPoly : List UInt8 → (ZMod 2)[X]
  | [] => 0
  | b :: bs => X ^ (8 * bs.length) * regPoly 8 b.toNat + bytesPoly bs

/-- Read the low bit as the coefficient of the highest slot `X^r` (zero when the bit is clear) and recurse on the remaining bits. -/
theorem regPoly_succ (r c : ℕ) :
    regPoly (r + 1) c = (if c % 2 = 1 then X ^ r else 0) + regPoly r (c / 2) := rfl

/-- An all-zero register represents the zero polynomial at every width. -/
@[simp] theorem regPoly_zero (r : ℕ) : regPoly r 0 = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [regPoly_succ, ih]

/-- Bit `i` of the register is the coefficient of `X^(r - 1 - i)` for `i < r`; coefficients at indices `≥ r` are zero. -/
theorem coeff_regPoly (r c j : ℕ) :
    (regPoly r c).coeff j = if j < r ∧ c.testBit (r - 1 - j) then 1 else 0 := by
  induction r generalizing c with
  | zero => simp [regPoly]
  | succ r ih =>
    rw [regPoly_succ, coeff_add, ih, apply_ite (fun p : (ZMod 2)[X] => p.coeff j),
      coeff_X_pow, coeff_zero]
    by_cases hj : j = r
    · subst hj
      simp [Nat.testBit_zero]
    · by_cases hjr : j < r
      · have : r - 1 - j + 1 = r - j := by omega
        simp [hj, hjr, this, Nat.testBit_div_two, show j < r + 1 by omega]
      · simp [hj, hjr, show ¬j < r + 1 by omega]

/-- XOR of registers represents addition over `F₂`. -/
theorem regPoly_xor (r a b : ℕ) : regPoly r (a ^^^ b) = regPoly r a + regPoly r b := by
  induction r generalizing a b with
  | zero => simp [regPoly]
  | succ r ih =>
    rw [regPoly_succ, regPoly_succ, regPoly_succ, Nat.xor_div_two, ih]
    by_cases ha : a % 2 = 1 <;> by_cases hb : b % 2 = 1 <;>
      simp only [Nat.xor_mod_two_eq_one, ha, hb, iff_true, iff_false, not_true_eq_false,
        not_false_eq_true, ↓reduceIte]
    · rw [add_add_add_comm, CharTwo.add_self_eq_zero, zero_add]
    · abel
    · abel
    · abel

/-- A register polynomial has degree strictly below its width. -/
theorem degree_regPoly_lt (r c : ℕ) : (regPoly r c).degree < r := by
  induction r generalizing c with
  | zero => simp [regPoly]
  | succ r ih =>
    rw [regPoly_succ]
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · split_ifs
      · rw [degree_X_pow]
        exact_mod_cast Nat.lt_succ_self r
      · rw [degree_zero]
        exact WithBot.bot_lt_coe _
    · exact lt_trans (ih _) (by exact_mod_cast Nat.lt_succ_self r)

/-- Interpreting the same value at width `r + 1` appends a zero constant term when it fits in width `r`. -/
theorem regPoly_succ_of_lt {r c : ℕ} (hc : c < 2 ^ r) : regPoly (r + 1) c = X * regPoly r c := by
  induction r generalizing c with
  | zero =>
    obtain rfl : c = 0 := by omega
    simp [regPoly_succ]
  | succ r ih =>
    have h2 : c / 2 < 2 ^ r := by
      rw [Nat.pow_succ] at hc
      omega
    rw [regPoly_succ, ih h2, regPoly_succ r c, mul_add]
    split_ifs <;> simp [pow_succ, mul_comm]

/-- Multiplying an `r`-bit register by `X` moves bit 0 to `X^r` and shifts the rest. -/
theorem X_mul_regPoly {r c : ℕ} (hc : c < 2 ^ r) :
    X * regPoly r c = (if c % 2 = 1 then X ^ r else 0) + regPoly r (c / 2) := by
  cases r with
  | zero =>
    obtain rfl : c = 0 := by omega
    simp [regPoly]
  | succ r =>
    have h2 : c / 2 < 2 ^ r := by
      rw [Nat.pow_succ] at hc
      omega
    rw [regPoly_succ, mul_add, ← regPoly_succ_of_lt h2]
    split_ifs <;> simp [pow_succ, mul_comm]

/-! ## The generator -/

/-- The reflected generator with the leading term restored has degree `r`. -/
theorem degree_X_pow_add_regPoly (r P : ℕ) : (X ^ r + regPoly r P).degree = (r : WithBot ℕ) := by
  rw [degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_regPoly_lt r P),
    degree_X_pow]

/-- The restored generator has natural degree `r`. -/
theorem natDegree_X_pow_add_regPoly (r P : ℕ) : (X ^ r + regPoly r P).natDegree = r :=
  natDegree_eq_of_degree_eq_some (degree_X_pow_add_regPoly r P)

/-- The restored generator is monic. -/
theorem monic_X_pow_add_regPoly (r P : ℕ) : (X ^ r + regPoly r P).Monic :=
  monic_X_pow_add (degree_regPoly_lt r P)

/-- A register is already reduced modulo the generator. -/
theorem regPoly_mod (r c P : ℕ) : regPoly r c % (X ^ r + regPoly r P) = regPoly r c :=
  (mod_eq_self_iff (monic_X_pow_add_regPoly r P).ne_zero).mpr
    (by rw [degree_X_pow_add_regPoly]; exact degree_regPoly_lt r c)

private theorem dvd_mod_sub (a g : (ZMod 2)[X]) : g ∣ a % g - a :=
  ⟨-(a / g), by rw [EuclideanDomain.mod_eq_sub_mul_div]; ring⟩

/-! ## The register computes the remainder -/

/-- **One step** multiplies the register polynomial by `X` modulo the generator, for a register value below `2^r`. -/
theorem regPoly_crcBit {r P c : ℕ} (hc : c < 2 ^ r) :
    regPoly r (crcBit P c) = X * regPoly r c % (X ^ r + regPoly r P) := by
  rw [X_mul_regPoly hc, crcBit]
  split_ifs
  · conv_lhs => rw [← regPoly_mod r (c / 2 ^^^ P) P]
    apply mod_eq_of_dvd_sub
    have h2 : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
    exact ⟨-1, by rw [regPoly_xor]; linear_combination regPoly r P * h2⟩
  · rw [zero_add, regPoly_mod]

/-- Iterating `n` bit steps multiplies the register polynomial by `X^n` modulo the generator, when the generator and starting value are below `2^r`. -/
theorem regPoly_crcBits {r P c : ℕ} (hP : P < 2 ^ r) (hc : c < 2 ^ r) (n : ℕ) :
    regPoly r (crcBits P n c) = X ^ n * regPoly r c % (X ^ r + regPoly r P) := by
  induction n generalizing c with
  | zero => rw [crcBits_zero, pow_zero, one_mul, regPoly_mod]
  | succ n ih =>
    rw [crcBits_succ, ih (crcBit_lt hP hc), regPoly_crcBit hc]
    apply mod_eq_of_dvd_sub
    obtain ⟨q, hq⟩ := dvd_mod_sub (X * regPoly r c) (X ^ r + regPoly r P)
    exact ⟨X ^ n * q, by linear_combination X ^ n * hq⟩

/-- An `n`-bit word fed into the zero register, least significant bit first. -/
private theorem regPoly_crcBits_word {r P y n : ℕ} (hP : P < 2 ^ r) (hy : y < 2 ^ n) :
    regPoly r (crcBits P n y) = X ^ r * regPoly n y % (X ^ r + regPoly r P) := by
  induction n generalizing y with
  | zero =>
    obtain rfl : y = 0 := by omega
    simp [regPoly]
  | succ n ih =>
    have hy2 : y / 2 < 2 ^ n := by
      rw [Nat.pow_succ] at hy
      omega
    rw [crcBits_succ, regPoly_succ, crcBit]
    split_ifs
    · rw [crcBits_xor, regPoly_xor, ih hy2, regPoly_crcBits hP hP n, ← add_mod]
      apply mod_eq_of_dvd_sub
      refine ⟨-X ^ n, ?_⟩
      have h2 : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
      linear_combination (regPoly r P * X ^ n) * h2
    · rw [ih hy2, zero_add]

/-- `n` steps after XORing an `n`-bit word `y` into the register `c` give `(X ^ n * regPoly r c + X ^ r * regPoly n y) % (X ^ r + regPoly r P)`, when the generator and starting value are below `2^r` and `y < 2 ^ n`: the word enters least
significant bit first. -/
theorem regPoly_crcBits_xor {r P c y n : ℕ} (hP : P < 2 ^ r) (hc : c < 2 ^ r) (hy : y < 2 ^ n) :
    regPoly r (crcBits P n (c ^^^ y)) =
      (X ^ n * regPoly r c + X ^ r * regPoly n y) % (X ^ r + regPoly r P) := by
  rw [crcBits_xor, regPoly_xor, regPoly_crcBits hP hc, regPoly_crcBits_word hP hy, ← add_mod]

/-- A byte step shifts the register polynomial and adds the shifted octet modulo the generator, when the generator and starting value are below `2^r`. -/
theorem regPoly_crcByte {r P c : ℕ} (hP : P < 2 ^ r) (hc : c < 2 ^ r) (b : UInt8) :
    regPoly r (crcByte P c b) =
      (X ^ 8 * regPoly r c + X ^ r * regPoly 8 b.toNat) % (X ^ r + regPoly r P) :=
  regPoly_crcBits_xor hP hc b.toNat_lt

/-- The empty input represents the zero polynomial. -/
@[simp] theorem bytesPoly_nil : bytesPoly [] = 0 := rfl

/-- The first octet occupies the eight highest coefficient positions. -/
theorem bytesPoly_cons (b : UInt8) (bs : List UInt8) :
    bytesPoly (b :: bs) = X ^ (8 * bs.length) * regPoly 8 b.toNat + bytesPoly bs := rfl

/-- Concatenation shifts the first chunk above the second by eight positions per trailing octet. -/
theorem bytesPoly_append (bs₁ bs₂ : List UInt8) :
    bytesPoly (bs₁ ++ bs₂) = X ^ (8 * bs₂.length) * bytesPoly bs₁ + bytesPoly bs₂ := by
  induction bs₁ with
  | nil => simp
  | cons b bs ih =>
    rw [List.cons_append, bytesPoly_cons, bytesPoly_cons, ih, List.length_append]
    ring

/-- **The register over an octet string**: from the register `c` below `2^r`, with generator below `2^r`, the `k` octets of `bytes` give
`(X^(8k) · regPoly r c + X^r · bytesPoly bytes) mod g`. -/
theorem regPoly_crcReg {r P c : ℕ} (hP : P < 2 ^ r) (hc : c < 2 ^ r) (bytes : List UInt8) :
    regPoly r (crcReg P c bytes) =
      (X ^ (8 * bytes.length) * regPoly r c + X ^ r * bytesPoly bytes) %
        (X ^ r + regPoly r P) := by
  induction bytes generalizing c with
  | nil => simp [regPoly_mod]
  | cons b bs ih =>
    rw [crcReg_cons, ih (crcByte_lt hP hc b), regPoly_crcByte hP hc]
    apply mod_eq_of_dvd_sub
    obtain ⟨q, hq⟩ := dvd_mod_sub (X ^ 8 * regPoly r c + X ^ r * regPoly 8 b.toNat)
      (X ^ r + regPoly r P)
    refine ⟨X ^ (8 * bs.length) * q, ?_⟩
    rw [bytesPoly_cons, List.length_cons]
    linear_combination X ^ (8 * bs.length) * hq

/-- From the zero register, with generator below `2^r`, the register is the CRC remainder `m · X^r mod g` of the message. -/
theorem regPoly_crcReg_zero {r P : ℕ} (hP : P < 2 ^ r) (bytes : List UInt8) :
    regPoly r (crcReg P 0 bytes) = bytesPoly bytes * X ^ r % (X ^ r + regPoly r P) := by
  rw [regPoly_crcReg hP (Nat.two_pow_pos r), regPoly_zero, mul_zero, zero_add, mul_comm]

/-- **The register computes the CRC encoder**: with generator below `2^r`, the codeword of `bytesPoly bytes` for the
generator `X^r + regPoly r P` is the message shifted up by `r` followed by the register run from
zero over `bytes`. -/
theorem encode_bytesPoly {r P : ℕ} (hP : P < 2 ^ r) (bytes : List UInt8) :
    encode (X ^ r + regPoly r P) (bytesPoly bytes) =
      bytesPoly bytes * X ^ r + regPoly r (crcReg P 0 bytes) := by
  rw [encode_eq_add, natDegree_X_pow_add_regPoly, regPoly_crcReg_zero hP]

end Cslib.CodingTheory.CRC
