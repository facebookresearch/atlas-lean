/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Numerical.FixedPointFIR

/-!
# Two's-complement implementation of the fixed-point FIR filter

Decoding, wrapped arithmetic, rounded products, word steps, word fold and
output error bound for two's-complement words implementing the fixed-point
FIR filter.

Source: ATLAS, "Two's-complement words implement the fixed-point FIR filter";
D. A. Patterson and J. L. Hennessy, *Computer Organization and Design: The
Hardware/Software Interface*, 5th ed., Morgan Kaufmann, 2014, Chapter 3;
A. V. Oppenheim and R. W. Schafer, *Discrete-Time Signal Processing*, 3rd ed.,
Pearson, 2010, Chapter 6.
-/

@[expose] public section

namespace InformationTheory.TwoComplementFIR

open CSLibExt.Algorithms.Numerical.FixedPointFIR
open MathlibExt.Analysis.Numerical

/-- The integer $z$ lies between the signed code bounds `signedMinCode w` and `signedMaxCode w`,
that is $-2^{w-1} \le z \le 2^{w-1} - 1$, with $w - 1$ truncated at $0$. For $1 \le w$ these are
exactly the integers representable as a signed $w$-bit code. At $w = 0$ the same formula gives
$\{-1, 0\}$, of which only $0$ is representable. -/
def signedFits (w : ℕ) (z : ℤ) : Prop :=
  SaturatingRoundHalfUp.signedMinCode w ≤ z ∧
    z ≤ SaturatingRoundHalfUp.signedMaxCode w

/-- Multiply after sign extension to twice the operand width. -/
def wideProduct {w : ℕ} (a b : BitVec w) : BitVec (2 * w) :=
  a.signExtend (2 * w) * b.signExtend (2 * w)

/-- The wide product of `a` and `b` rounded at scale `2 ^ q` in the `2 * w`-bit register: unchanged
when `q = 0`; for `q ≥ 1`, add the `2 * w`-bit word `2 ^ (q - 1)` with wraparound, then shift
arithmetically right by `q`. -/
def roundedProduct {w : ℕ} (q : ℕ) (a b : BitVec w) : BitVec (2 * w) :=
  let p := wideProduct a b
  if q = 0 then p
  else (p + BitVec.ofInt (2 * w) ((2 : ℤ) ^ (q - 1))).sshiftRight q

/-- The overflow test of one step: the rounded product changes when narrowed to `w` bits, or
adding its `w`-bit narrowing to `acc` is a signed `w`-bit overflow. -/
def stepOverflow {w : ℕ} (q : ℕ) (acc a b : BitVec w) : Bool :=
  let p := roundedProduct q a b
  decide ((p.setWidth w).signExtend (2 * w) ≠ p) ||
    acc.saddOverflow (p.setWidth w)

/-- One word step: add the rounded product, narrowed to `w` bits, to `acc` with wraparound, and
set the flag to `flag || stepOverflow q acc a b`. -/
def wordStep {w : ℕ} (q : ℕ) (acc : BitVec w) (flag : Bool)
    (a b : BitVec w) : BitVec w × Bool :=
  (acc + (roundedProduct q a b).setWidth w,
    flag || stepOverflow q acc a b)

/-- The word fold: start from the zero word with flag `false`, and at step `n` apply `wordStep` at
scale `q` to the taps `h n` and `x n`. -/
def wordFold {w : ℕ} (q : ℕ) (h x : ℕ → BitVec w) : ℕ → BitVec w × Bool
  | 0 => (0, false)
  | n + 1 =>
    let prev := wordFold q h x n
    wordStep q prev.1 prev.2 (h n) (x n)

/-- Extend a finite tap sequence by zero. -/
def extendWords {w m : ℕ} (a : Fin m → BitVec w) (n : ℕ) : BitVec w :=
  if hn : n < m then a ⟨n, hn⟩ else 0

private theorem signedFits_iff_range (w : ℕ) (z : ℤ) :
    signedFits w z ↔ -(2 : ℤ) ^ (w - 1) ≤ z ∧ z < (2 : ℤ) ^ (w - 1) := by
  unfold signedFits SaturatingRoundHalfUp.signedMinCode
    SaturatingRoundHalfUp.signedMaxCode
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := h
    exact ⟨h1, by omega⟩
  · intro h
    obtain ⟨h1, h2⟩ := h
    exact ⟨h1, by omega⟩

private theorem saddOverflow_true_iff_fits (w : ℕ) (a b : BitVec w) :
    a.saddOverflow b = true ↔ ¬ signedFits w (a.toInt + b.toInt) := by
  unfold signedFits SaturatingRoundHalfUp.signedMinCode
    SaturatingRoundHalfUp.signedMaxCode
  unfold BitVec.saddOverflow
  simp only [decide_eq_true_eq, Bool.or_eq_true]
  constructor
  · intro h hn
    obtain ⟨h1, h2⟩ := hn
    rcases h with h | h
    · omega
    · omega
  · intro h
    by_contra hc
    simp at hc
    obtain ⟨h1, h2⟩ := hc
    apply h
    constructor <;> omega

private theorem smulOverflow_true_iff_fits (w : ℕ) (a b : BitVec w) :
    a.smulOverflow b = true ↔ ¬ signedFits w (a.toInt * b.toInt) := by
  unfold signedFits SaturatingRoundHalfUp.signedMinCode
    SaturatingRoundHalfUp.signedMaxCode
  unfold BitVec.smulOverflow
  simp only [decide_eq_true_eq, Bool.or_eq_true]
  constructor
  · intro h hn
    obtain ⟨h1, h2⟩ := hn
    rcases h with h | h
    · omega
    · omega
  · intro h
    by_contra hc
    simp at hc
    obtain ⟨h1, h2⟩ := hc
    apply h
    constructor <;> omega

private theorem toInt_add_of_fits (w : ℕ) (a b : BitVec w)
    (h : signedFits w (a.toInt + b.toInt)) :
    (a + b).toInt = a.toInt + b.toInt := by
  have hno : ¬ a.saddOverflow b = true := by
    intro hh
    exact ((saddOverflow_true_iff_fits w a b).mp hh) h
  exact BitVec.toInt_add_of_not_saddOverflow hno

private theorem toInt_mul_of_fits (w : ℕ) (a b : BitVec w)
    (h : signedFits w (a.toInt * b.toInt)) :
    (a * b).toInt = a.toInt * b.toInt := by
  have hno : ¬ a.smulOverflow b = true := by
    intro hh
    exact ((smulOverflow_true_iff_fits w a b).mp hh) h
  exact BitVec.toInt_mul_of_not_smulOverflow hno

private theorem add_eq_ofInt_toInt (w : ℕ) (a b : BitVec w) :
    a + b = BitVec.ofInt w (a.toInt + b.toInt) := by
  conv_lhs => rw [← BitVec.ofInt_toInt (x := a), ← BitVec.ofInt_toInt (x := b)]
  rw [← BitVec.ofInt_add]

private theorem mul_eq_ofInt_toInt (w : ℕ) (a b : BitVec w) :
    a * b = BitVec.ofInt w (a.toInt * b.toInt) := by
  conv_lhs => rw [← BitVec.ofInt_toInt (x := a), ← BitVec.ofInt_toInt (x := b)]
  rw [← BitVec.ofInt_mul]

private theorem prod_fits_wide (w : ℕ) (hw : 1 ≤ w) (a b : BitVec w) :
    signedFits (2 * w) (a.toInt * b.toInt) := by
  have hle1 : a.toInt * b.toInt ≤ (2 : ℤ) ^ (w * 2 - 2) :=
    BitVec.toInt_mul_toInt_le
  have hle2 : -(2 : ℤ) ^ (w * 2 - 2) ≤ a.toInt * b.toInt :=
    BitVec.le_toInt_mul_toInt
  have hcomm : 2 * w = w * 2 := Nat.mul_comm 2 w
  rw [hcomm]
  unfold signedFits SaturatingRoundHalfUp.signedMinCode
    SaturatingRoundHalfUp.signedMaxCode
  have hexp : w * 2 - 2 < w * 2 - 1 := by omega
  have hpow_lt : (2 : ℤ) ^ (w * 2 - 2) < (2 : ℤ) ^ (w * 2 - 1) :=
    pow_lt_pow_right₀ (by norm_num) hexp
  constructor <;> omega

private theorem wideProduct_toInt (w : ℕ) (hw : 1 ≤ w) (a b : BitVec w) :
    (wideProduct a b).toInt = a.toInt * b.toInt := by
  unfold wideProduct
  have hle : w ≤ 2 * w := by omega
  have ha : (a.signExtend (2 * w)).toInt = a.toInt :=
    BitVec.toInt_signExtend_of_le hle
  have hb : (b.signExtend (2 * w)).toInt = b.toInt :=
    BitVec.toInt_signExtend_of_le hle
  have hfits : signedFits (2 * w)
      ((a.signExtend (2 * w)).toInt * (b.signExtend (2 * w)).toInt) := by
    rw [ha, hb]
    exact prod_fits_wide w hw a b
  have h := toInt_mul_of_fits (2 * w) (a.signExtend (2 * w))
    (b.signExtend (2 * w)) hfits
  simpa [ha, hb] using h

private theorem bias_toInt (w q : ℕ) (hw : 1 ≤ w) (hq : q < w) (hq0 : 0 < q) :
    (BitVec.ofInt (2 * w) ((2 : ℤ) ^ (q - 1))).toInt = (2 : ℤ) ^ (q - 1) := by
  apply BitVec.toInt_ofInt_eq_self (by omega)
  · have hx : (0 : ℤ) ≤ (2 : ℤ) ^ (q - 1) :=
      pow_nonneg (by norm_num) _
    have hy : (0 : ℤ) < (2 : ℤ) ^ (2 * w - 1) :=
      pow_pos (by norm_num) _
    omega
  · have hexp : q - 1 < 2 * w - 1 := by omega
    exact pow_lt_pow_right₀ (by norm_num) hexp

private theorem prod_add_bias_fits (w q : ℕ) (hw : 1 ≤ w) (hq : q < w)
    (hq0 : 0 < q) (a b : BitVec w) :
    signedFits (2 * w) (a.toInt * b.toInt + (2 : ℤ) ^ (q - 1)) := by
  have hle1 : a.toInt * b.toInt ≤ (2 : ℤ) ^ (w * 2 - 2) :=
    BitVec.toInt_mul_toInt_le
  have hle2 : -(2 : ℤ) ^ (w * 2 - 2) ≤ a.toInt * b.toInt :=
    BitVec.le_toInt_mul_toInt
  have hcomm : 2 * w = w * 2 := Nat.mul_comm 2 w
  rw [hcomm]
  unfold signedFits SaturatingRoundHalfUp.signedMinCode
    SaturatingRoundHalfUp.signedMaxCode
  have hexp1 : w * 2 - 2 < w * 2 - 1 := by omega
  have hpow_lt : (2 : ℤ) ^ (w * 2 - 2) < (2 : ℤ) ^ (w * 2 - 1) :=
    pow_lt_pow_right₀ (by norm_num) hexp1
  have hexp2 : q - 1 < w * 2 - 2 := by omega
  have hbias_lt : (2 : ℤ) ^ (q - 1) < (2 : ℤ) ^ (w * 2 - 2) :=
    pow_lt_pow_right₀ (by norm_num) hexp2
  have hbias_nonneg : (0 : ℤ) ≤ (2 : ℤ) ^ (q - 1) :=
    pow_nonneg (by norm_num) _
  have hexp_eq : w * 2 - 1 = (w * 2 - 2) + 1 := by omega
  have hY_eq : (2 : ℤ) ^ (w * 2 - 1) = 2 * (2 : ℤ) ^ (w * 2 - 2) := by
    rw [hexp_eq, pow_succ]
    ring
  constructor
  · omega
  · have hsum_lt : a.toInt * b.toInt + (2 : ℤ) ^ (q - 1)
        < 2 * (2 : ℤ) ^ (w * 2 - 2) := by omega
    omega

private theorem roundHalfUpShift_zero (n : ℤ) : roundHalfUpShift 0 n = n := by
  unfold roundHalfUpShift
  have h12 : (1 : ℤ) / 2 = 0 :=
    Int.ediv_eq_zero_of_lt (by norm_num) (by norm_num)
  simp [h12]

private theorem pow_two_ediv_eq (q : ℕ) (hq0 : 0 < q) :
    (2 : ℤ) ^ q / 2 = (2 : ℤ) ^ (q - 1) := by
  have hqeq : q = (q - 1) + 1 := by omega
  have hpow : (2 : ℤ) ^ q = 2 * (2 : ℤ) ^ (q - 1) := by
    conv_lhs => rw [hqeq, pow_succ]
    ring
  rw [hpow]
  exact Int.mul_ediv_cancel_left _ (by norm_num)

private theorem roundedProduct_toInt (w q : ℕ) (hw : 1 ≤ w) (hq : q < w)
    (a b : BitVec w) :
    (roundedProduct q a b).toInt = roundHalfUpShift q (a.toInt * b.toInt) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hround : roundedProduct 0 a b = wideProduct a b := by
      unfold roundedProduct
      simp
    rw [hround, wideProduct_toInt w hw a b, roundHalfUpShift_zero]
  · have hpos : 0 < q := by omega
    have hround_eq : roundedProduct q a b
        = (wideProduct a b + BitVec.ofInt (2 * w) ((2 : ℤ) ^ (q - 1))).sshiftRight q := by
      unfold roundedProduct
      simp [hq0]
    rw [hround_eq]
    have hwide : (wideProduct a b).toInt = a.toInt * b.toInt :=
      wideProduct_toInt w hw a b
    have hbias : (BitVec.ofInt (2 * w) ((2 : ℤ) ^ (q - 1))).toInt
        = (2 : ℤ) ^ (q - 1) := bias_toInt w q hw hq hpos
    have hfits : signedFits (2 * w)
        ((wideProduct a b).toInt
          + (BitVec.ofInt (2 * w) ((2 : ℤ) ^ (q - 1))).toInt) := by
      rw [hwide, hbias]
      exact prod_add_bias_fits w q hw hq hpos a b
    have hadd : (wideProduct a b + BitVec.ofInt (2 * w) ((2 : ℤ) ^ (q - 1))).toInt
        = a.toInt * b.toInt + (2 : ℤ) ^ (q - 1) := by
      have h := toInt_add_of_fits (2 * w) (wideProduct a b)
        (BitVec.ofInt (2 * w) ((2 : ℤ) ^ (q - 1))) hfits
      simpa [hwide, hbias] using h
    have hshift : ((wideProduct a b
        + BitVec.ofInt (2 * w) ((2 : ℤ) ^ (q - 1))).sshiftRight q).toInt
        = ((wideProduct a b + BitVec.ofInt (2 * w) ((2 : ℤ) ^ (q - 1))).toInt >>> q) :=
      BitVec.toInt_sshiftRight
    rw [hshift, hadd]
    have hdiv : ((a.toInt * b.toInt + (2 : ℤ) ^ (q - 1)) >>> q)
        = (a.toInt * b.toInt + (2 : ℤ) ^ (q - 1)) / (((2 ^ q : ℕ)) : ℤ) :=
      Int.shiftRight_eq_div_pow _ _
    rw [hdiv]
    unfold roundHalfUpShift
    rw [pow_two_ediv_eq q hpos]
    have hcast : (((2 ^ q : ℕ)) : ℤ) = (2 : ℤ) ^ q := by
      simp [Nat.cast_pow]
    rw [hcast]

private theorem trunc_preserves_of_fits (w : ℕ) (hw : 1 ≤ w)
    (p : BitVec (2 * w)) (hfits : signedFits w p.toInt) :
    (p.setWidth w).toInt = p.toInt := by
  obtain ⟨h1, h2⟩ := (signedFits_iff_range w p.toInt).mp hfits
  have hw1 : w = (w - 1) + 1 := by omega
  have hY_eq : (2 : ℤ) ^ w = 2 * (2 : ℤ) ^ (w - 1) := by
    conv_lhs => rw [hw1, pow_succ]
    ring
  have hcast : (((2 ^ w : ℕ)) : ℤ) = (2 : ℤ) ^ w := by
    simp [Nat.cast_pow]
  have hle : -(((2 ^ w : ℕ)) : ℤ) ≤ p.toInt * 2 := by
    rw [hcast, hY_eq]
    omega
  have hlt : p.toInt * 2 < (((2 ^ w : ℕ)) : ℤ) := by
    rw [hcast, hY_eq]
    omega
  have hbmod : p.toInt.bmod (2 ^ w) = p.toInt :=
    Int.bmod_eq_of_le_mul_two hle hlt
  have hset : (p.setWidth w).toInt = Int.bmod p.toNat (2 ^ w) :=
    BitVec.toInt_setWidth p
  have hpto : p.toInt = Int.bmod p.toNat (2 ^ (2 * w)) :=
    BitVec.toInt_eq_toNat_bmod p
  have hdvd : (2 ^ w : ℕ) ∣ 2 ^ (2 * w) :=
    Nat.pow_dvd_pow 2 (by omega : w ≤ 2 * w)
  have hbmod_bmod : (Int.bmod p.toNat (2 ^ (2 * w))).bmod (2 ^ w)
      = Int.bmod p.toNat (2 ^ w) := Int.bmod_bmod_of_dvd hdvd
  rw [← hpto] at hbmod_bmod
  rw [hbmod] at hbmod_bmod
  rw [← hset] at hbmod_bmod
  exact hbmod_bmod.symm

private theorem roundtrip_eq_iff_fits (w : ℕ) (hw : 1 ≤ w)
    (p : BitVec (2 * w)) :
    ((p.setWidth w).signExtend (2 * w) = p) ↔ signedFits w p.toInt := by
  constructor
  · intro heq
    have hle : w ≤ 2 * w := by omega
    have hto : ((p.setWidth w).signExtend (2 * w)).toInt
        = ((p.setWidth w)).toInt := BitVec.toInt_signExtend_of_le hle
    rw [heq] at hto
    unfold signedFits
    rw [hto]
    exact ⟨BitVec.le_toInt _, BitVec.toInt_le⟩
  · intro hfits
    have htrunc : ((p.setWidth w)).toInt = p.toInt :=
      trunc_preserves_of_fits w hw p hfits
    have hle : w ≤ 2 * w := by omega
    have hsign : ((p.setWidth w).signExtend (2 * w)).toInt
        = ((p.setWidth w)).toInt := BitVec.toInt_signExtend_of_le hle
    have hto_eq : ((p.setWidth w).signExtend (2 * w)).toInt = p.toInt := by
      rw [hsign, htrunc]
    exact BitVec.eq_of_toInt_eq hto_eq

private theorem stepOverflow_true_iff (w q : ℕ) (hw : 1 ≤ w) (hq : q < w)
    (acc a b : BitVec w) :
    stepOverflow q acc a b = true ↔
      ¬ signedFits w (roundHalfUpShift q (a.toInt * b.toInt)) ∨
        ¬ signedFits w (acc.toInt + roundHalfUpShift q (a.toInt * b.toInt)) := by
  have hround : (roundedProduct q a b).toInt
      = roundHalfUpShift q (a.toInt * b.toInt) :=
    roundedProduct_toInt w q hw hq a b
  have hstep : (stepOverflow q acc a b = true) ↔
      ((((roundedProduct q a b).setWidth w).signExtend (2 * w) ≠
        roundedProduct q a b) ∨
        acc.saddOverflow ((roundedProduct q a b).setWidth w) = true) := by
    unfold stepOverflow
    simp only [decide_eq_true_eq, Bool.or_eq_true]
  rw [hstep]
  by_cases hfits : signedFits w (roundedProduct q a b).toInt
  · have hroundtrip : ((roundedProduct q a b).setWidth w).signExtend (2 * w)
        = roundedProduct q a b :=
      (roundtrip_eq_iff_fits w hw (roundedProduct q a b)).mpr hfits
    have htrunc : (((roundedProduct q a b).setWidth w)).toInt
        = (roundedProduct q a b).toInt :=
      trunc_preserves_of_fits w hw (roundedProduct q a b) hfits
    have hfits_round : signedFits w (roundHalfUpShift q (a.toInt * b.toInt)) := by
      rw [← hround]
      exact hfits
    have hne_false : ¬ (((roundedProduct q a b).setWidth w).signExtend (2 * w) ≠
        roundedProduct q a b) := by
      simp [hroundtrip]
    have hsadd : (acc.saddOverflow ((roundedProduct q a b).setWidth w) = true)
        ↔ ¬ signedFits w (acc.toInt + roundHalfUpShift q (a.toInt * b.toInt)) := by
      have hiff := saddOverflow_true_iff_fits w acc
        ((roundedProduct q a b).setWidth w)
      have hto_eq : acc.toInt + (((roundedProduct q a b).setWidth w)).toInt
          = acc.toInt + roundHalfUpShift q (a.toInt * b.toInt) := by
        rw [htrunc, hround]
      rw [hto_eq] at hiff
      exact hiff
    constructor
    · intro h
      rcases h with h | h
      · exfalso
        exact hne_false h
      · exact Or.inr ((hsadd.mp h))
    · intro h
      rcases h with h | h
      · exfalso
        exact h hfits_round
      · exact Or.inr (hsadd.mpr h)
  · have hne : ((roundedProduct q a b).setWidth w).signExtend (2 * w) ≠
        roundedProduct q a b := by
      intro heq
      exact hfits ((roundtrip_eq_iff_fits w hw _).mp heq)
    have hfits_round_false :
        ¬ signedFits w (roundHalfUpShift q (a.toInt * b.toInt)) := by
      rw [← hround]
      exact hfits
    exact iff_of_true (Or.inl hne) (Or.inl hfits_round_false)

private theorem not_signedFits_iff (w : ℕ) (z : ℤ) :
    ¬ signedFits w z ↔
      z < SaturatingRoundHalfUp.signedMinCode w ∨
        SaturatingRoundHalfUp.signedMaxCode w < z := by
  unfold signedFits
  constructor
  · intro h
    by_contra hc
    simp at hc
    obtain ⟨h1, h2⟩ := hc
    apply h
    constructor <;> omega
  · intro h hn
    obtain ⟨h1, h2⟩ := hn
    rcases h with h | h
    · omega
    · omega

private theorem wordStep_flag_eq_firStep (w q : ℕ) (hw : 1 ≤ w) (hq : q < w)
    (acc a b : BitVec w) :
    (wordStep q acc false a b).2 =
      (firStep q (SaturatingRoundHalfUp.signedMinCode w)
        (SaturatingRoundHalfUp.signedMaxCode w) acc.toInt false a.toInt
        b.toInt).2 := by
  have hword : (wordStep q acc false a b).2 = stepOverflow q acc a b := by
    simp [wordStep]
  have hfir : (firStep q (SaturatingRoundHalfUp.signedMinCode w)
      (SaturatingRoundHalfUp.signedMaxCode w) acc.toInt false a.toInt b.toInt).2 =
      ((decide (acc.toInt + roundHalfUpShift q (a.toInt * b.toInt) <
        SaturatingRoundHalfUp.signedMinCode w) ||
        decide (SaturatingRoundHalfUp.signedMaxCode w <
          acc.toInt + roundHalfUpShift q (a.toInt * b.toInt))) ||
        (decide (roundHalfUpShift q (a.toInt * b.toInt) <
          SaturatingRoundHalfUp.signedMinCode w) ||
          decide (SaturatingRoundHalfUp.signedMaxCode w <
            roundHalfUpShift q (a.toInt * b.toInt)))) := by
    unfold firStep
    simp
  rw [hword, hfir]
  apply Bool.eq_iff_iff.mpr
  have hstep_iff := stepOverflow_true_iff w q hw hq acc a b
  simp only [decide_eq_true_eq, Bool.or_eq_true] at hstep_iff ⊢
  have hprod := not_signedFits_iff w (roundHalfUpShift q (a.toInt * b.toInt))
  have hraw := not_signedFits_iff w
    (acc.toInt + roundHalfUpShift q (a.toInt * b.toInt))
  rw [hstep_iff]
  constructor
  · intro h
    rcases h with h | h
    · exact Or.inr (hprod.mp h)
    · exact Or.inl (hraw.mp h)
  · intro h
    rcases h with h | h
    · exact Or.inr (hraw.mpr h)
    · exact Or.inl (hprod.mpr h)

private theorem wordStep_value_eq_firStep_of_no_overflow (w q : ℕ) (hw : 1 ≤ w)
    (hq : q < w) (acc a b : BitVec w)
    (hno : stepOverflow q acc a b = false) :
    (wordStep q acc false a b).1.toInt =
      (firStep q (SaturatingRoundHalfUp.signedMinCode w)
        (SaturatingRoundHalfUp.signedMaxCode w) acc.toInt false a.toInt
        b.toInt).1 := by
  have hround : (roundedProduct q a b).toInt
      = roundHalfUpShift q (a.toInt * b.toInt) :=
    roundedProduct_toInt w q hw hq a b
  have htrue_iff := stepOverflow_true_iff w q hw hq acc a b
  have hfits_prod : signedFits w (roundHalfUpShift q (a.toInt * b.toInt)) := by
    by_contra hcon
    have htrue : stepOverflow q acc a b = true :=
      htrue_iff.mpr (Or.inl hcon)
    rw [hno] at htrue
    cases htrue
  have hfits_raw : signedFits w
      (acc.toInt + roundHalfUpShift q (a.toInt * b.toInt)) := by
    by_contra hcon
    have htrue : stepOverflow q acc a b = true :=
      htrue_iff.mpr (Or.inr hcon)
    rw [hno] at htrue
    cases htrue
  have hfits_round : signedFits w (roundedProduct q a b).toInt := by
    rw [hround]
    exact hfits_prod
  have htrunc : (((roundedProduct q a b).setWidth w)).toInt
      = (roundedProduct q a b).toInt :=
    trunc_preserves_of_fits w hw (roundedProduct q a b) hfits_round
  have hset_eq : (((roundedProduct q a b).setWidth w)).toInt
      = roundHalfUpShift q (a.toInt * b.toInt) := htrunc.trans hround
  have hfits_add : signedFits w
      (acc.toInt + (((roundedProduct q a b).setWidth w)).toInt) := by
    rw [hset_eq]
    exact hfits_raw
  have hword_to : (acc + ((roundedProduct q a b).setWidth w)).toInt
      = acc.toInt + roundHalfUpShift q (a.toInt * b.toInt) := by
    have h := toInt_add_of_fits w acc
      ((roundedProduct q a b).setWidth w) hfits_add
    rw [hset_eq] at h
    exact h
  have hword1 : (wordStep q acc false a b).1
      = acc + ((roundedProduct q a b).setWidth w) := rfl
  have hfir1 : (firStep q (SaturatingRoundHalfUp.signedMinCode w)
      (SaturatingRoundHalfUp.signedMaxCode w) acc.toInt false a.toInt
      b.toInt).1
      = saturate (SaturatingRoundHalfUp.signedMinCode w)
        (SaturatingRoundHalfUp.signedMaxCode w)
        (acc.toInt + roundHalfUpShift q (a.toInt * b.toInt)) := rfl
  obtain ⟨h1, h2⟩ := hfits_raw
  have hsat : saturate (SaturatingRoundHalfUp.signedMinCode w)
      (SaturatingRoundHalfUp.signedMaxCode w)
      (acc.toInt + roundHalfUpShift q (a.toInt * b.toInt))
      = acc.toInt + roundHalfUpShift q (a.toInt * b.toInt) := by
    unfold saturate
    rw [min_eq_right h2, max_eq_right h1]
  rw [hword1, hfir1, hsat]
  exact hword_to

private theorem nat_eq_sum_testBit (w n : ℕ) (h : n < 2 ^ w) :
    n = Finset.sum (Finset.range w)
      (fun i => if n.testBit i then 2 ^ i else 0) := by
  induction w generalizing n with
  | zero =>
    have hn0 : n = 0 := by omega
    rw [hn0]
    simp
  | succ w ih =>
    have hpow : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [pow_succ, mul_comm]
    have hdiv_lt : n / 2 < 2 ^ w := by omega
    have ih' := ih (n / 2) hdiv_lt
    have hsum_head :=
      (Finset.sum_range_succ' (fun i => if n.testBit i then 2 ^ i else 0) w).trans
        (add_comm _ _)
    have hmod : (if n.testBit 0 then 1 else 0) = n % 2 := by
      have htb : n.testBit 0 = decide (n % 2 = 1) := Nat.testBit_zero n
      by_cases hm : n % 2 = 1
      · simp [htb, hm]
      · have hlt : n % 2 < 2 := Nat.mod_lt n (by decide)
        simp [htb, hm]
        omega
    have hsum_mul : Finset.sum (Finset.range w)
        (fun i => if n.testBit (i + 1) then 2 ^ (i + 1) else 0)
        = 2 * Finset.sum (Finset.range w)
          (fun i => if (n / 2).testBit i then 2 ^ i else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have htb : n.testBit (i + 1) = (n / 2).testBit i :=
        Nat.testBit_add_one n i
      have hpow2 : (2 : ℕ) ^ (i + 1) = 2 * 2 ^ i := by
        rw [pow_succ, mul_comm]
      by_cases hb : (n / 2).testBit i = true
      · rw [htb, hb]
        simp [hpow2]
      · have hnb : n.testBit (i + 1) = false := by
          rw [htb, Bool.eq_false_iff.mpr hb]
        simp [hnb, hb]
    have hdivmod : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
    have hn_eq : n = n % 2 + 2 * (n / 2) := by omega
    conv_lhs => rw [hn_eq, ← hmod, ih']
    rw [hsum_head]
    simp only [pow_zero]
    rw [hsum_mul]

private theorem fold_correspondence (w q : ℕ) (hw : 1 ≤ w) (hq : q < w)
    (H X : ℕ → BitVec w) (n : ℕ) :
    ((wordFold q H X n).2 =
      (firFold q (SaturatingRoundHalfUp.signedMinCode w)
        (SaturatingRoundHalfUp.signedMaxCode w) (fun n => (H n).toInt)
        (fun n => (X n).toInt) n).2) ∧
    (((wordFold q H X n).2 = false) →
      (wordFold q H X n).1.toInt =
        (firFold q (SaturatingRoundHalfUp.signedMinCode w)
          (SaturatingRoundHalfUp.signedMaxCode w) (fun n => (H n).toInt)
          (fun n => (X n).toInt) n).1) := by
  induction n with
      | zero =>
        constructor
        · rfl
        · intro _
          have hW0 : (wordFold q H X 0).1 = (0 : BitVec w) := rfl
          have hI0 : (firFold q (SaturatingRoundHalfUp.signedMinCode w)
              (SaturatingRoundHalfUp.signedMaxCode w) (fun n => (H n).toInt)
              (fun n => (X n).toInt) 0).1 = (0 : ℤ) := rfl
          rw [hW0, hI0]
          simp
      | succ n ih =>
        obtain ⟨ih_flag, ih_to⟩ := ih
        have hWsucc2 : (wordFold q H X (n + 1)).2 =
            ((wordFold q H X n).2 ||
              stepOverflow q (wordFold q H X n).1 (H n) (X n)) := rfl
        have hIsucc2 : (firFold q (SaturatingRoundHalfUp.signedMinCode w)
            (SaturatingRoundHalfUp.signedMaxCode w) (fun n => (H n).toInt)
            (fun n => (X n).toInt) (n + 1)).2 =
            (firStep q (SaturatingRoundHalfUp.signedMinCode w)
              (SaturatingRoundHalfUp.signedMaxCode w)
              (firFold q (SaturatingRoundHalfUp.signedMinCode w)
                (SaturatingRoundHalfUp.signedMaxCode w) (fun n => (H n).toInt)
                (fun n => (X n).toInt) n).1
              (firFold q (SaturatingRoundHalfUp.signedMinCode w)
                (SaturatingRoundHalfUp.signedMaxCode w) (fun n => (H n).toInt)
                (fun n => (X n).toInt) n).2 ((H n).toInt) ((X n).toInt)).2 := rfl
        have hflag_succ : (wordFold q H X (n + 1)).2 =
            (firFold q (SaturatingRoundHalfUp.signedMinCode w)
              (SaturatingRoundHalfUp.signedMaxCode w) (fun n => (H n).toInt)
              (fun n => (X n).toInt) (n + 1)).2 := by
          by_cases hWn : (wordFold q H X n).2 = true
          · have hIn : (firFold q (SaturatingRoundHalfUp.signedMinCode w)
                (SaturatingRoundHalfUp.signedMaxCode w) (fun n => (H n).toInt)
                (fun n => (X n).toInt) n).2 = true := by
              rw [← ih_flag, hWn]
            have hWtrue : (wordFold q H X (n + 1)).2 = true := by
              rw [hWsucc2, hWn, Bool.true_or]
            have hItrue : (firFold q (SaturatingRoundHalfUp.signedMinCode w)
                (SaturatingRoundHalfUp.signedMaxCode w) (fun n => (H n).toInt)
                (fun n => (X n).toInt) (n + 1)).2 = true := by
              rw [hIsucc2]
              unfold firStep
              simp [hIn]
            rw [hWtrue, hItrue]
          · have hWn_false : (wordFold q H X n).2 = false :=
              Bool.eq_false_iff.mpr hWn
            have hIn_false : (firFold q (SaturatingRoundHalfUp.signedMinCode w)
                (SaturatingRoundHalfUp.signedMaxCode w) (fun n => (H n).toInt)
                (fun n => (X n).toInt) n).2 = false := by
              rw [← ih_flag, hWn_false]
            have hto_n : (wordFold q H X n).1.toInt =
                (firFold q (SaturatingRoundHalfUp.signedMinCode w)
                  (SaturatingRoundHalfUp.signedMaxCode w) (fun n => (H n).toInt)
                  (fun n => (X n).toInt) n).1 := ih_to hWn_false
            have hW_eq : (wordFold q H X (n + 1)).2 =
                (wordStep q (wordFold q H X n).1 false (H n) (X n)).2 := by
              have hEq : wordFold q H X (n + 1) =
                  wordStep q (wordFold q H X n).1 (wordFold q H X n).2
                    (H n) (X n) := rfl
              rw [hEq, hWn_false]
            have hI_eq : (firFold q (SaturatingRoundHalfUp.signedMinCode w)
                (SaturatingRoundHalfUp.signedMaxCode w) (fun n => (H n).toInt)
                (fun n => (X n).toInt) (n + 1)).2 =
                (firStep q (SaturatingRoundHalfUp.signedMinCode w)
                  (SaturatingRoundHalfUp.signedMaxCode w)
                  (firFold q (SaturatingRoundHalfUp.signedMinCode w)
                    (SaturatingRoundHalfUp.signedMaxCode w) (fun n => (H n).toInt)
                    (fun n => (X n).toInt) n).1 false ((H n).toInt)
                  ((X n).toInt)).2 := by
              have hEq : firFold q (SaturatingRoundHalfUp.signedMinCode w)
                  (SaturatingRoundHalfUp.signedMaxCode w) (fun n => (H n).toInt)
                  (fun n => (X n).toInt) (n + 1) =
                  firStep q (SaturatingRoundHalfUp.signedMinCode w)
                    (SaturatingRoundHalfUp.signedMaxCode w)
                    (firFold q (SaturatingRoundHalfUp.signedMinCode w)
                      (SaturatingRoundHalfUp.signedMaxCode w) (fun n => (H n).toInt)
                      (fun n => (X n).toInt) n).1
                    (firFold q (SaturatingRoundHalfUp.signedMinCode w)
                      (SaturatingRoundHalfUp.signedMaxCode w) (fun n => (H n).toInt)
                      (fun n => (X n).toInt) n).2 ((H n).toInt) ((X n).toInt) := rfl
              rw [hEq, hIn_false]
            rw [hW_eq, hI_eq]
            have hflag_eq := wordStep_flag_eq_firStep w q hw hq
              (wordFold q H X n).1 (H n) (X n)
            rw [hto_n] at hflag_eq
            exact hflag_eq
        constructor
        · exact hflag_succ
        · intro hsucc_false
          have hWn_false : (wordFold q H X n).2 = false := by
            by_cases h : (wordFold q H X n).2 = true
            · have hWtrue : (wordFold q H X (n + 1)).2 = true := by
                rw [hWsucc2, h, Bool.true_or]
              rw [hsucc_false] at hWtrue
              cases hWtrue
            · exact Bool.eq_false_iff.mpr h
          have hIn_false : (firFold q (SaturatingRoundHalfUp.signedMinCode w)
              (SaturatingRoundHalfUp.signedMaxCode w) (fun n => (H n).toInt)
              (fun n => (X n).toInt) n).2 = false := by
            rw [← ih_flag, hWn_false]
          have hto_n : (wordFold q H X n).1.toInt =
              (firFold q (SaturatingRoundHalfUp.signedMinCode w)
                (SaturatingRoundHalfUp.signedMaxCode w) (fun n => (H n).toInt)
                (fun n => (X n).toInt) n).1 := ih_to hWn_false
          have hstep_false : stepOverflow q (wordFold q H X n).1 (H n)
              (X n) = false := by
            have hEq := hWsucc2
            rw [hsucc_false, hWn_false, Bool.false_or] at hEq
            exact hEq.symm
          have hW1_eq : (wordFold q H X (n + 1)).1 =
              (wordStep q (wordFold q H X n).1 false (H n) (X n)).1 := by
            have hEq : wordFold q H X (n + 1) =
                wordStep q (wordFold q H X n).1 (wordFold q H X n).2
                  (H n) (X n) := rfl
            rw [hEq, hWn_false]
          have hI1_eq : (firFold q (SaturatingRoundHalfUp.signedMinCode w)
              (SaturatingRoundHalfUp.signedMaxCode w) (fun n => (H n).toInt)
              (fun n => (X n).toInt) (n + 1)).1 =
              (firStep q (SaturatingRoundHalfUp.signedMinCode w)
                (SaturatingRoundHalfUp.signedMaxCode w)
                (firFold q (SaturatingRoundHalfUp.signedMinCode w)
                  (SaturatingRoundHalfUp.signedMaxCode w) (fun n => (H n).toInt)
                  (fun n => (X n).toInt) n).1 false ((H n).toInt)
                ((X n).toInt)).1 := by
            have hEq : firFold q (SaturatingRoundHalfUp.signedMinCode w)
                (SaturatingRoundHalfUp.signedMaxCode w) (fun n => (H n).toInt)
                (fun n => (X n).toInt) (n + 1) =
                firStep q (SaturatingRoundHalfUp.signedMinCode w)
                  (SaturatingRoundHalfUp.signedMaxCode w)
                  (firFold q (SaturatingRoundHalfUp.signedMinCode w)
                    (SaturatingRoundHalfUp.signedMaxCode w) (fun n => (H n).toInt)
                    (fun n => (X n).toInt) n).1
                  (firFold q (SaturatingRoundHalfUp.signedMinCode w)
                    (SaturatingRoundHalfUp.signedMaxCode w) (fun n => (H n).toInt)
                    (fun n => (X n).toInt) n).2 ((H n).toInt) ((X n).toInt) := rfl
            rw [hEq, hIn_false]
          have hstep_val := wordStep_value_eq_firStep_of_no_overflow w q hw hq
            (wordFold q H X n).1 (H n) (X n) hstep_false
          rw [hto_n] at hstep_val
          rw [hW1_eq, hI1_eq]
          exact hstep_val

set_option linter.unusedVariables false in
/-- For `1 ≤ w` and `q < w`, two's-complement words implement the fixed-point FIR filter at scale
`2⁻q`:
signed decoding is a range bijection, wrapped arithmetic and signed flags refine
integer arithmetic, and sign-extended wide multiplication followed by safe bias
addition and arithmetic shifting implements half-up rounding. The decoded states
agree at every clean prefix, and fresh overflow detects either an out-of-range
rounded product or an out-of-range running sum. With coefficient and input decoding errors at
most half a grid step, a clean output satisfies `fixed_point_fir_error_bound`.

Source: ATLAS, "Two's-complement words implement the fixed-point FIR filter";
D. A. Patterson and J. L. Hennessy, *Computer Organization and Design: The
Hardware/Software Interface*, 5th ed., Morgan Kaufmann, 2014, Chapter 3;
A. V. Oppenheim and R. W. Schafer, *Discrete-Time Signal Processing*, 3rd ed.,
Pearson, 2010, Chapter 6. -/
public theorem twoComplementWordsImplementFIR
    (w q : ℕ) (hw : 1 ≤ w) (hq : q < w) :
    (∀ u : BitVec w,
      u.toInt =
        (if u.getLsbD (w - 1) then -(2 : ℤ) ^ (w - 1) else 0) +
          ∑ i : Fin (w - 1), if u.getLsbD i.val then (2 : ℤ) ^ i.val else 0) ∧
    (Function.Injective (fun u : BitVec w => u.toInt) ∧
      ∀ z : ℤ, ((∃ u : BitVec w, u.toInt = z) ↔ signedFits w z) ∧
        (signedFits w z ↔ -(2 : ℤ) ^ (w - 1) ≤ z ∧ z < (2 : ℤ) ^ (w - 1))) ∧
    (∀ a b : BitVec w,
      (a + b = BitVec.ofInt w (a.toInt + b.toInt)) ∧
      (a * b = BitVec.ofInt w (a.toInt * b.toInt)) ∧
      (signedFits w (a.toInt + b.toInt) → (a + b).toInt = a.toInt + b.toInt) ∧
      (signedFits w (a.toInt * b.toInt) → (a * b).toInt = a.toInt * b.toInt) ∧
      (a.saddOverflow b = true ↔ ¬ signedFits w (a.toInt + b.toInt)) ∧
      (a.smulOverflow b = true ↔ ¬ signedFits w (a.toInt * b.toInt))) ∧
    (∀ a b : BitVec w,
      signedFits (2 * w) (a.toInt * b.toInt) ∧
      (wideProduct a b).toInt = a.toInt * b.toInt ∧
      (q = 0 → roundedProduct q a b = wideProduct a b) ∧
      (0 < q →
        let p := wideProduct a b
        let bias := BitVec.ofInt (2 * w) ((2 : ℤ) ^ (q - 1))
        bias.toInt = (2 : ℤ) ^ (q - 1) ∧
        signedFits (2 * w) (a.toInt * b.toInt + (2 : ℤ) ^ (q - 1)) ∧
        p.saddOverflow bias = false ∧
        (p + bias).toInt = a.toInt * b.toInt + (2 : ℤ) ^ (q - 1) ∧
        roundedProduct q a b = (p + bias).sshiftRight q) ∧
      (roundedProduct q a b).toInt = roundHalfUpShift q (a.toInt * b.toInt)) ∧
    (∀ acc a b : BitVec w,
      (stepOverflow q acc a b = true ↔
        ¬ signedFits w (roundHalfUpShift q (a.toInt * b.toInt)) ∨
          ¬ signedFits w (acc.toInt + roundHalfUpShift q (a.toInt * b.toInt))) ∧
      (wordStep q acc false a b).2 =
        (firStep q (SaturatingRoundHalfUp.signedMinCode w)
          (SaturatingRoundHalfUp.signedMaxCode w) acc.toInt false a.toInt b.toInt).2 ∧
      (stepOverflow q acc a b = false →
        (wordStep q acc false a b).1.toInt =
          (firStep q (SaturatingRoundHalfUp.signedMinCode w)
            (SaturatingRoundHalfUp.signedMaxCode w) acc.toInt false a.toInt b.toInt).1)) ∧
    (∀ H X : ℕ → BitVec w,
      let W := wordFold q H X
      let I := firFold q (SaturatingRoundHalfUp.signedMinCode w)
        (SaturatingRoundHalfUp.signedMaxCode w) (fun n => (H n).toInt)
        (fun n => (X n).toInt)
      (∀ n : ℕ, (W n).2 = (I n).2) ∧
      (∀ n : ℕ, (W n).2 = false →
        (W n).1.toInt = (I n).1 ∧
        (stepOverflow q (W n).1 (H n) (X n) = true ↔
          ¬ signedFits w (roundHalfUpShift q ((H n).toInt * (X n).toInt)) ∨
            ¬ signedFits w ((I n).1 +
              roundHalfUpShift q ((H n).toInt * (X n).toInt))))) ∧
    (∀ (m : ℕ) (h x : Fin m → ℝ) (hc xc : Fin m → BitVec w),
      let δ : ℝ := 1 / (2 * (2 : ℝ) ^ q)
      let W := wordFold q (extendWords hc) (extendWords xc) m
      let c := firCode q (SaturatingRoundHalfUp.signedMinCode w)
        (SaturatingRoundHalfUp.signedMaxCode w) (fun k => (hc k).toInt)
        (fun k => (xc k).toInt)
      ∀ (hdh : ∀ k : Fin m, |decode q (hc k).toInt - h k| ≤ δ)
        (hdx : ∀ k : Fin m, |decode q (xc k).toInt - x k| ≤ δ)
        (hno : W.2 = false),
        firOverflow q (SaturatingRoundHalfUp.signedMinCode w)
          (SaturatingRoundHalfUp.signedMaxCode w) (fun k => (hc k).toInt)
          (fun k => (xc k).toInt) = false ∧
        ∃ ŷ : ℝ, ŷ = decode q c ∧
          (W.1.toInt : ℝ) = (2 : ℝ) ^ q * ŷ ∧
          |ŷ - ∑ k : Fin m, h k * x k| ≤
            δ * (∑ k : Fin m, |h k|) + δ * (∑ k : Fin m, |x k|) +
              (m : ℝ) * δ ^ 2 + (m : ℝ) * δ) := by
  refine ⟨?hdecode, ?hrange, ?harith, ?hround, ?hstep, ?hfold, ?houtput⟩
  · intro u
    have htoNat_lt : u.toNat < 2 ^ w := u.isLt
    have hsum_nat := nat_eq_sum_testBit w u.toNat htoNat_lt
    have hget : ∀ i, u.getLsbD i = u.toNat.testBit i := fun _ => rfl
    simp only [← hget] at hsum_nat
    have hw1 : w = (w - 1) + 1 := by omega
    have hsum_split : Finset.sum (Finset.range w)
          (fun i => if u.getLsbD i then 2 ^ i else 0)
          = Finset.sum (Finset.range (w - 1))
            (fun i => if u.getLsbD i then 2 ^ i else 0)
            + (if u.getLsbD (w - 1) then 2 ^ (w - 1) else 0) := by
      have h := Finset.sum_range_succ
        (fun i => if u.getLsbD i then 2 ^ i else 0) (w - 1)
      rw [← hw1] at h
      exact h
    have htoNat_eq : u.toNat
        = Finset.sum (Finset.range (w - 1))
            (fun i => if u.getLsbD i then 2 ^ i else 0)
          + (if u.getLsbD (w - 1) then 2 ^ (w - 1) else 0) :=
      hsum_nat.trans hsum_split
    have hmsb : u.msb = u.getLsbD (w - 1) :=
      BitVec.msb_eq_getLsbD_last u
    have htoInt_eq : u.toInt
        = if u.getLsbD (w - 1) then ((u.toNat : ℤ) - (((2 ^ w : ℕ)) : ℤ))
          else (u.toNat : ℤ) := by
      have hcond := BitVec.toInt_eq_msb_cond u
      rw [hmsb] at hcond
      exact hcond
    have hcast_pow_top : (((2 ^ (w - 1) : ℕ)) : ℤ) = (2 : ℤ) ^ (w - 1) := by
      simp [Nat.cast_pow]
    have hcast_pow_w : (((2 ^ w : ℕ)) : ℤ) = (2 : ℤ) ^ w := by
      simp [Nat.cast_pow]
    have hpow_w : (2 : ℤ) ^ w = 2 * (2 : ℤ) ^ (w - 1) := by
      conv_lhs => rw [hw1, pow_succ]
      ring
    have hcast_sum : (((Finset.sum (Finset.range (w - 1))
            (fun i => if u.getLsbD i then 2 ^ i else 0) : ℕ)) : ℤ)
        = Finset.sum (Finset.range (w - 1))
          (fun i => (if u.getLsbD i then (2 : ℤ) ^ i else 0)) := by
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hb : u.getLsbD i = true
      · simp [hb, Nat.cast_pow]
      · have hnb : u.getLsbD i = false := Bool.eq_false_iff.mpr hb
        simp [hnb]
    have hfin : Finset.sum (Finset.range (w - 1))
          (fun i => (if u.getLsbD i then (2 : ℤ) ^ i else 0))
          = ∑ i : Fin (w - 1),
            (if u.getLsbD i.val then (2 : ℤ) ^ i.val else 0) :=
      (Fin.sum_univ_eq_sum_range _ _).symm
    have hlower_eq : (((Finset.sum (Finset.range (w - 1))
            (fun i => if u.getLsbD i then 2 ^ i else 0) : ℕ)) : ℤ)
        = ∑ i : Fin (w - 1),
          (if u.getLsbD i.val then (2 : ℤ) ^ i.val else 0) :=
      hcast_sum.trans hfin
    by_cases htop : u.getLsbD (w - 1) = true
    · have htoNat_true : u.toNat
          = Finset.sum (Finset.range (w - 1))
              (fun i => if u.getLsbD i then 2 ^ i else 0) + 2 ^ (w - 1) := by
        simpa [htop] using htoNat_eq
      have htoInt_true : u.toInt
          = (u.toNat : ℤ) - (((2 ^ w : ℕ)) : ℤ) := by
        simpa [htop] using htoInt_eq
      have htoNat_cast : (u.toNat : ℤ)
          = (((Finset.sum (Finset.range (w - 1))
              (fun i => if u.getLsbD i then 2 ^ i else 0) : ℕ)) : ℤ)
            + (2 : ℤ) ^ (w - 1) := by
        rw [htoNat_true, Nat.cast_add, hcast_pow_top]
      rw [htoInt_true, htoNat_cast, hcast_pow_w, hpow_w, hlower_eq]
      simp [htop]
      ring
    · have htop_false : u.getLsbD (w - 1) = false :=
        Bool.eq_false_iff.mpr htop
      have htoNat_false : u.toNat
          = Finset.sum (Finset.range (w - 1))
            (fun i => if u.getLsbD i then 2 ^ i else 0) := by
        simpa [htop_false] using htoNat_eq
      have htoInt_false : u.toInt = (u.toNat : ℤ) := by
        simpa [htop_false] using htoInt_eq
      have htoNat_cast : (u.toNat : ℤ)
          = (((Finset.sum (Finset.range (w - 1))
              (fun i => if u.getLsbD i then 2 ^ i else 0) : ℕ)) : ℤ) := by
        rw [htoNat_false]
      rw [htoInt_false, htoNat_cast, hlower_eq]
      simp [htop_false]
  · constructor
    · intro a b hab
      exact BitVec.eq_of_toInt_eq hab
    · intro z
      constructor
      · constructor
        · rintro ⟨u, rfl⟩
          unfold signedFits
          exact ⟨BitVec.le_toInt u, BitVec.toInt_le⟩
        · intro hfits
          obtain ⟨h1, h2⟩ := (signedFits_iff_range w z).mp hfits
          exact ⟨BitVec.ofInt w z, BitVec.toInt_ofInt_eq_self (by omega) h1 h2⟩
      · exact signedFits_iff_range w z
  · intro a b
    exact ⟨add_eq_ofInt_toInt w a b, mul_eq_ofInt_toInt w a b,
      toInt_add_of_fits w a b, toInt_mul_of_fits w a b,
      saddOverflow_true_iff_fits w a b, smulOverflow_true_iff_fits w a b⟩
  · intro a b
    refine ⟨prod_fits_wide w hw a b, wideProduct_toInt w hw a b, ?hq0, ?hqpos,
      roundedProduct_toInt w q hw hq a b⟩
    · intro hq0
      unfold roundedProduct
      simp [hq0]
    · intro hpos
      have hwide : (wideProduct a b).toInt = a.toInt * b.toInt :=
        wideProduct_toInt w hw a b
      have hbias : (BitVec.ofInt (2 * w) ((2 : ℤ) ^ (q - 1))).toInt
          = (2 : ℤ) ^ (q - 1) := bias_toInt w q hw hq hpos
      have hfits : signedFits (2 * w)
          ((wideProduct a b).toInt
            + (BitVec.ofInt (2 * w) ((2 : ℤ) ^ (q - 1))).toInt) := by
        rw [hwide, hbias]
        exact prod_add_bias_fits w q hw hq hpos a b
      have hno : ¬ (wideProduct a b).saddOverflow
          (BitVec.ofInt (2 * w) ((2 : ℤ) ^ (q - 1))) = true := by
        intro hh
        exact ((saddOverflow_true_iff_fits (2 * w) _ _).mp hh) hfits
      have hfalse : (wideProduct a b).saddOverflow
          (BitVec.ofInt (2 * w) ((2 : ℤ) ^ (q - 1))) = false :=
        Bool.eq_false_iff.mpr hno
      have hadd : (wideProduct a b + BitVec.ofInt (2 * w) ((2 : ℤ) ^ (q - 1))).toInt
          = a.toInt * b.toInt + (2 : ℤ) ^ (q - 1) := by
        have h := toInt_add_of_fits (2 * w) (wideProduct a b)
          (BitVec.ofInt (2 * w) ((2 : ℤ) ^ (q - 1))) hfits
        simpa [hwide, hbias] using h
      have hround : roundedProduct q a b
          = (wideProduct a b + BitVec.ofInt (2 * w) ((2 : ℤ) ^ (q - 1))).sshiftRight q := by
        unfold roundedProduct
        simp [ne_of_gt hpos]
      exact ⟨hbias, prod_add_bias_fits w q hw hq hpos a b, hfalse, hadd, hround⟩
  · intro acc a b
    refine ⟨stepOverflow_true_iff w q hw hq acc a b, ?hflag, ?hto⟩
    · exact wordStep_flag_eq_firStep w q hw hq acc a b
    · intro hno
      exact wordStep_value_eq_firStep_of_no_overflow w q hw hq acc a b hno
  · intro H X
    have hP : ∀ n : ℕ,
        ((wordFold q H X n).2 =
          (firFold q (SaturatingRoundHalfUp.signedMinCode w)
            (SaturatingRoundHalfUp.signedMaxCode w) (fun n => (H n).toInt)
            (fun n => (X n).toInt) n).2) ∧
        (((wordFold q H X n).2 = false) →
          (wordFold q H X n).1.toInt =
            (firFold q (SaturatingRoundHalfUp.signedMinCode w)
              (SaturatingRoundHalfUp.signedMaxCode w) (fun n => (H n).toInt)
              (fun n => (X n).toInt) n).1) := fun n =>
      fold_correspondence w q hw hq H X n
    constructor
    · intro n
      exact (hP n).1
    · intro n hWn_false
      have hto := (hP n).2 hWn_false
      refine ⟨hto, ?hstep_iff⟩
      have hiff := stepOverflow_true_iff w q hw hq (wordFold q H X n).1
        (H n) (X n)
      have hto_eq : (wordFold q H X n).1.toInt +
          roundHalfUpShift q ((H n).toInt * (X n).toInt) =
          (firFold q (SaturatingRoundHalfUp.signedMinCode w)
            (SaturatingRoundHalfUp.signedMaxCode w) (fun n => (H n).toInt)
            (fun n => (X n).toInt) n).1 +
            roundHalfUpShift q ((H n).toInt * (X n).toInt) := by
        rw [hto]
      rw [hto_eq] at hiff
      exact hiff
  · intro m h x hc xc
    dsimp only
    intro hdh hdx hno
    have hcorr := fold_correspondence w q hw hq (extendWords hc)
      (extendWords xc) m
    have hIm_false : (firFold q (SaturatingRoundHalfUp.signedMinCode w)
        (SaturatingRoundHalfUp.signedMaxCode w)
        (fun n => ((extendWords hc n).toInt))
        (fun n => ((extendWords xc n).toInt)) m).2 = false := by
      rw [← hcorr.1, hno]
    have hH_eq : (fun n => ((extendWords hc n).toInt)) =
        (fun i => if hlt : i < m then ((hc ⟨i, hlt⟩).toInt) else 0) := by
      funext n
      by_cases hn : n < m <;> simp [extendWords, hn]
    have hX_eq : (fun n => ((extendWords xc n).toInt)) =
        (fun i => if hlt : i < m then ((xc ⟨i, hlt⟩).toInt) else 0) := by
      funext n
      by_cases hn : n < m <;> simp [extendWords, hn]
    have hfir_no : firOverflow q (SaturatingRoundHalfUp.signedMinCode w)
        (SaturatingRoundHalfUp.signedMaxCode w) (fun k => (hc k).toInt)
        (fun k => (xc k).toInt) = false := by
      unfold firOverflow
      rw [← hH_eq, ← hX_eq]
      exact hIm_false
    have hto_eq : (wordFold q (extendWords hc) (extendWords xc) m).1.toInt =
        (firFold q (SaturatingRoundHalfUp.signedMinCode w)
          (SaturatingRoundHalfUp.signedMaxCode w)
          (fun n => ((extendWords hc n).toInt))
          (fun n => ((extendWords xc n).toInt)) m).1 :=
      hcorr.2 hno
    have hcode_eq : (firFold q (SaturatingRoundHalfUp.signedMinCode w)
        (SaturatingRoundHalfUp.signedMaxCode w)
        (fun n => ((extendWords hc n).toInt))
        (fun n => ((extendWords xc n).toInt)) m).1 =
        firCode q (SaturatingRoundHalfUp.signedMinCode w)
          (SaturatingRoundHalfUp.signedMaxCode w) (fun k => (hc k).toInt)
          (fun k => (xc k).toInt) := by
      unfold firCode
      rw [hH_eq, hX_eq]
    have hWc : (wordFold q (extendWords hc) (extendWords xc) m).1.toInt =
        firCode q (SaturatingRoundHalfUp.signedMinCode w)
          (SaturatingRoundHalfUp.signedMaxCode w) (fun k => (hc k).toInt)
          (fun k => (xc k).toInt) := hto_eq.trans hcode_eq
    refine ⟨hfir_no, ?hex⟩
    have hbound := fixed_point_fir_error_bound q w m hw h x
      (fun k => (hc k).toInt) (fun k => (xc k).toInt) hdx hdh hfir_no
    refine ⟨decode q (firCode q (SaturatingRoundHalfUp.signedMinCode w)
      (SaturatingRoundHalfUp.signedMaxCode w) (fun k => (hc k).toInt)
      (fun k => (xc k).toInt)), rfl, ?hcast, ?herr⟩
    · have hpow_ne : (2 : ℝ) ^ q ≠ 0 :=
        pow_ne_zero _ (by norm_num)
      have hdecode : decode q (firCode q (SaturatingRoundHalfUp.signedMinCode w)
          (SaturatingRoundHalfUp.signedMaxCode w) (fun k => (hc k).toInt)
          (fun k => (xc k).toInt)) =
          ((firCode q (SaturatingRoundHalfUp.signedMinCode w)
            (SaturatingRoundHalfUp.signedMaxCode w) (fun k => (hc k).toInt)
            (fun k => (xc k).toInt) : ℤ) : ℝ) / (2 : ℝ) ^ q := rfl
      rw [hWc, hdecode, mul_comm]
      exact (div_mul_cancel₀ _ hpow_ne).symm
    · have hideal : OrderedDotProductError.outputIdeal m h x
          = ∑ k : Fin m, h k * x k := rfl
      rw [hideal] at hbound
      have hpow2 : (m : ℝ) * (1 / (2 * (2 : ℝ) ^ q)) ^ 2
          = (m : ℝ) * (1 / (2 * (2 : ℝ) ^ q)) * (1 / (2 * (2 : ℝ) ^ q)) := by
        ring
      rw [← hpow2] at hbound
      exact hbound

end InformationTheory.TwoComplementFIR
