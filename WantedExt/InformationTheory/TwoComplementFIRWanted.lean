/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Numerical.FixedPointFIR
public import Mathlib.Data.BitVec

/-!
# Two's-complement implementation of the fixed-point FIR filter
-/

@[expose] public section

namespace InformationTheory.TwoComplementFIR

open CSLibExt.Algorithms.Numerical.FixedPointFIR
open MathlibExt.Analysis.Numerical

/-- The integer `z` is representable as a signed `w`-bit code:
`signedMinCode w ≤ z ≤ signedMaxCode w`, that is `-2 ^ (w - 1) ≤ z ≤ 2 ^ (w - 1) - 1` for
`1 ≤ w`. At `w = 0` the range is `{-1, 0}` by the same formula. -/
def signedFits (w : ℕ) (z : ℤ) : Prop :=
  SaturatingRoundHalfUp.signedMinCode w ≤ z ∧
    z ≤ SaturatingRoundHalfUp.signedMaxCode w

/-- Multiply after sign extension to twice the operand width. -/
def wideProduct {w : ℕ} (a b : BitVec w) : BitVec (2 * w) :=
  a.signExtend (2 * w) * b.signExtend (2 * w)

/-- The wide product of `a` and `b` rounded at scale `2 ^ q` in the `2 * w`-bit register: unchanged
when `q = 0`; for `q ≥ 1`, add the `2 * w`-bit word `2 ^ (q - 1)` with wraparound, then shift
arithmetically right by `q`. This is half-up rounding of every product when `q ≤ 2 * w - 2`. -/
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

/-- For `1 ≤ w` and `q < w`, two's-complement words implement the fixed-point FIR filter at scale
`2⁻q`:
signed decoding is a range bijection, wrapped arithmetic and signed flags refine
integer arithmetic, and sign-extended wide multiplication followed by safe bias
addition and arithmetic shifting implements half-up rounding. The decoded states
agree at every clean prefix, and fresh overflow detects either an out-of-range
rounded product or an out-of-range running sum. After overflow, integer saturation
and word wrapping need not agree. With coefficient and input decoding errors at
most half a grid step, a clean output satisfies `fixed_point_fir_error_bound`.

Source: ATLAS, "Two's-complement words implement the fixed-point FIR filter";
D. A. Patterson and J. L. Hennessy, *Computer Organization and Design: The
Hardware/Software Interface*, 5th ed., Morgan Kaufmann, 2014, Chapter 3;
A. V. Oppenheim and R. W. Schafer, *Discrete-Time Signal Processing*, 3rd ed.,
Pearson, 2010, Chapter 6. This declaration records a planned result. -/
theorem_wanted twoComplementWordsImplementFIR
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
              (m : ℝ) * δ ^ 2 + (m : ℝ) * δ)

end InformationTheory.TwoComplementFIR
