/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Numerical.IEEESemantics

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.FloatingPoint.IEEE

/-- **IEEE operations agree with rounding in the normal range.** Let `F` be a binary format
with precision `p` and last-place exponents in `[qmin, qmax]`, and let `x` and `y` be finite
values of `F` (with `y ≠ 0` for division). If the exact result `x ∘ y`, for `∘` one of `+`,
`-`, `×`, `÷`, lies in the normal range of the format --- its absolute value is at least the
smallest normal number `2 ^ (qmin + p - 1)` and at most the largest finite number `F.maxFinite` ---
then, rounding to nearest with ties to even, the value the operation returns is the finite
number `fl (x ∘ y)`: it agrees with the rounding model of floating-point arithmetic. Moreover,
whenever the exact result has absolute value at most `F.maxFinite` --- zero and subnormal-range
results included --- every rounding mode returns a finite number and raises no overflow. The
statement concerns these values, not the other flags the operations also return.

Source: IEEE Std 754-2019; D. Goldberg, *What every computer scientist should know about
floating-point arithmetic*, ACM Computing Surveys 23(1), 1991, Section 2 (each basic operation
delivers the exactly rounded result). -/
theorem_wanted eval_agrees_with_fl_of_normal {F : BinaryFormat}
    (sx sy : Bool) (x y : ℝ) (hx₀ : 0 ≤ x) (hx : IsFloatIn F.prec F.qmin F.qmax x)
    (hy₀ : 0 ≤ y) (hy : IsFloatIn F.prec F.qmin F.qmax y) :
    let X := (if sx then -x else x);
    let Y := (if sy then -y else y);
    ((((2 : ℝ) ^ (F.qmin + ((F.prec : ℤ) - 1)) ≤ |X + Y| →
      |X + Y| ≤ F.maxFinite →
      ∃ (h₀ : 0 ≤ |fl F.prec (X + Y)|)
        (hmem : IsFloatIn F.prec F.qmin F.qmax |fl F.prec (X + Y)|),
        ((Operation.add (Value.finite sx x hx₀ hx) (Value.finite sy y hy₀ hy)).eval
          RoundingMode.nearestEven).1 =
          Value.finite (decide (fl F.prec (X + Y) < 0)) |fl F.prec (X + Y)| h₀ hmem) ∧
      ((2 : ℝ) ^ (F.qmin + ((F.prec : ℤ) - 1)) ≤ |X - Y| →
      |X - Y| ≤ F.maxFinite →
      ∃ (h₀ : 0 ≤ |fl F.prec (X - Y)|)
        (hmem : IsFloatIn F.prec F.qmin F.qmax |fl F.prec (X - Y)|),
        ((Operation.sub (Value.finite sx x hx₀ hx) (Value.finite sy y hy₀ hy)).eval
          RoundingMode.nearestEven).1 =
          Value.finite (decide (fl F.prec (X - Y) < 0)) |fl F.prec (X - Y)| h₀ hmem) ∧
      ((2 : ℝ) ^ (F.qmin + ((F.prec : ℤ) - 1)) ≤ |X * Y| →
      |X * Y| ≤ F.maxFinite →
      ∃ (h₀ : 0 ≤ |fl F.prec (X * Y)|)
        (hmem : IsFloatIn F.prec F.qmin F.qmax |fl F.prec (X * Y)|),
        ((Operation.mul (Value.finite sx x hx₀ hx) (Value.finite sy y hy₀ hy)).eval
          RoundingMode.nearestEven).1 =
          Value.finite (decide (fl F.prec (X * Y) < 0)) |fl F.prec (X * Y)| h₀ hmem) ∧
      (y ≠ 0 →
      (2 : ℝ) ^ (F.qmin + ((F.prec : ℤ) - 1)) ≤ |X / Y| →
      |X / Y| ≤ F.maxFinite →
      ∃ (h₀ : 0 ≤ |fl F.prec (X / Y)|)
        (hmem : IsFloatIn F.prec F.qmin F.qmax |fl F.prec (X / Y)|),
        ((Operation.div (Value.finite sx x hx₀ hx) (Value.finite sy y hy₀ hy)).eval
          RoundingMode.nearestEven).1 =
          Value.finite (decide (fl F.prec (X / Y) < 0)) |fl F.prec (X / Y)| h₀ hmem)) ∧
      ((∀ (r : RoundingMode), |X + Y| ≤ F.maxFinite →
      ∃ (s : Bool) (m : ℝ) (h₀ : 0 ≤ m)
        (hmem : IsFloatIn F.prec F.qmin F.qmax m),
        ((Operation.add (Value.finite sx x hx₀ hx) (Value.finite sy y hy₀ hy)).eval r).1 =
          Value.finite s m h₀ hmem ∧
        ((Operation.add (Value.finite sx x hx₀ hx) (Value.finite sy y hy₀ hy)).eval r).2.overflow =
          false) ∧
      (∀ (r : RoundingMode), |X - Y| ≤ F.maxFinite →
      ∃ (s : Bool) (m : ℝ) (h₀ : 0 ≤ m)
        (hmem : IsFloatIn F.prec F.qmin F.qmax m),
        ((Operation.sub (Value.finite sx x hx₀ hx) (Value.finite sy y hy₀ hy)).eval r).1 =
          Value.finite s m h₀ hmem ∧
        ((Operation.sub (Value.finite sx x hx₀ hx) (Value.finite sy y hy₀ hy)).eval r).2.overflow =
          false) ∧
      (∀ (r : RoundingMode), |X * Y| ≤ F.maxFinite →
      ∃ (s : Bool) (m : ℝ) (h₀ : 0 ≤ m)
        (hmem : IsFloatIn F.prec F.qmin F.qmax m),
        ((Operation.mul (Value.finite sx x hx₀ hx) (Value.finite sy y hy₀ hy)).eval r).1 =
          Value.finite s m h₀ hmem ∧
        ((Operation.mul (Value.finite sx x hx₀ hx) (Value.finite sy y hy₀ hy)).eval r).2.overflow =
          false) ∧
      (y ≠ 0 →
      ∀ (r : RoundingMode), |X / Y| ≤ F.maxFinite →
      ∃ (s : Bool) (m : ℝ) (h₀ : 0 ≤ m)
        (hmem : IsFloatIn F.prec F.qmin F.qmax m),
        ((Operation.div (Value.finite sx x hx₀ hx) (Value.finite sy y hy₀ hy)).eval r).1 =
          Value.finite s m h₀ hmem ∧
        ((Operation.div (Value.finite sx x hx₀ hx) (Value.finite sy y hy₀ hy)).eval r).2.overflow =
          false)))

end Cslib.Algorithms.Lean.FloatingPoint.IEEE
