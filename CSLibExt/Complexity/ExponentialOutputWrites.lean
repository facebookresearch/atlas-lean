/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import Cslib.Foundations.Data.Nat.PolynomialBound
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! # Output time for writing a binary exponential -/

@[expose] public section

namespace OutputWrites

open MetaMathlibExt

/-- **Visible bits in the output trace.**
An action can append one bit or leave the output unchanged. Reading the trace skips the
no-output actions and retains the others in order. The initial output is empty.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 6.1, p. 236, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
This is the one-bit output convention for the lower bound proved here. -/
def output (t : List (Option Bool)) : List Bool := t.filterMap id

/-- **Output-length bound for the binary exponential.**
On input number $x$, let a trace write the canonical binary encoding of $2^x$. The trace
uses at least $x+1$ actions. In particular, the binary input encoding of $2^n$ has length
$n+1$, whereas the required output needs at least $2^n+1$ actions.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 6.1, p. 236, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The output-cost argument is supplied here for the exercise's function. -/
theorem write_floor (x : Nat) (t : List (Option Bool))
    (h : output t = Computability.encodeNat (2 ^ x)) : x+1 ≤ t.length := by
  have hl := List.length_filterMap_le (f := (id : Option Bool → Option Bool)) (l := t)
  change (output t).length ≤ t.length at hl
  simpa [h,BinaryNatEncoding.length_encodeNat,Nat.size_pow] using hl

/-- **No polynomial input-length bound suffices on all powers of two.**
Suppose a family of traces prints the correct binary output $2^x$ for every natural input
$x$. No function polynomially bounded in the canonical binary input length can bound every
trace length, already along inputs $x=2^n$. The time spent obtaining the bits is not needed
for this conclusion: each step writes at most one of them.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 6.1, p. 236, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
This isolates the output obstruction, not a characterization of FP. -/
theorem no_poly (tr : Nat → List (Option Bool))
    (prints : ∀ x, output (tr x) = Computability.encodeNat (2 ^ x)) :
    ¬∃ f : Nat → Nat, Cslib.PolynomiallyBounded f ∧
      ∀ n, (tr (2^n)).length ≤ f (Computability.encodeNat (2^n)).length := by
  rintro ⟨f,pf,ub⟩
  obtain ⟨C,d,hf⟩ := Cslib.polynomiallyBounded_iff_le.mp pf
  let B := C * 3^d
  have lim := (tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1:ℝ)<2)).const_mul (B:ℝ)
  have z : Filter.Tendsto (fun n : Nat => (B:ℝ)*((n:ℝ)^d / 2^n)) Filter.atTop (nhds 0) := by
    simpa using lim
  obtain ⟨n,hn,hn'⟩ := ((Filter.eventually_ge_atTop 1).and
    (z.eventually_lt_const (show (0:ℝ)<1 by norm_num))).exists
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hn'
  have big : B*n^d < 2^n := by exact_mod_cast hn'
  have out := write_floor _ _ (prints (2^n))
  have cap := (ub n).trans (hf _)
  rw [BinaryNatEncoding.length_encodeNat,Nat.size_pow] at cap
  have cmp := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (show n+1+1 ≤ 3*n by omega) d)
  rw [mul_pow,←Nat.mul_assoc] at cmp
  dsimp [B] at big; omega

end OutputWrites
