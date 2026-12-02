/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.Complexity
public import Mathlib.Algebra.Ring.Parity

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card

/-!
# Bounded-error and parity operators on complexity classes

Both operators apply a decision problem to the canonical encoding of the data and a witness.
The bounded-error operator counts *agreement* with the target answer, whereas the parity
operator counts positive answers and tests whether that count is odd.

## References

* S. Toda, *PP is as hard as the polynomial-time hierarchy*, SIAM J. Comput. 20 (1991),
  865–877.
* S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, January 2007 draft,
  §9.3, <https://theory.cs.princeton.edu/complexity/book.pdf#page=195>.
-/

@[expose] public section

namespace Cslib.Complexity.ClassOperators

open MetaMathlibExt.BitstringEncoding (bitEncode)
open MetaMathlibExt.ComplexityTheory

/-- Evaluate a decision problem on the canonical encoding of the input and a coin string. -/
def seedAnswer (A : DecisionProblem) (x : List Bool) {m : ℕ} (r : Fin m → Bool) : Bool :=
  A (bitEncode (x, List.ofFn r))

/-- The number of length-`m` strings on which `A` answers `b` at `x`. -/
def agreementCount (A : DecisionProblem) (x : List Bool) (m : ℕ) (b : Bool) : ℕ :=
  (Finset.univ.filter fun r : Fin m → Bool => seedAnswer A x r = b).card

/-- The number of length-`m` strings on which `A` answers `true` at `x`. -/
def acceptCount (A : DecisionProblem) (x : List Bool) (m : ℕ) : ℕ :=
  agreementCount A x m true

/-- A language `L` is in `BP C` if there are a polynomial `p` with natural-number coefficients
and a decision problem `A ∈ C` with the following property. For each input `x`, let `m = p(|x|)`.
On the canonical encoding of `x` paired with `r`, the answer of `A` equals `L x` for at least
two thirds of the `2^m` strings `r` of length `m`. At `m = 0` there is one empty string. -/
def BP (C : DecisionComplexityClass) : DecisionComplexityClass :=
  {L | ∃ p : Polynomial ℕ, ∃ A ∈ C, ∀ x,
    2 * 2 ^ (p.eval x.length) ≤ 3 * agreementCount A x (p.eval x.length) (L x)}

/-- `Parity C`: membership in the target language is equivalent to an odd number of
accepting witnesses of a prescribed polynomial length for a decision problem in `C`. -/
def Parity (C : DecisionComplexityClass) : DecisionComplexityClass :=
  {L | ∃ p : Polynomial ℕ, ∃ A ∈ C, ∀ x,
    L x = true ↔ Odd (acceptCount A x (p.eval x.length))}

/-- Parity P, the parity operator applied to polynomial-time decision problems. -/
abbrev ParityP : DecisionComplexityClass := Parity P

/-- Enlarging the underlying class can only enlarge its bounded-error class. -/
theorem bp_mono {C D : DecisionComplexityClass} (h : C ⊆ D) : BP C ⊆ BP D := by
  rintro L ⟨p, A, hA, hL⟩
  exact ⟨p, A, h hA, hL⟩

/-- Enlarging the underlying class can only enlarge its parity class. -/
theorem parity_mono {C D : DecisionComplexityClass} (h : C ⊆ D) : Parity C ⊆ Parity D := by
  rintro L ⟨p, A, hA, hL⟩
  exact ⟨p, A, h hA, hL⟩

/-- The numbers of length-`m` strings on which `A` answers `b` and `!b`, respectively,
on the canonical encoding of `x` paired with the string, sum to `2^m`. -/
theorem agreementCount_add_agreementCount_not (A : DecisionProblem) (x : List Bool)
    (m : ℕ) (b : Bool) : agreementCount A x m b + agreementCount A x m (!b) = 2 ^ m := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin m → Bool))) (fun r => seedAnswer A x r = b)
  cases b <;> simpa [agreementCount] using h

/-- With no coins, the number of length-`0` strings on which `A` answers `b` at `x` is `1`
if `A` answers `b` on the canonical encoding of `x` paired with the empty string,
and `0` otherwise. -/
theorem agreementCount_zero (A : DecisionProblem) (x : List Bool) (b : Bool) :
    agreementCount A x 0 b = if A (bitEncode (x, ([] : List Bool))) = b then 1 else 0 := by
  by_cases h : A (bitEncode (x, ([] : List Bool))) = b <;>
    simp [agreementCount, seedAnswer, h]

/-- A language `L` is in `BP C` if and only if there are a polynomial `p` with natural-number
coefficients and a decision problem `A ∈ C` such that for each input `x`, with `m = p(|x|)`,
`A` accepts the canonical encoding of `x` paired with at least two thirds of the `2^m` strings
of length `m` when `L x` is true, and at most one third of those strings when `L x` is false. -/
theorem mem_bp_iff_acceptCount (C : DecisionComplexityClass) (L : DecisionProblem) :
    L ∈ BP C ↔ ∃ p : Polynomial ℕ, ∃ A ∈ C, ∀ x,
      (L x = true → 2 * 2 ^ (p.eval x.length) ≤ 3 * acceptCount A x (p.eval x.length)) ∧
      (L x = false → 3 * acceptCount A x (p.eval x.length) ≤ 2 ^ (p.eval x.length)) := by
  constructor
  · rintro ⟨p, A, hA, h⟩
    refine ⟨p, A, hA, fun x => ⟨?_, ?_⟩⟩
    · intro hx
      simpa only [hx, acceptCount] using h x
    · intro hx
      have he := agreementCount_add_agreementCount_not A x (p.eval x.length) true
      have hh := h x
      rw [hx] at hh
      change acceptCount A x (p.eval x.length) +
        agreementCount A x (p.eval x.length) false = 2 ^ (p.eval x.length) at he
      omega
  · rintro ⟨p, A, hA, h⟩
    refine ⟨p, A, hA, fun x => ?_⟩
    cases hx : L x
    · have he := agreementCount_add_agreementCount_not A x (p.eval x.length) true
      change acceptCount A x (p.eval x.length) +
        agreementCount A x (p.eval x.length) false = 2 ^ (p.eval x.length) at he
      have hh := (h x).2 hx
      omega
    · exact (h x).1 hx

/-- With no coins, the accepting count at `x` is odd if and only if `A` accepts the
canonical encoding of `x` paired with the empty string. -/
theorem odd_acceptCount_zero_iff (A : DecisionProblem) (x : List Bool) :
    Odd (acceptCount A x 0) ↔ A (bitEncode (x, ([] : List Bool))) = true := by
  rw [acceptCount, agreementCount_zero]
  split <;> simp_all

end Cslib.Complexity.ClassOperators
