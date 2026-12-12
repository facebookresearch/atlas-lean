/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic

/-! # Exact finite residuals for dyadic binomial moments -/

@[expose] public section
namespace DyadicTail

/-- **Truncated dyadic moment of a binomial-basis function.**
Weight the nonnegative integer $i$ by $2^{-(i+1)}$, and evaluate the basis polynomial
$\binom ik$ on it. At cutoff $N$ only the terms with $i<N$ are included. No infinite-sum
operations or floating-point approximations enter the calculation.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 7 exercises, Exercise 1, p. 132,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The exercise concerns powers against a
geometric weight. These binomial-basis partial sums give an exact finite calculation. -/
def partialSum (N k : Nat) : ℚ := ∑ i ∈ Finset.range N, (i.choose k:ℚ)/(2:ℚ)^(i+1)

/-- **The unaccounted part is an explicit prefix of a Pascal row.**
Sum the first $k+1$ entries of row $N$ of Pascal's triangle, then divide by $2^N$.
With the convention that out-of-range entries vanish this applies unchanged at $N=0$
and $k>N$. For fixed $k$ its numerator grows at most polynomially in the cutoff.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 7 exercises, Exercise 1, p. 132,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This residual formula is supplied here
for the normalized dyadic weights. -/
def rest (N k : Nat) : ℚ := (∑ j ∈ Finset.range (k+1), (N.choose j:ℚ))/(2:ℚ)^N

/-- **Every finite binomial-basis moment has an exact dyadic truncation certificate.**
The normalized sum through $N-1$ plus the displayed residual is one, for any natural $N,k$.
For any finite rational linear combination the same residuals combine with the coefficients,
without requiring positive coefficients. This describes the finite identity, not a numerical
error estimate for arbitrary nonintegral powers.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 7 exercises, Exercise 1, p. 132,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The exercise asks for convergence of
polynomially weighted dyadic sums. These finite equalities give a discrete refinement for
binomial-basis weights. -/
theorem certificate (N k : Nat) (c : List (Nat × ℚ)) :
    partialSum N k+rest N k=1 ∧
    (c.map (fun (j,v) => v*partialSum N j)).sum+(c.map (fun (j,v) => v*rest N j)).sum=
      (c.map Prod.snd).sum := by
  have row (n j : Nat) : (∑ i ∈ Finset.range (j+1), ((n+1).choose i:ℚ)) + n.choose j =
      2 * ∑ i ∈ Finset.range (j+1), (n.choose i:ℚ) := by
    induction j with
    | zero => simp; norm_num
    | succ j ih =>
      rw [Finset.sum_range_succ _ (j+1),Finset.sum_range_succ _ (j+1),Nat.choose_succ_succ]
      push_cast; linarith
  have all (n j : Nat) : partialSum n j+rest n j=1 := by
    induction n with
    | zero =>
      suffices h : (∑ i ∈ Finset.range (j+1), (Nat.choose 0 i:ℚ)) = 1 by
        simpa [partialSum,rest] using h
      induction j with
      | zero => simp
      | succ j ih => rw [Finset.sum_range_succ]; simpa using ih
    | succ n ih =>
      have step : partialSum (n+1) j=partialSum n j+(n.choose j:ℚ)/(2:ℚ)^(n+1) := by
        simp [partialSum,Finset.sum_range_succ]
      rw [step,rest,pow_succ]; unfold rest at ih
      have nz : (2:ℚ)^n ≠ 0 := by positivity
      field_simp at ih ⊢; nlinarith [row n j]
  refine ⟨all _ _,?_⟩; induction c with
  | nil => simp
  | cons p c ih =>
    rcases p with ⟨j,v⟩
    simp only [List.map_cons,List.sum_cons] at *
    linear_combination ih + v * all N j

end DyadicTail
