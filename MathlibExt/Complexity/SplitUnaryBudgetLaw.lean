/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Splitting a unary budget between time and witness length -/

@[expose] public section
namespace BudgetSplit

/-- **Mass of one ordered split of a positive unary budget.**
Write the total length as $n=j+1$. The possible nonnegative time limits are indexed by
$0,\ldots,n$, and the remaining length is the witness budget. The shell of total length $n$ has
weight $w_n=1/(n(n+1))$, and each of its $n+1$ splits gets mass $w_n/(n+1)$, which is
$1/((j+1)(j+2)^2)$.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §15.2.2, equation (10), p. 274 and §15.3, p. 278,
<https://theory.cs.princeton.edu/complexity/book.pdf>. Equation (10) supplies a factor for the
total. Uniform splitting is an explicit additional convention, not an attribution of the joint
formula to the source. -/
def mass (j : Nat) : ℚ := 1/(((j:ℚ)+1)*(j+2)*(j+2))

/-- **Cumulative mass through a cutoff has the reciprocal tail.**
Through total length $N$, the sum of the masses `mass` over all ordered splits is $1-1/(N+1)$.
If instead each of the $n+1$ splits of the shell of total length $n$ receives the whole
unadjusted shell weight $w_n=1/(n(n+1))$, the sum through total length $N$ is
$\sum_{n=1}^N 1/n$.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §15.2.2, equation (10), p. 274 and §15.3, p. 278,
<https://theory.cs.princeton.edu/complexity/book.pdf>. These finite sums account for the
multiplicity of the time and witness parameters. -/
theorem cutoff (N : Nat) :
    (∑ j ∈ Finset.range N, ∑ _ ∈ Finset.range (j+2), mass j) = 1-1/((N:ℚ)+1) ∧
    (∑ j ∈ Finset.range N, ∑ _ ∈ Finset.range (j+2), (1:ℚ)/((j+1:Nat)*(j+2:Nat))) =
      ∑ j ∈ Finset.range N, (1:ℚ)/(j+1) := by
  constructor
  · induction N with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ,ih]; simp [mass]; field_simp; ring
  · apply Finset.sum_congr rfl; intro j _; simp; field_simp

/-- **Every doubling of the cutoff contributes at least another half unit without splitting.**
Through total length $2^k-1$, giving each split of the shell of total length $n$ the whole
unadjusted shell weight $w_n=1/(n(n+1))$ gives total mass at least $k/2$. Thus even though the
weights of the shells alone sum to one, that same quantity cannot be the individual weight of
each pair. The lower bound includes $k=0$.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §15.2.2, equation (10), p. 274 and §15.3, p. 278,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This diagnoses the missing
normalization when total length and a particular split are both treated as random choices. -/
theorem excess (k : Nat) : (k:ℚ)/2 ≤ ∑ j ∈ Finset.range (2^k-1),
    ∑ _ ∈ Finset.range (j+2), (1:ℚ)/((j+1:Nat)*(j+2:Nat)) := by
  rw [(cutoff _).2]; induction k with
  | zero => norm_num
  | succ k ih =>
    let m := 2^k
    have hp : 0 < m := by dsimp [m]; positivity
    rw [show 2^(k+1)-1 = (m-1)+m by dsimp [m]; rw [pow_succ]; omega,Finset.sum_range_add]
    have h : (1:ℚ)/2 ≤ ∑ x ∈ Finset.range m, 1/(((m-1+x:Nat):ℚ)+1) := by
      calc (1:ℚ)/2 = ∑ _ ∈ Finset.range m, 1/(2*(m:ℚ)) := by
             simp; field_simp
           _ ≤ _ := Finset.sum_le_sum fun x hx => by
             apply one_div_le_one_div_of_le (by positivity)
             have := Finset.mem_range.mp hx; push_cast; exact_mod_cast (by omega : m-1+x+1 ≤ 2*m)
    simp only [Nat.cast_succ]; change (k:ℚ)/2 ≤ ∑ j ∈ Finset.range (m-1), (1:ℚ)/((j:ℚ)+1) at ih
    linarith

end BudgetSplit
