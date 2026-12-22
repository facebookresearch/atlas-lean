/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Removing a state from a finite walk

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, p. 36, gives the row-vector transition rule and notes that the
uniform law is stationary for a regular digraph. The general block calculation (eliminating
one hidden state from arbitrary finite real data, and the stationary lift) is derived here.

Interpretation: for a finite walk whose hidden state is entered from visible state $i$ with
probability $u_i$, held with probability $s$ and left towards $j$ with probability $v_j$, with
$0\le s<1$, the trace kernel `traceRow` is the law of the next visible state after any number of
consecutive hidden steps, and `kernel` bounds what is lost by truncating after $n$ hidden visits.
-/

@[expose] public section
namespace MathlibExt.Probability.SingleStateTraceKernel
open Finset
variable {I : Type*} [Fintype I]

/-- **Visible transition after a hidden excursion.** For a finite index type, real matrices
$A$, real vectors $u$, $v$ and a real number $s$, the trace kernel is
$T_{ij} = A_{ij} + u_i v_j/(1-s)$. The entries are arbitrary reals, with no sign or probability
assumptions; at $s = 1$, Lean's convention $x/0 = 0$ gives $T = A$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, p. 36, gives the row-vector transition rule and notes that the uniform law is
stationary for a regular digraph. This collapsed kernel is derived here. -/
noncomputable def traceRow (A : I → I → ℝ) (u v : I → ℝ) (s : ℝ) (i j : I) :=
  A i j+u i*(v j/(1-s))

/-- **Rows and finite excursion remainder.** Let $A$ be a real matrix and $u$, $v$ real
vectors on a finite index type, all with nonnegative entries, and let $s<1$ be real, with
$\sum_j A_{ij} + u_i = 1$ for every $i$ and $\sum_j v_j + s = 1$. Then every entry of the trace
kernel $T$ is nonnegative, every row of $T$ sums to $1$, and for all $i$, $j$ and every natural
number $n$,
$T_{ij} - (A_{ij} + u_i (\sum_{k<n} s^k) v_j) = s^n (T_{ij} - A_{ij})$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, p. 36, gives the row-vector transition rule and notes that the uniform law is
stationary for a regular digraph. The geometric truncation and normalization of this trace are
derived here. -/
theorem kernel (A : I → I → ℝ) (u v : I → ℝ) (s : ℝ) (ha : ∀ i j, 0 ≤ A i j)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hs : s < 1)
    (rows : ∀ i, (∑ j, A i j) + u i = 1) (exit : (∑ j, v j) + s = 1) :
    (∀ i j, 0 ≤ traceRow A u v s i j) ∧ (∀ i, (∑ j,traceRow A u v s i j)=1) ∧
    ∀ i j (n : ℕ),traceRow A u v s i j-(A i j+u i*(∑ k ∈ range n,s^k)*v j)=
      s^n*(traceRow A u v s i j-A i j) := by
  have pos := sub_pos.mpr hs
  constructor
  · intro i j; exact add_nonneg (ha i j) (mul_nonneg (hu i) (div_nonneg (hv j) pos.le))
  constructor
  · intro i; simp only [traceRow,sum_add_distrib,← mul_sum,← sum_div]
    rw [show (∑ j,v j)=1-s by linarith,div_self pos.ne',mul_one,rows]
  · intro i j n; unfold traceRow; induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,pow_succ]; field_simp at ih ⊢; linear_combination ih

/-- **Restriction and unique stationary lift.** Let $A$ be a real matrix, $u$, $v$, $w$ real
vectors on a finite index type, and $s$, $h$ real numbers with $s\ne 1$. Then the equations
$\sum_i w_i A_{ij} + h v_j = w_j$ for every $j$ together with $\sum_i w_i u_i + h s = h$ hold
if and only if $\sum_i w_i T_{ij} = w_j$ for every $j$, where $T$ is the trace kernel, and
$h = (\sum_i w_i u_i)/(1-s)$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, p. 36, gives the row-vector transition rule and notes that the uniform law is
stationary for a regular digraph. This two-way elimination of the hidden mass is a finite trace
calculation. -/
theorem lift (A : I → I → ℝ) (u v w : I → ℝ) (s h : ℝ) (nonzero : 1 - s ≠ 0) :
    ((∀ j,(∑ i,w i*A i j)+h*v j=w j) ∧ (∑ i,w i*u i)+h*s=h) ↔
      (∀ j,(∑ i,w i*traceRow A u v s i j)=w j) ∧ h=(∑ i,w i*u i)/(1-s) := by
  have expand j : (∑ i,w i*traceRow A u v s i j)=
      (∑ i,w i*A i j)+(∑ i,w i*u i)/(1-s)*v j := by
    simp only [traceRow,mul_add,← mul_assoc,sum_add_distrib,← sum_mul]; ring
  constructor
  · rintro ⟨visible,hidden⟩; have eq : h=(∑ i,w i*u i)/(1-s) := by
      apply (eq_div_iff nonzero).mpr; linarith
    refine ⟨fun j ↦ ?_,eq⟩; rw [expand,← eq,visible]
  · rintro ⟨visible,eq⟩; constructor
    · intro j; simpa only [expand,← eq] using visible j
    · have e := (eq_div_iff nonzero).mp eq; linarith

end MathlibExt.Probability.SingleStateTraceKernel
