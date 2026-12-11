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
§2.4.2, finite transition rows, pp. 35–36 and Definition 2.50, p. 37. Vadhan develops finite walk
matrices and stationary laws. The geometric excursion kernel and the stationary extension from its
visible part are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.SingleStateTraceKernel
open Finset
variable {I : Type*} [Fintype I]

/-- **Visible transition after a hidden excursion.** On a finite visible state space,
let $A$ be the direct transition block, $u$ the column entering the hidden state, $v$ its
exit row, and $s$ its holding probability. For $s<1$, a departure from the hidden state
chooses visible destination $j$ with mass $v_j/(1-s)$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite transition rows, pp. 35–36 and Definition 2.50, p. 37. The source specifies
one-step transition rows. This collapsed kernel sums returns through one additional holding
state. -/
noncomputable def traceRow (A : I → I → ℝ) (u v : I → ℝ) (s : ℝ) (i j : I) :=
  A i j+u i*(v j/(1-s))

/-- **Rows and finite excursion remainder.** For nonnegative stochastic rows with one
hidden state and holding probability strictly below one, the collapsed visible rows are
stochastic. Truncating after $n$ possible visits leaves exactly $s^n$ times the original
excursion contribution. This finite identity also covers $s=0$ without a special case.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite transition rows, pp. 35–36 and Definition 2.50, p. 37. Vadhan iterates the
transition matrix. The geometric truncation and normalization of this trace are derived here. -/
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

/-- **Restriction and unique stationary lift.** For finite visible coordinates, fix
visible masses $w$ and an unknown hidden mass $h$. The full invariant-measure equations are
equivalent to invariance under the collapsed kernel together with one explicit value of $h$.
Thus a stationary probability restricts to a possibly unnormalized stationary measure, and
for a fixed visible measure there is at most one lift. The algebraic equivalence only needs
$s\ne1$; nonnegative stochastic data are needed for the Markov interpretation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite transition rows, pp. 35–36 and Definition 2.50, p. 37. Definition 2.50 concerns
stationary distributions. This two-way elimination of the hidden mass is a finite trace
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
