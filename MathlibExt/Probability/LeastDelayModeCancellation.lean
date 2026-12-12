/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Least delay for cancelling a negative walk mode

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and walk eigenvalues, pp. 37–39. Vadhan uses the spectrum to analyze walk
convergence. This clock is chosen independently to cancel one specified eigenmode, not to sample
an entire stationary law.
-/

@[expose] public section
namespace MathlibExt.Probability.LeastDelayModeCancellation
open Finset
variable {I : Type*} [Fintype I]

/-- **Expected score after a deterministic number of steps.** Repeatedly average the
score against the outgoing transition row. For a stochastic table this is the expected
terminal score, starting at the specified state.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and walk eigenvalues, pp. 37–39. Vadhan applies walk transitions and
their eigenvalues. We use the score evolution before independently drawing an observation time.
-/
noncomputable def evolve (P : I → I → ℝ) (f : I → ℝ) : ℕ → I → ℝ
  | 0,i => f i
  | t+1,i => ∑ j,P i j*evolve P f t j

/-- **Fastest independent cancellation of an oscillatory score.** For a finite walk,
suppose one score is an eigenfunction with eigenvalue $r$ between minus one and zero,
including minus one but not zero. An independent finite clock multiplies the score by
its average of $r^t$. To make that multiplier zero costs at least $1/(1-r)$ expected
steps. Equality occurs precisely when the clock uses no time beyond one; stopping at one
with probability $1/(1-r)$ and at zero otherwise attains the bound. Only that single
mode is cancelled, not necessarily all nonstationary modes. The score formula is algebraic;
nonnegative stochastic rows are needed only for the walk interpretation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and walk eigenvalues, pp. 37–39. Vadhan bounds walk convergence
spectrally. The finite clock optimization and its exact equality support are proved for a chosen
negative mode. -/
theorem fastest {H : Type*} [Fintype H] (P : I → I → ℝ) (f : I → ℝ) (r : ℝ)
    (lo : -1 ≤ r) (hi : r < 0) (eig : ∀ i, (∑ j, P i j * f j) = r * f i)
    (p : H → ℝ) (t : H → ℕ) (nn : ∀ h, 0 ≤ p h) (norm : ∑ h, p h = 1) :
    let scale := ∑ h,p h*r^(t h); let delay := ∑ h,p h*(t h:ℝ); let u := 1/(1-r)
    (∀ i,(∑ h,p h*evolve P f (t h) i)=scale*f i) ∧
      (scale=0 → u ≤ delay ∧ (delay=u ↔ ∀ h,0 < p h → t h ≤ 1)) ∧
      (0 < u ∧ u < 1 ∧ (1-u)+u*r=0) := by
  intro scale delay u
  have steps k i : evolve P f k i=r^k*f i := by
    induction k generalizing i with
    | zero => simp [evolve]
    | succ k ih =>
      simp only [evolve,ih]; simp_rw [mul_left_comm (P _ _) (r^k) _,← mul_sum,eig]
      rw [pow_succ]; ring
  have denom : 0 < 1-r := by linarith
  have pu : 0 < u := one_div_pos.mpr denom
  have id : u*(1-r)=1 := div_mul_cancel₀ _ denom.ne'
  let gap := fun n : ℕ ↦ (n:ℝ)*(1-r)-(1-r^n)
  have small (n : ℕ) : 0 ≤ gap n ∧ (gap n=0 ↔ n ≤ 1) := by
    rcases n with _|n; · norm_num [gap]
    rcases n with _|n; · norm_num [gap]
    have mag : |r^(n+2)| ≤ 1 := by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨lo,by linarith⟩)
    have l := (abs_le.mp mag).1; have g : 0 < gap (n+2) := by
      dsimp [gap]; push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)) (neg_nonneg.mpr hi.le)]
    exact ⟨g.le,by simp [g.ne']⟩
  refine ⟨?_,?_,pu,(div_lt_one denom).mpr (by linarith),by linarith only [id]⟩
  · intro i; simp_rw [steps,← mul_assoc,← sum_mul]; rfl
  · intro zero; have dif : (∑ h,p h*gap (t h))=delay*(1-r)-1 := by
      have pt h : p h*gap (t h)=(p h*(t h:ℝ))*(1-r)-p h+p h*r^(t h) := by dsimp [gap]; ring
      simp_rw [pt,sum_add_distrib,sum_sub_distrib,← sum_mul,norm]
      change delay*(1-r)-1+scale=_; rw [zero,add_zero]
    have non h : 0 ≤ p h*gap (t h) := mul_nonneg (nn h) (small _).1
    have le := sum_nonneg (s := univ) (fun h _ ↦ non h)
    refine ⟨(div_le_iff₀ denom).mpr (by linarith),⟨?_,?_⟩⟩
    · intro eq h pos; rw [eq,id,sub_self] at dif
      have z := (sum_eq_zero_iff_of_nonneg (fun h _ ↦ non h)).mp dif h (mem_univ _)
      exact (small _).2.mp ((mul_eq_zero.mp z).resolve_left pos.ne')
    · intro supp; have z h : p h*gap (t h)=0 := by
        by_cases e : p h=0; · simp [e]
        rw [(small _).2.mpr (supp _ (lt_of_le_of_ne (nn h) (Ne.symm e))),mul_zero]
      simp_rw [z,sum_const_zero] at dif; exact (eq_div_iff denom.ne').mpr (by linarith)

end MathlibExt.Probability.LeastDelayModeCancellation
