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
# Stopping-policy loss on finite walks

Sources: T. S. Ferguson, *Optimal Stopping and Applications*, Chapter 2 (Finite horizon problems),
opening section, equation (1) and the paragraph after it (not read; unverified), for the
finite-horizon backward-induction value and the optimality of stopping when stopping is at least as
good as continuing. Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §2.4.2, p. 36, for the random-walk transition matrix. The exact
on-policy slack decomposition is derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.WalkStoppingPolicySlack
open Finset
variable {I : Type*} [Fintype I]

/-- **Value of stopping or continuing.** At zero remaining steps collect the terminal
reward. With $n+1$ steps left, choose the larger of the immediate reward and the $P$-weighted
sum of the $n$-step value over the next state. Stage numbers count down, so payoffs may depend
on the time.

Source: T. S. Ferguson, *Optimal Stopping and Applications*, Chapter 2 (Finite horizon problems),
opening section, equation (1) and the paragraph after it (not read; unverified), defines this
backward-induction value for finite-horizon stopping problems; here the conditional expectation
of the next-stage value is replaced by its $P$-weighted sum over the next state. -/
noncomputable def value (P : I → I → ℝ) (g : ℕ → I → ℝ) : ℕ → I → ℝ
  | 0,i => g 0 i
  | n+1,i => max (g (n+1) i) (∑ j,P i j*value P g n j)

/-- **Policy payoff and accumulated slack.** A Boolean decision names stop or continue
at each stage and state. The first component evaluates the chosen policy. The second charges
the difference between the value `value P g (n + 1) i` and the chosen one-step action evaluated
with the continuation `value P g n`, then propagates future charges only on continuing paths.
A stopped path pays no later slack.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and row evolution, pp. 35–36. The book evolves finite row laws. The pair
of recursions for payoff and loss before stopping is local. -/
noncomputable def assess (P : I → I → ℝ) (g : ℕ → I → ℝ) (s : ℕ → I → Bool) : ℕ → I → ℝ × ℝ
  | 0,i => (g 0 i,0)
  | n+1,i => if s (n+1) i then (g (n+1) i,value P g (n+1) i-g (n+1) i) else
    (∑ j,P i j*(assess P g s n j).1,
      value P g (n+1) i-(∑ j,P i j*value P g n j)+(∑ j,P i j*(assess P g s n j).2))

/-- **Exact loss and simultaneous optimality.** For finite states with a nonnegative
transition table, the policy's payoff shortfall at every initial state and horizon equals
its accumulated nonnegative slack. Thus a policy attains the bound exactly when this charge
is zero. Some state- and time-dependent stopping rule attains the value with zero slack at
every horizon and state. Stochastic unit rows are needed for the probability
reading, but nonnegativity alone suffices for the recursion and optimality identities.

Source: T. S. Ferguson, *Optimal Stopping and Applications*, Chapter 2 (Finite horizon problems),
opening section, equation (1) and the paragraph after it (not read; unverified), for the optimality
of the backward-induction value and of stopping when stopping is at least as good as continuing. The
exact slack formula for an arbitrary policy is derived here. -/
theorem certify (P : I → I → ℝ) (hp : ∀ i j, 0 ≤ P i j) (g : ℕ → I → ℝ) :
    (∀ s n i, value P g n i-(assess P g s n i).1=(assess P g s n i).2 ∧ 0 ≤ (assess P g s n i).2) ∧
      ∃ s, ∀ n i, (assess P g s n i).1=value P g n i ∧ (assess P g s n i).2=0 := by
  have gap (s : ℕ → I → Bool) (n : ℕ) (i : I) :
      value P g n i-(assess P g s n i).1=(assess P g s n i).2 ∧ 0 ≤ (assess P g s n i).2 := by
    induction n generalizing i with
    | zero => simp [value,assess]
    | succ n ih =>
      by_cases h : s (n+1) i=true
      · simp only [assess,h,ite_true,value]; exact ⟨trivial,sub_nonneg.mpr (le_max_left ..)⟩
      · have eq : (∑ j,P i j*(assess P g s n j).2) = (∑ j,P i j*value P g n j)-
            ∑ j,P i j*(assess P g s n j).1 := by
          simp_rw [← (ih _).1,mul_sub,sum_sub_distrib]
        have pos := sum_nonneg (s := univ) fun j _ ↦ mul_nonneg (hp i j) (ih j).2
        simp only [assess,Bool.eq_false_of_not_eq_true h,Bool.false_eq_true,ite_false]
        refine ⟨by linarith,?_⟩
        exact add_nonneg (sub_nonneg.mpr (le_max_right ..)) pos
  refine ⟨gap,?_⟩
  classical
  let rule : ℕ → I → Bool := fun n i ↦ decide ((∑ j,P i j*value P g (n-1) j) ≤ g n i)
  refine ⟨rule,?_⟩; intro n i
  have win (k : ℕ) (a : I) : (assess P g rule k a).1=value P g k a := by
    induction k generalizing a with
    | zero => rfl
    | succ k ih =>
      by_cases h : (∑ j,P a j*value P g k j) ≤ g (k+1) a
      · simp [assess,rule,value,h]
      · simp [assess,rule,value,h,ih,max_eq_right (le_of_not_ge h)]
  exact ⟨win n i,by have h := (gap rule n i).1; rw [win,sub_self] at h; exact h.symm⟩

end MathlibExt.Probability.WalkStoppingPolicySlack
