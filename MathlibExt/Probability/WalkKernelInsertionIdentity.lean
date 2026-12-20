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
# Occupancy-sensitive perturbations of finite walks

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §2.4.2, p. 36 (the random-walk matrix and the step π ↦ πM); §6.1.1,
Definition 6.2, p. 169. Vadhan defines transition rows and statistical distance. The signed
finite-horizon insertion identity and local oscillation bound are derived here. -/

@[expose] public section
namespace MathlibExt.Probability.WalkKernelInsertionIdentity
open Finset
variable {I : Type*} [Fintype I]

/-- **Transport a payoff backwards.** The current state has a row of weights on finite
successor states. Compute the next payoff's weighted value under that row. Nonnegative
unit rows give the usual expected value.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §2.4.2, p. 36 (the random-walk matrix and the step π ↦ πM); §6.1.1,
Definition 6.2, p. 169. Vadhan represents walk evolution by matrix multiplication. This action is on
test payoffs rather than initial laws. -/
noncomputable def act (P : I → I → ℝ) (g : I → ℝ) (i : I) := ∑ j,P i j*g j

/-- **Horizon value.** Apply the transition for the number of steps remaining, allowing a
different kernel at each stage. The zero-step value is the specified terminal payoff. The
index starts at zero on the final transition.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §2.4.2, p. 36 (the random-walk matrix and the step π ↦ πM); §6.1.1,
Definition 6.2, p. 169. The source iterates the walk matrix. This notation uses a finite
time-dependent sequence of row tables. -/
noncomputable def val (P : ℕ → I → I → ℝ) (g : I → ℝ) : ℕ → I → ℝ
  | 0 => g
  | n+1 => act (P n) (val P g n)

/-- **Accumulated local changes.** Charge an arbitrary state- and stage-dependent cost
at each step and propagate the remaining charges by the new transition rows. In probability
terms this weights a cost only by paths actually reaching its state.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §2.4.2, p. 36 (the random-walk matrix and the step π ↦ πM); §6.1.1,
Definition 6.2, p. 169. Vadhan discusses sums of walk probabilities. This recursion represents the
prefix weights used by the perturbation formula. -/
noncomputable def charge (Q : ℕ → I → I → ℝ) (d : ℕ → I → ℝ) : ℕ → I → ℝ
  | 0,_ => 0
  | n+1,i => d n i+act (Q n) (charge Q d n) i

/-- **Exact signed changes and a centered error budget.** For finite state spaces and
matched row masses, replacing the old sequence of kernels by a nonnegative new sequence
changes a terminal payoff by the accumulated row differences against the old continuations.
Any row-specific constant may be subtracted from each continuation before charging its
absolute change. Thus the bound uses where the new walk travels and how much the old payoff
varies there, not just a worst change over every state. The probability interpretation uses
unit stochastic rows; the algebraic identity needs only equal row totals.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §2.4.2, p. 36 (the random-walk matrix and the step π ↦ πM); §6.1.1,
Definition 6.2, p. 169. The book describes finite walks and event distances. The signed insertion
formula and its on-path centered bound are derived here. -/
theorem compare (P Q : ℕ → I → I → ℝ) (g : I → ℝ) (c : ℕ → I → ℝ)
    (mass : ∀ n i, (∑ j, Q n i j) = ∑ j, P n i j) (nonneg : ∀ n i j, 0 ≤ Q n i j)
    (n : ℕ) (i : I) :
    let d := fun k s ↦ ∑ j,(Q k s j-P k s j)*(val P g k j-c k s)
    let b := fun k s ↦ ∑ j,|Q k s j-P k s j| * |val P g k j-c k s|
    val Q g n i-val P g n i=charge Q d n i ∧ |val Q g n i-val P g n i| ≤ charge Q b n i := by
  intro d b
  have row k s : d k s = act (Q k) (val P g k) s - act (P k) (val P g k) s := by
    dsimp [d,act]; simp_rw [mul_sub,sub_mul,sum_sub_distrib,← sum_mul,mass]; ring
  have small k s : |d k s| ≤ b k s := by
    simpa only [d,b,abs_mul] using
      (abs_sum_le_sum_abs (fun j ↦ (Q k s j-P k s j)*(val P g k j-c k s)) univ)
  have id (k : ℕ) (s : I) : val Q g k s-val P g k s=charge Q d k s := by
    induction k generalizing s with
    | zero => simp [val,charge]
    | succ k ih =>
      have e : act (Q k) (charge Q d k) s = act (Q k) (val Q g k) s - act (Q k) (val P g k) s := by
        unfold act; simp_rw [← ih,mul_sub,sum_sub_distrib]
      rw [charge,row,e]; change _ - _ = _; simp only [val]; ring
  refine ⟨id n i,?_⟩; rw [id]
  induction n generalizing i with
  | zero => simp [charge]
  | succ n ih =>
    simp only [charge]; apply (abs_add_le ..).trans; apply add_le_add (small n i)
    unfold act; apply (abs_sum_le_sum_abs ..).trans; apply sum_le_sum; intro j _
    rw [abs_mul,abs_of_nonneg (nonneg n i j)]; exact mul_le_mul_of_nonneg_left (ih j) (nonneg n i j)

end MathlibExt.Probability.WalkKernelInsertionIdentity
