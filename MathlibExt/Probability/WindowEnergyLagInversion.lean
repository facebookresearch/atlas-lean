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
# Lag products from finite sampling windows

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, sampling an oracle, p. 24; §3.5.4, variance expansions, pp. 68–69. Vadhan analyzes
averages of sampled scores. The finite permutation-window readout and its inverse are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.WindowEnergyLagInversion
open Finset
variable {I : Type*} [Fintype I]

/-- **Consecutive-window total.** Start at the supplied state and follow a given
permutation. Sum the first $n$ scores, allowing a state to reappear on later turns.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, sampling an oracle, p. 24; §3.5.4, variance expansions, pp. 68–69. Vadhan estimates an
oracle mean from several scores. Consecutive permutation windows are the sampling design here. -/
def window (σ : Equiv.Perm I) (f : I → ℝ) : ℕ → I → ℝ
  | 0,_ => 0
  | k+1,i => f i+window σ f k (σ i)

/-- **Lag products from window energy.** Aggregate the squared total over every
starting point, with no division by the number of states. The first positive length
gives the zero-lag energy; the centered second difference at length $n+1$ gives twice
the lag-$n+1$ product. Consequently two scores have identical energy curves at all
lengths exactly when their lag-product curves coincide. No single-cycle hypothesis is
needed. For centered scores these are the unnormalized window variances and covariances.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, sampling an oracle, p. 24; §3.5.4, variance expansions, pp. 68–69. Vadhan expands the
variance of sampled averages. The finite-difference inversion for a deterministic permutation
schedule with uniform start is proved here. -/
theorem invert (σ : Equiv.Perm I) (f g : I → ℝ) :
    let E := fun (a : I → ℝ) n ↦ ∑ i,(window σ a n i)^2
    let C := fun (a : I → ℝ) n ↦ ∑ i,a i*a ((σ^[n]) i)
    E f 1=C f 0 ∧ (∀ n,E f (n+2)-2*E f (n+1)+E f n=2*C f (n+1)) ∧
      ((∀ n,E f n=E g n) ↔ ∀ n,C f n=C g n) := by
  intro E C
  have endStep (a : I → ℝ) n i : window σ a (n+1) i=window σ a n i+a ((σ^[n]) i) := by
    induction n generalizing i with
    | zero => simp [window]
    | succ n ih => change a i+window σ a (n+1) (σ i)=a i+window σ a n (σ i)+_
                   rw [ih,Function.iterate_succ_apply]; ring
  have one (a : I → ℝ) : E a 1=C a 0 := by simp [E,C,window,sq]
  have diff (a : I → ℝ) n : E a (n+2)-2*E a (n+1)+E a n=2*C a (n+1) := by
    have term i : (window σ a (n+2) i)^2-(window σ a (n+1) i)^2-(window σ a (n+1) (σ i))^2+
        (window σ a n (σ i))^2=2*(a i*a ((σ^[n+1]) i)) := by
      change (a i+window σ a (n+1) (σ i))^2-(a i+window σ a n (σ i))^2-
        (window σ a (n+1) (σ i))^2+(window σ a n (σ i))^2=_
      rw [endStep a n (σ i),Function.iterate_succ_apply]; ring
    have total := sum_congr (s₁ := univ) rfl (fun i _ ↦ term i)
    simp_rw [sum_add_distrib,sum_sub_distrib,← mul_sum] at total
    rw [Equiv.sum_comp σ (fun i ↦ (window σ a (n+1) i)^2),
      Equiv.sum_comp σ (fun i ↦ (window σ a n i)^2)] at total
    dsimp only [E,C]; linarith
  refine ⟨one f,diff f,⟨?_,?_⟩⟩
  · intro equal n; cases n with
    | zero => rw [← one,← one,equal]
    | succ k => have u := diff f k; simp_rw [equal] at u; linarith [diff g k]
  · intro equal n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => simp [E,window]
      | succ k => cases k with
        | zero => rw [one,one,equal]
        | succ j =>
          have u := diff f j; rw [ih j (by omega),ih (j+1) (by omega),equal] at u
          linarith [diff g j]

end MathlibExt.Probability.WindowEnergyLagInversion
