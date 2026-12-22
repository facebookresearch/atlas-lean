/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Information in a sequence of odd-batch majority reports

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, majority under independent repetitions, pp. 22–23; §6.1.2, mixtures of sources, pp.
173–174. Vadhan uses majority on independent repetitions and describes mixtures. The
reflection-imbalance inversion for a shared hidden batch bias is proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.OddVoteReflectionReadout
open Finset

/-- **Positive-majority probability for successive odd batch sizes.** At index $k$
there are $2k+1$ independent votes of bias $p$. Adding two votes changes a majority only
on the two central count events. The recursion adds the probability of turning a negative
vote outcome positive and subtracts that of turning a positive outcome negative.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, majority under independent repetitions, pp. 22–23; §6.1.2, mixtures of sources, pp.
173–174. Vadhan uses majority on repeated independent decisions. This odd-size pivotal recurrence
is used here. -/
noncomputable def vote (p : ℝ) : ℕ → ℝ
  | 0 => p
  | k+1 => vote p k+((2*k+1).choose k:ℝ)*p^k*(1-p)^(k+1)*p^2-
      ((2*k+1).choose (k+1):ℝ)*p^(k+1)*(1-p)^k*(1-p)^2

private theorem step (p : ℝ) (k : ℕ) : vote p (k+1)-vote p k=
    ((2*k+1).choose k:ℝ)*(2*p-1)*(p*(1-p))^(k+1) := by
  have sym : (2*k+1).choose (k+1)=(2*k+1).choose k := by
    rw [← Nat.choose_symm (show k ≤ 2*k+1 by omega),show 2*k+1-k=k+1 by omega]
  rw [vote,sym]; simp only [mul_pow,pow_succ]; ring

/-- **Odd majority readings identify only the imbalance in each reflected pair.**
Take a known grid of $n$ distinct biases above one half and at most one, their complements,
and the fair bias. In two mixtures of equal total mass, choose a bias once before a batch
and keep it fixed for all votes. Read just the probability of a positive majority at batch
sizes $1,3,\ldots,2n-1$. Equality of these $n$ readings holds exactly when the high-minus-low
mixture mass agrees separately on each pair, and this suffices for every larger odd batch.
No information separates the two equal portions of a pair from other symmetric mass.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, majority under independent repetitions, pp. 22–23; §6.1.2, mixtures of sources, pp.
173–174. Vadhan discusses majority amplification and finite mixtures. The reflection ambiguity
and finite inversion from majority-only readouts are proved here. -/
theorem identify (n : ℕ) (p : Fin n → ℝ) (hi : ∀ i, 1 / 2 < p i)
    (distinct : Function.Injective p) (h l H L : Fin n → ℝ) (f F : ℝ)
    (tot : f + (∑ i, (h i + l i)) = F + (∑ i, (H i + L i))) :
    let read := fun (x y : Fin n → ℝ) (z : ℝ) k ↦ z/2+∑ i,(x i*vote (p i) k+y i*vote (1-p i) k)
    ((∀ k < n,read h l f k=read H L F k) ↔ ∀ i,h i-l i=H i-L i) ∧
      ((∀ i,h i-l i=H i-L i) → ∀ k,read h l f k=read H L F k) := by
  classical
  intro read
  have refl (x : ℝ) k : vote (1-x) k=1-vote x k := by
    induction k with
    | zero => rfl
    | succ k ih => have u := step (1-x) k; have v := step x k; rw [ih] at u
                   have e : (1-x)*(1-(1-x))=x*(1-x) := by ring
                   rw [e] at u; linear_combination u+v
  let a := fun i ↦ (h i-l i)-(H i-L i)
  let z := fun i ↦ p i*(1-p i); let c := fun i ↦ a i*(2*p i-1)
  have calcR k : 2*(read h l f k-read H L F k)=∑ i,a i*(2*vote (p i) k-1) := by
    have e i : 2*((h i*vote (p i) k+l i*vote (1-p i) k)-(H i*vote (p i) k+L i*vote (1-p i) k))=
        a i*(2*vote (p i) k-1)+(h i+l i)-(H i+L i) := by rw [refl]; dsimp [a]; ring
    have sum := sum_congr (s₁ := (univ : Finset (Fin n))) rfl (fun i _ ↦ e i)
    simp only [← mul_sum,sum_sub_distrib,sum_add_distrib] at sum; dsimp only [read]
    simp only [sum_add_distrib] at tot ⊢; linear_combination sum+tot
  have back (eq : ∀ i,h i-l i=H i-L i) k : read h l f k=read H L F k := by
    have e := calcR k; have zero i : a i=0 := sub_eq_zero.mpr (eq i)
    simp only [zero,zero_mul,sum_const_zero] at e; linarith
  refine ⟨⟨?_,fun eq k _ ↦ back eq k⟩,back⟩; intro small
  have obs k (hk : k < n) : (∑ i,a i*(2*vote (p i) k-1))=0 := by
    rw [← calcR,small k hk,sub_self,mul_zero]
  have mom (k : Fin n) : (∑ i,c i*z i^k.val)=0 := by
    rcases hk : k.val with _|j
    · simpa only [hk,pow_zero,mul_one,c,vote] using obs 0 (by have l := k.isLt; omega)
    · have lt := k.isLt; have v := obs j (by omega); have w := obs (j+1) (by omega)
      have cell i : a i*(2*vote (p i) (j+1)-1)-a i*(2*vote (p i) j-1)=
          (2*((2*j+1).choose j:ℝ))*(c i*z i^(j+1)) := by
        dsimp [c,z]; linear_combination 2*a i*step (p i) j
      have sum := sum_congr (s₁ := (univ : Finset (Fin n))) rfl (fun i _ ↦ cell i)
      simp only [sum_sub_distrib,← mul_sum,w,v,sub_self] at sum
      have nz : (2*((2*j+1).choose j:ℝ))≠0 := by
        have positive := Nat.choose_pos (show j ≤ 2*j+1 by omega); positivity
      exact (mul_eq_zero.mp sum.symm).resolve_left nz
  have inj : Function.Injective z := by
    intro i j eq; apply distinct
    have e : (p i-p j)*(1-p i-p j)=0 := by dsimp [z] at eq; linear_combination eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (by linarith only [hi i,hi j]))
  have zero := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero inj mom
  intro i; have e := congrFun zero i; change a i*(2*p i-1)=0 at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (by linarith only [hi i]))

end MathlibExt.Probability.OddVoteReflectionReadout
