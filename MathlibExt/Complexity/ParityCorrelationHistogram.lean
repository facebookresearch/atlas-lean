/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset

/-- **Exact histogram of a random truth table's correlation with a fixed parity.**
Among all equally likely sign tables on $n$ bits fix any Walsh parity. With $N=2^n$,
precisely $\binom Nk$ tables have Fourier coefficient $(2k-N)/N$, for each $0\le k\le N$.
These are all the atoms: each table has just one index in that range. The index counts the
inputs on which the table agrees with the parity, with true representing the positive sign.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.7, p. 35, which asks for the mean and variance of a fixed
Fourier coefficient of a uniformly random sign table. The full finite histogram, rather than
only these two moments, is determined here by counting agreement sets. -/
theorem parity_correlation_histogram {n : ℕ} (S : Finset (Fin n)) :
    let N : ℕ := 2 ^ n
    let c := fun (t : BoolCube n → Bool) => boolFourierCoeff n (fun x => cubeVal (t x)) S
    let z := fun (k : ℕ) => (2 * (k : ℝ) - N) / N
    (∀ k ≤ N, (univ.filter (fun t => c t = z k)).card = N.choose k) ∧
      ∀ t, ∃! k : ℕ, k ≤ N ∧ c t = z k := by
  classical
  intro N c z
  let p x := decide (cubeChi n S x=1)
  have val x : cubeVal (p x)=cubeChi n S x := by
    rcases cubeChi_eq_one_or_neg_one S x with h|h <;> norm_num [p,h]
  let A (t : BoolCube n → Bool) := univ.filter fun x => t x=p x
  let table (B : Finset (BoolCube n)) x := if x∈B then p x else !p x
  have inv B : A (table B)=B := by
    ext x; by_cases h : x∈B <;> simp [h,A,table]
  let e : (BoolCube n → Bool) ≃ Finset (BoolCube n) :=
    {toFun := A,invFun := table,right_inv := inv,left_inv := by
      intro t; funext x; dsimp only [table,A]; simp only [mem_filter,mem_univ,true_and]
      cases t x <;> cases p x <;> decide}
  have size : (univ : Finset (BoolCube n)).card=N := by simp [N]
  have np : (N:ℝ)≠0 := by dsimp [N]; positivity
  have inj : Function.Injective z := by
    intro k l eq; dsimp [z] at eq; apply Nat.cast_injective (R := ℝ)
    have h := (div_left_inj₀ np).mp eq; linarith
  have count t : c t=z (A t).card := by
    have h x : cubeVal (t x)*cubeChi n S x=(if t x=p x then (2:ℝ) else 0)-1 := by
      rw [← val]; cases t x <;> cases p x <;> norm_num
    dsimp only [c,z]; rw [boolFourierCoeff_eq_sum_div_two_pow]; simp_rw [h]
    rw [sum_sub_distrib, ← sum_filter,sum_const,sum_const,size]; dsimp only [A,N]
    push_cast; ring
  refine ⟨?_,?_⟩
  · intro k _
    rw [← size, ← card_powersetCard]; apply card_equiv e; intro t
    simp only [mem_filter,mem_univ,true_and,mem_powersetCard,subset_univ,count,inj.eq_iff]
    rfl
  · intro t; refine ⟨(A t).card,⟨(card_le_univ _).trans_eq (card_boolCube n),count t⟩,?_⟩
    intro k hk; exact inj (hk.2.symm.trans (count t))

end BooleanCube
