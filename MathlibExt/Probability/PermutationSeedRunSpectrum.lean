/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Failure spectra of permutation-seed repetitions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, tail inequalities and error reduction, pp. 22–23; §3.5.4, pp. 68–69. Vadhan compares
independent and pairwise independent repetitions. This exact accounting for deterministic
permutation orbits is derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.PermutationSeedRunSpectrum
open Finset
variable {S : Type*} [Fintype S]

/-- **Failure window.** From a given seed, test successive images under a fixed
permutation. A starting seed survives a horizon if every visited seed is bad. Horizon
zero visits no seeds and is always considered a failure window for counting purposes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, tail inequalities and error reduction, pp. 22–23; §3.5.4, pp. 68–69. Vadhan treats
repeated randomized trials. The dependent trials here follow one fixed permutation. -/
def bad (σ : Equiv.Perm S) (B : Finset S) : ℕ → S → Prop
  | 0,_ => True
  | n+1,i => i ∈ B ∧ bad σ B n (σ i)

open Classical in
/-- **Number of all-bad starts.** Count starting seeds giving no success in the specified
window. Dividing by the size of a nonempty uniform seed space gives failure probability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, tail inequalities and error reduction, pp. 22–23; §3.5.4, pp. 68–69. Vadhan analyzes
error reduction with independent or pairwise independent seeds. These counts instead describe a
deterministic orbit schedule. -/
noncomputable def count (σ : Equiv.Perm S) (B : Finset S) (n : ℕ) := #{i | bad σ B n i}

open Classical in
/-- **The second difference counts complete runs.** In a finite seed permutation, the
first decrement of the failure count counts good seeds followed by at least $n$ bad seeds.
Its next decrement counts good seeds followed by exactly $n$ bad seeds and then another
good seed. This also works for $n=0$ (consecutive good seeds), repeated cycles, and an orbit
that is entirely bad. The latter contributes a constant failure count but no run entrances.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, tail inequalities and error reduction, pp. 22–23; §3.5.4, pp. 68–69. The textbook bounds
failure for a different repetition schedule. This inverse counting identity for linked seeds is
derived here. -/
theorem spectrum (σ : Equiv.Perm S) (B : Finset S) (n : ℕ) :
    let X := fun k ↦ #{i | i ∉ B ∧ bad σ B k (σ i)}
    let E := #{i | i ∉ B ∧ bad σ B n (σ i) ∧ (σ^[n+1]) i ∉ B}
    count σ B n = count σ B (n+1)+X n ∧ X n=X (n+1)+E ∧
      count σ B n+count σ B (n+2) = 2*count σ B (n+1)+E := by
  classical
  intro X E
  have append (k : ℕ) (i : S) : bad σ B (k+1) i ↔ bad σ B k i ∧ (σ^[k]) i ∈ B := by
    induction k generalizing i with
    | zero => simp [bad]
    | succ k ih =>
      change (i ∈ B ∧ bad σ B (k+1) (σ i)) ↔ (i ∈ B ∧ bad σ B k (σ i)) ∧ _
      rw [ih,Function.iterate_succ_apply]; tauto
  have dec (k : ℕ) : count σ B k=count σ B (k+1)+X k := by
    have e : count σ B k = ∑ i, if bad σ B k (σ i) then 1 else 0 := by
      unfold count; rw [card_filter,Equiv.sum_comp σ (fun i ↦ if bad σ B k i then 1 else 0)]
    rw [e]; dsimp [X,count]; simp only [card_filter,← sum_add_distrib]; apply sum_congr rfl
    intro i _
    by_cases h : i ∈ B <;> by_cases p : bad σ B k (σ i) <;> simp [bad,h,p]
  have exactRun : X n=X (n+1)+E := by
    change (univ.filter _).card = (univ.filter _).card + (univ.filter _).card
    rw [card_filter,card_filter,card_filter,← sum_add_distrib]; apply sum_congr rfl; intro i _
    rw [append]; simp only [Function.iterate_succ_apply]
    by_cases a : i ∈ B <;> by_cases b : bad σ B n (σ i) <;> by_cases c : (σ^[n]) (σ i) ∈ B <;>
      simp [a,b,c]
  refine ⟨dec n,exactRun,?_⟩
  have u := dec n; have v := dec (n+1)
  change count σ B (n+1) = count σ B (n+2) + X (n+1) at v
  omega

end MathlibExt.Probability.PermutationSeedRunSpectrum
