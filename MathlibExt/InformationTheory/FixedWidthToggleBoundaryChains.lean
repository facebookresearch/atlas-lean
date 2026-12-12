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
# Fixed-width interval corrections with site prices

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, received words and coordinate disagreements, pp. 132–134. Vadhan measures relative
disagreement at coordinates. The fixed-width toggle model, chain test and priced optimum are
proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.FixedWidthToggleBoundaryChains
open Finset

/-- **Boundary syndrome of fixed-width toggles on one residue chain.** Along
boundary sites spaced one toggle width apart, the start at link $j$ toggles its two ends.
There are $n$ links and $n+1$ boundary sites; before the first and beyond the last link
the count is zero. Repeated operations at one link count with their parity.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, received words and coordinate disagreements, pp. 132–134. Vadhan compares word coordinates
by relative Hamming distance. This fixed-width boundary model is defined here. -/
def boundary (n : ℕ) (s : ℕ → ℕ) (i : ℕ) :=
  ((if i=0 then 0 else s (i-1))+(if i < n then s i else 0))%2

/-- **Prefix boundary parity gives the unique cheapest reduced script.** For each
residue chain of allowed fixed-width starts prescribe its length, nonnegative link prices
and desired binary boundary bits. The pattern is attainable exactly when every chain has
even total syndrome. In every realizing script the parity at a link is the parity of the
boundary prefix ending there. Taking those parities as the script attains the minimum; every
other realization costs exactly that minimum plus the price of all its redundant pairs.
Zero prices allow additional ties at the minimum.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, received words and coordinate disagreements, pp. 132–134. Vadhan studies coordinate errors.
The fixed-width operation, chain feasibility and exact excess-price identity are proved here. -/
theorem correct {I : Type*} [Fintype I] (n : I → ℕ) (b w : I → ℕ → ℕ)
    (bit : ∀ a i, i ≤ n a → b a i < 2) :
    let r := fun a i ↦ (∑ j ∈ range (i+1),b a j)%2
    let fit := fun s : I → ℕ → ℕ ↦ ∀ a i,i ≤ n a → boundary (n a) (s a) i=b a i
    let cost := fun s : I → ℕ → ℕ ↦ ∑ a,∑ i ∈ range (n a),w a i*s a i
    let even := ∀ a,(∑ i ∈ range (n a+1),b a i)%2=0
    ((∃ s,fit s) ↔ even) ∧ (even → fit r) ∧ (∀ s,fit s →
      (∀ a i,i < n a → s a i%2=r a i) ∧ cost s=cost r+2*(∑ a,∑ i ∈ range (n a),w a i*(s a i/2))) ∧
      (even → IsLeast {v : ℕ | ∃ s,fit s ∧ cost s=v} (cost r)) := by
  intro r fit cost even
  have recur a i : r a (i+1)=(r a i+b a (i+1))%2 := by
    dsimp [r]; rw [sum_range_succ _ (i+1),Nat.add_mod]; omega
  have initial a : r a 0=b a 0 := by simp [r,Nat.mod_eq_of_lt (bit a 0 (Nat.zero_le _))]
  have force (s : I → ℕ → ℕ) (ok : fit s) a i (lt : i < n a) : s a i%2=r a i := by
    induction i with
    | zero => have h := ok a 0 lt.le; simpa [boundary,lt,initial] using h
    | succ i ih =>
      have h := ok a (i+1) lt.le; simp [boundary,lt] at h; rw [recur,← ih (by omega)]; omega
  have endAt (s : I → ℕ → ℕ) (ok : fit s) a : r a (n a)=0 := by
    cases e : n a with
    | zero => have h := ok a 0 (by omega); simpa [boundary,e,initial] using h.symm
    | succ i => have h := ok a (i+1) (by omega); simp [boundary,e] at h
                rw [recur,← force s ok a i (by omega)]; omega
  have reduced (ok : even) : fit r := by
    intro a i le; have endR : r a (n a)=0 := ok a
    have cap := bit a i le; cases i with
    | zero =>
      by_cases e : 0 < n a
      · simp [boundary,e,initial,Nat.mod_eq_of_lt cap]
      · have z : n a=0 := by omega
        rw [z,initial] at endR; simp [boundary,z,endR]
    | succ i =>
      have succR := recur a i; have p : r a i < 2 := Nat.mod_lt _ (by decide)
      by_cases lt : i+1 < n a
      · simp only [boundary,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,ite_eq_left lt]; omega
      · have eq : i+1=n a := by omega
        rw [← eq] at endR; simp [boundary,lt]; omega
  have price (s : I → ℕ → ℕ) (ok : fit s) :
      cost s=cost r+2*(∑ a,∑ i ∈ range (n a),w a i*(s a i/2)) := by
    dsimp [cost]; simp only [mul_sum,← sum_add_distrib]; apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro i hi; have e := force s ok a i (mem_range.mp hi)
    have z : s a i=r a i+2*(s a i/2) := by omega
    linear_combination (w a i)*z
  refine ⟨⟨fun ⟨s,ok⟩ a ↦ endAt s ok a,fun e ↦ ⟨r,reduced e⟩⟩,reduced,
    fun s ok ↦ ⟨force s ok,price s ok⟩,?_⟩
  intro e; refine ⟨⟨r,reduced e,rfl⟩,?_⟩; rintro v ⟨s,h,rfl⟩; have E := price s h; omega

end MathlibExt.InformationTheory.FixedWidthToggleBoundaryChains
