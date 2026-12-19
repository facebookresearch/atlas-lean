/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# First overflow at a named address

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static hashing, pp. 66–67. Vadhan defines pairwise
independent hashing and discusses static collisions. Full independence is assumed for the
successive keys here; the named overflow law is proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.FirstOverflowAddressFlux
open Finset
variable {B : Type*} [Fintype B] [DecidableEq B]

/-- **Safe mass at a finite occupancy boundary.** Give each address an integer
capacity and draw $n$ fresh independent addresses. This is the total mass of words whose
per-address counts never exceed their limits. A negative capacity makes survival impossible.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static hashing, pp. 66–67. Vadhan discusses finite hash
tables and collisions. The capacities and iid successive placements are the setting considered
here. -/
noncomputable def safe (p : B → ℝ) (c : B → ℤ) (n : ℕ) := ∑ x : Fin n → B,
  if ∀ j,(#{i | x i=j}:ℤ) ≤ c j then ∏ i,p (x i) else 0

/-- **First overflow is the weighted backward capacity difference.** Give the
buckets any nonnegative integer capacities and use an iid address law. At the next key,
a named address overflows for the first time precisely on safe prefixes saturated there.
Its mass is its address probability times the difference of safe masses with and without
one unit of its capacity. The masses over all addresses add to the entire loss of
survival from $n$ to $n+1$. A zero-capacity address is included by comparing to capacity
minus one, not by truncating at zero. Raising a capacity by one admits exactly the
prefixes at that new boundary.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static hashing, pp. 66–67. Vadhan defines pairwise
independent hashing and discusses a collision in a dictionary. The named first-overflow
identities under independent placement are proved here. -/
theorem flux (p : B → ℝ) (c : B → ℤ) (n : ℕ) (norm : ∑ j, p j = 1) :
    let lower := fun (a : B) (d : B → ℤ) j ↦ d j-if j=a then 1 else 0
    let edge := fun (a : B) (d : B → ℤ) ↦ ∑ x : Fin n → B,
      if (∀ j,(#{i | x i=j}:ℤ) ≤ d j) ∧ (#{i | x i=a}:ℤ)=d a then ∏ i,p (x i) else 0
    (∀ a d,safe p d n-safe p (lower a d) n=edge a d) ∧
      safe p c n-safe p c (n+1)=∑ a,p a*edge a c ∧
      (∀ a,safe p (fun j ↦ c j+if j=a then 1 else 0) n-safe p c n=
        edge a (fun j ↦ c j+if j=a then 1 else 0)) := by
  classical
  intro lower edge
  have fit (a : B) (d : B → ℤ) (x : Fin n → B) :
      (∀ j,(#{i | x i=j}:ℤ) ≤ lower a d j) ↔
      (∀ j,(#{i | x i=j}:ℤ) ≤ d j) ∧ (#{i | x i=a}:ℤ) ≠ d a := by
    dsimp [lower]; constructor
    · intro h; refine ⟨?_,?_⟩
      · intro j; have := h j; split_ifs at this <;> omega
      · have := h a; simp only [ite_true] at this; omega
    · rintro ⟨ok,ne⟩ j; by_cases eq : j=a
      · subst j; simp; have := ok a; omega
      · simpa [eq] using ok j
  have diff a d : safe p d n-safe p (lower a d) n=edge a d := by
    dsimp only [safe,edge]; rw [← sum_sub_distrib]; apply sum_congr rfl; intro x _
    let ok := ∀ j,(#{i | x i=j}:ℤ) ≤ d j
    let full := (#{i | x i=a}:ℤ)=d a
    have repl : (if ∀ j,(#{i | x i=j}:ℤ) ≤ lower a d j then ∏ i,p (x i) else 0)=
        (if ok ∧ ¬full then ∏ i,p (x i) else 0) := if_congr (fit a d x) rfl rfl
    change (if ok then _ else 0)-_=if ok ∧ full then _ else 0
    rw [repl]; by_cases o : ok <;> by_cases f : full <;> simp [o,f]
  have next : safe p c (n+1)=∑ a,p a*safe p (lower a c) n := by
    dsimp only [safe]; rw [← Equiv.sum_comp (Fin.consEquiv (fun _ ↦ B)),Fintype.sum_prod_type]
    apply sum_congr rfl; intro a _; rw [mul_sum]; apply sum_congr rfl; intro x _
    have cnt j : (#{i | Fin.cons a x i=j}:ℤ)=(#{i | x i=j}:ℤ)+(if j=a then 1 else 0) := by
      simp only [card_filter,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
      by_cases h : a=j
      · subst j; simp [add_comm]
      · simp [h,Ne.symm h]
    have same : (∀ j,(#{i | Fin.cons a x i=j}:ℤ) ≤ c j) ↔ ∀ j,(#{i | x i=j}:ℤ) ≤ lower a c j := by
      simp_rw [cnt]; dsimp only [lower]; simp_rw [le_sub_iff_add_le]
    simp only [Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,mul_ite,mul_zero]
    exact if_congr same rfl rfl
  refine ⟨diff,?_,?_⟩
  · rw [next]; simp_rw [← diff,mul_sub,sum_sub_distrib,← sum_mul,norm,one_mul]
  · intro a; rw [← diff]; congr 2; funext j; dsimp [lower]; split_ifs <;> ring

end MathlibExt.Combinatorics.FirstOverflowAddressFlux
