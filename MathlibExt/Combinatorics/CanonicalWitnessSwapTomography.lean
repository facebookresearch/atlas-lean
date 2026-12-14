/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# First-witness sensitivity to adjacent priority swaps

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, first satisfied clauses in approximate counting, pp. 29–30. Vadhan uses a canonical first
satisfied clause. The adjacent-swap observations and their witness-set inverse are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.CanonicalWitnessSwapTomography
open Finset
variable {I : Type*} [Fintype I] [LinearOrder I]

/-- **Mass on which swapping two adjacent clause priorities changes the first witness.**
Put every label outside $S$ before the pair and put the rest after it. Both pair labels
must belong to $S$ and be different. A change then requires both witnesses and no earlier
witness. Each possible exact witness set has its own weight, including the empty one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, first satisfied clauses in approximate counting, pp. 29–30. Vadhan assigns a satisfying
input to its first satisfied clause. This priority-swap measurement is defined here. -/
def flip (w : Finset I → ℝ) (S : Finset I) (a b : I) := ∑ T ∈ S.powerset,
  if a∈T ∧ b∈T then w T else 0

/-- **All priority swaps isolate every multi-witness mass.** For finite ordered
clause labels, two laws of equal total mass have the same adjacent-swap readings precisely
when all their exact witness-set weights of size at least two agree. The measurements are
blind to both singleton and empty outcomes. If one also observes the labelled first-witness
distribution in the fixed label order, all the exact masses, including the empty one, agree.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, first satisfied clauses in approximate counting, pp. 29–30. Vadhan counts
clause-assignment occurrences using one canonical witness. The swap-only inverse and its
completion by one fixed order are proved here. -/
theorem recover (u v : Finset I → ℝ) (total : (∑ S, u S) = ∑ S, v S) :
    let same := ∀ S a b,a∈S → b∈S → a≠b → flip u S a b=flip v S a b
    let first := fun (w : Finset I → ℝ) a ↦ ∑ S,if a∈S ∧ (∀ j∈S,a ≤ j) then w S else 0
    (same ↔ ∀ S,2 ≤ S.card → u S=v S) ∧ (same → first u=first v → u=v) := by
  classical
  intro same first
  have iff' : same ↔ ∀ S,2 ≤ S.card → u S=v S := by
    constructor
    · intro obs S
      have bySize k : ∀ S : Finset I,S.card=k → 2 ≤ k → u S=v S := by
        induction k using Nat.strong_induction_on with
        | ind k ih =>
          intro S size many
          obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (show 1 < S.card by omega)
          have e := obs S a b ha hb ne; dsimp only [flip] at e
          let f := fun (w : Finset I → ℝ) T ↦ if a∈T ∧ b∈T then w T else 0
          have rest : (∑ T ∈ S.powerset.erase S,f u T)=∑ T ∈ S.powerset.erase S,f v T := by
            apply sum_congr rfl; intro T mem; obtain ⟨neq,inc⟩ := mem_erase.mp mem
            by_cases h : a∈T ∧ b∈T
            · have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp inc,neq⟩)
              have m := one_lt_card.mpr ⟨a,h.1,b,h.2,ne⟩; simp [f,h,ih _ (size ▸ lt) T rfl m]
            · simp [f,h]
          change S.powerset.sum (f u)=S.powerset.sum (f v) at e
          rw [← sum_erase_add _ _ (mem_powerset.mpr (Subset.rfl : S⊆S)),
            ← sum_erase_add _ (f v) (mem_powerset.mpr (Subset.rfl : S⊆S)),rest,add_right_inj] at e
          simpa [f,ha,hb] using e
      exact bySize _ S rfl
    · intro h S a b _ _ ne; apply sum_congr rfl; intro T _; by_cases yes : a∈T ∧ b∈T
      · rw [h T (one_lt_card.mpr ⟨a,yes.1,b,yes.2,ne⟩)]
      · simp [yes]
  refine ⟨iff',?_⟩; intro obs order
  have nonempty (S : Finset I) (ne : S.Nonempty) : u S=v S := by
    by_cases two : 2 ≤ S.card; · exact iff'.mp obs S two
    obtain ⟨a,ha⟩ := ne
    have sing : {a}=S := eq_of_subset_of_card_le (singleton_subset_iff.mpr ha) (by simp; omega)
    have e := congrFun order a; dsimp only [first] at e
    let f := fun (w : Finset I → ℝ) (T : Finset I) ↦ if a∈T ∧ (∀ j∈T,a ≤ j) then w T else 0
    have rest : (∑ T ∈ univ.erase S,f u T)=∑ T ∈ univ.erase S,f v T := by
      apply sum_congr rfl; intro T mem; by_cases win : a∈T ∧ (∀ j∈T,a ≤ j)
      · have t : 2 ≤ T.card := by
          by_contra! bad
          have hit : {a}=T :=
            eq_of_subset_of_card_le (singleton_subset_iff.mpr win.1) (by simp; omega)
          exact (mem_erase.mp mem).1 (hit.symm.trans sing)
        simp [f,win,iff'.mp obs T t]
      · simp [f,win]
    change univ.sum (f u)=univ.sum (f v) at e
    rw [← sum_erase_add _ (f u) (mem_univ S),← sum_erase_add _ (f v) (mem_univ S),
      rest,add_right_inj] at e
    rw [← sing] at e ⊢; simpa [f] using e
  funext S; by_cases ne : S.Nonempty; · exact nonempty S ne
  have e := total; rw [← sum_erase_add _ u (mem_univ S),← sum_erase_add _ v (mem_univ S)] at e
  have rest : (∑ T ∈ univ.erase S,u T)=∑ T ∈ univ.erase S,v T := by
    apply sum_congr rfl; intro T mem; apply nonempty; rw [nonempty_iff_ne_empty]
    exact fun eq ↦ (mem_erase.mp mem).1 (eq.trans (not_nonempty_iff_eq_empty.mp ne).symm)
  rwa [rest,add_right_inj] at e

end MathlibExt.Combinatorics.CanonicalWitnessSwapTomography
