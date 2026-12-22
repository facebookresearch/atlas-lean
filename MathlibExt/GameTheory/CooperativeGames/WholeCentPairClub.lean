/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Coalition savings under whole-cent admission bills -/

@[expose] public section
namespace MathlibExt.GameTheory.WholeCentPairClub
open Finset

/-- **Excess charge when the members of a club buy pairs of admissions together.**
Each member needs one admission. A pack of two costs one cent and an unused admission
has no value. Under nonnegative whole-cent bills $b_i$, a coalition $S$ compares its
combined bill to the least number of packs covering its members. Its signed saving is
positive only if withdrawing together saves money. The empty coalition saves zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, compares individual
and joint allocations. The integer pack technology and bills are specified here. -/
def saving {I : Type*} (b : I → ℕ) (S : Finset I) : ℤ :=
  (∑ i ∈ S, (b i:ℤ)) - ((S.card + 1) / 2 : ℕ)

/-- **Balancing the club budget in cents leaves a sharp linear coalition saving.**
For any positive integer $k$ take $4k$ members and recover the total pack cost of $2k$
cents exactly. If $m$ members pay a positive bill, the greatest saving is $2k$ minus
the ceiling of $m/2$, attained when all those members leave together. The smallest
possible worst saving over balanced whole-cent bills is $k$. It occurs precisely when
at least $2k-1$ members pay. Both $2k$ payers and $2k-1$ payers are possible at that
minimum, so even a two-cent bill need not spoil optimality. All subsets of the finite
roster, not just adjacent or even-sized groups, may purchase separately.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, compares possible
agreement shares. The integer-budget obstruction and equality cases are derived here. -/
theorem charges (k : ℕ) (live : 0 < k) :
    let I := Fin (4 * k); let pay := fun (b : I → ℕ) => univ.filter (fun i => 0<b i)
    let balanced := fun (b : I → ℕ) => (∑ i, b i)=2 * k
    (∀ b, balanced b → let m := (pay b).card
      IsGreatest (Set.range (saving b)) (saving b (pay b)) ∧
        saving b (pay b)=(2 * k : ℕ) - (((m + 1) / 2 : ℕ):ℤ) ∧ (k:ℤ)≤saving b (pay b) ∧
        (saving b (pay b)=k ↔ 2 * k - 1≤m)) ∧
      ∀ m ∈ ({2 * k, 2 * k - 1} : Finset ℕ),∃ b : I → ℕ, balanced b ∧ (pay b).card=m := by
  classical
  intro I pay balanced; constructor
  · intro b total m; let P := pay b
    have yes i : i ∈ P ↔ 0<b i := by simp [P, pay]
    have no i (hi : i ∉ P) : b i=0 := by have z := mt (yes i).2 hi; omega
    have charge (S : Finset I) : (∑ i ∈ S ∩ P, b i)=∑ i ∈ S, b i := by
      apply sum_subset inter_subset_left; intro i hi out
      exact no i (fun pos => out (mem_inter.mpr ⟨hi, pos⟩))
    have full : (∑ i ∈ P, b i)=2 * k := by simpa [P] using (charge univ).trans total
    have cardbound (S : Finset I) (sub : S ⊆ P) : S.card≤∑ i ∈ S, b i := by
      rw [card_eq_sum_ones]
      exact sum_le_sum (s := S) (f := fun _ => 1) (fun i hi => (yes i).1 (sub hi))
    have maxAt (S : Finset I) : saving b S≤saving b P := by
      let T := S ∩ P; have sub : T ⊆ P := inter_subset_right
      have add := sum_sdiff sub (f := b); have sizes := card_sdiff_add_card_eq_card sub
      have ub := cardbound (P \ T) (sdiff_subset ..)
      have keep : T.card≤S.card := card_le_card inter_subset_left
      have z := charge S; change (∑ i ∈ T, b i)=_ at z
      dsimp [saving]; simp only [← Nat.cast_sum]
      omega
    have mx := cardbound P (Subset.rfl); change m≤_ at mx; rw [full] at mx
    have value : saving b P=(2 * k : ℕ) - (((m + 1) / 2 : ℕ):ℤ) := by
      dsimp [saving]; rw [← Nat.cast_sum, full]; change (↑(2 * k : ℕ):ℤ) - _=_; push_cast; rfl
    refine ⟨⟨⟨P, rfl⟩, ?_⟩, value, ?_, ?_⟩
    · rintro z ⟨S, rfl⟩; exact maxAt S
    · change (k:ℤ)≤saving b P; rw [value]; omega
    · change saving b P=_ ↔ _; rw [value]; omega
  · intro m hm; have card : (univ : Finset I).card=4 * k := by simp [I]
    simp only [mem_insert, mem_singleton] at hm
    have lo : 0<m := by rcases hm with e|e <;> omega
    have hi : m≤2 * k := by rcases hm with e|e <;> omega
    obtain ⟨S, _, sz⟩ := exists_subset_card_eq (s := (univ : Finset I)) (show m≤univ.card by omega)
    obtain ⟨i, inside⟩ := card_pos.mp (show 0<S.card by omega)
    let b := fun j => (if j ∈ S then 1 else 0) + (if j=i then 2 * k - m else 0)
    refine ⟨b, ?_, ?_⟩
    · dsimp [balanced, b]; rw [sum_add_distrib]; simp [sz]; omega
    · have eq : pay b=S := by
        ext j; simp only [pay, mem_filter, mem_univ, true_and]; dsimp [b]
        by_cases e : j=i
        · subst j; simp [inside]
        · by_cases mem : j ∈ S <;> simp [e, mem]
      rw [eq, sz]

end MathlibExt.GameTheory.WholeCentPairClub
