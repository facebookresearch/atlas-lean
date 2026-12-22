/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-!
# Integer certificates for priced burst repair

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, symbol substitutions and word distance, pp. 132–134. Vadhan defines word distance by
disagreeing positions. The menu of priced interval repairs and the exact integer dual certificate
are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.PricedBurstRepairDuality
open Finset

/-- **Repair up to an error index.** Each available burst $e$ covers the half-open
interval from its first index $l_e$ to its end $r_e$. A selected menu covers a prefix when
every error in that prefix belongs to at least one selected burst.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, symbol substitutions and word distance, pp. 132–134. Vadhan indexes erroneous word
coordinates. The priced interval menu is defined here. -/
def covers {E : Type*} (l r : E → ℕ) (A : Finset E) (k : ℕ) :=
  ∀ i < k,∃ e ∈ A,l e ≤ i ∧ i < r e

/-- **Sharp integral charge certificate for priced burst repairs.** Number the
required error sites consecutively in their order. Every allowable burst covers an interval
of these indices, possibly empty. Assume nonnegative integer prices and that the full menu
covers all required errors. Some covering subfamily and some nonnegative integer charges on
the individual sites have equal total price and charge. Every allowed burst costs at least
its contained charge, hence no other cover is cheaper and no feasible certificate is larger.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, symbol substitutions and word distance, pp. 132–134. Vadhan counts symbol substitutions.
The priced interval repair model and integer optimality certificate are proved here. -/
theorem dual {E : Type*} (M : Finset E) (n : ℕ) (l r : E → ℕ) (c : E → ℤ)
    (bounds : ∀ e ∈ M, l e ≤ r e ∧ r e ≤ n) (pos : ∀ e ∈ M, 0 ≤ c e) (full : covers l r M n) :
    let price := fun A : Finset E ↦ ∑ e ∈ A,c e
    let ok := fun z : ℕ → ℤ ↦ (∀ i,0≤z i) ∧ ∀ e ∈ M,(∑ i ∈ Ico (l e) (r e),z i)≤c e
    ∃ A⊆M,∃ z, covers l r A n ∧ ok z ∧ price A=(∑ i ∈ range n,z i) ∧
      (∀ B⊆M,covers l r B n → price A≤price B) ∧ ∀ y,ok y → (∑ i ∈ range n,y i)≤price A := by
  classical
  intro price ok
  let menu := fun k ↦ M.powerset.filter (fun A ↦ covers l r A (min k n))
  have mem k A : A∈menu k ↔ A⊆M ∧ covers l r A (min k n) := by simp [menu]
  have avail k : (menu k).Nonempty :=
    ⟨M,(mem _ _).mpr ⟨Subset.rfl,fun i hi ↦ full i (hi.trans_le (min_le_right ..))⟩⟩
  let plan := fun k ↦ (exists_min_image (menu k) price (avail k)).choose
  let F := fun k ↦ price (plan k)
  have opt k := (exists_min_image (menu k) price (avail k)).choose_spec
  have fits k : plan k⊆M ∧ covers l r (plan k) (min k n) := (mem _ _).mp (opt k).1
  have best k A (sub : A⊆M) (cov : covers l r A (min k n)) : F k≤price A :=
    (opt k).2 A ((mem _ _).mpr ⟨sub,cov⟩)
  have mono : Monotone F := by
    intro i j le
    exact best i _ (fits j).1 (fun t ht ↦ (fits j).2 t (ht.trans_le (min_le_min_right n le)))
  have f0 : F 0=0 := by
    apply le_antisymm
    · have e := best 0 ∅ (empty_subset _) (by simp [covers]); simpa [price] using e
    · exact sum_nonneg (fun e he ↦ pos e ((fits 0).1 he))
  let z := fun i ↦ F (i+1)-F i
  have valid : ok z := by
    refine ⟨fun i ↦ sub_nonneg.mpr (mono (Nat.le_succ _)),?_⟩; intro e he
    obtain ⟨lr,rn⟩ := bounds e he; dsimp [z]; rw [sum_Ico_sub _ lr]
    have sub : insert e (plan (l e)) ⊆ M := insert_subset he (fits _).1
    have cov : covers l r (insert e (plan (l e))) (min (r e) n) := by
      intro i hi; by_cases lt : i < l e
      · obtain ⟨b,hb,inside⟩ := (fits (l e)).2 i (lt_min lt (hi.trans_le (min_le_right ..)))
        exact ⟨b,mem_insert_of_mem hb,inside⟩
      · exact ⟨e,mem_insert_self ..,by omega,hi.trans_le (min_le_left ..)⟩
    have le := best _ _ sub cov; have bound : price (insert e (plan (l e))) ≤ c e+F (l e) := by
      by_cases hit : e∈plan (l e)
      · rw [insert_eq_of_mem hit]; linarith only [pos e he]
      · exact le_of_eq (sum_insert hit)
    linarith only [le,bound]
  have attain : F n=∑ i ∈ range n,z i := by dsimp [z]; rw [sum_range_sub,f0,sub_zero]
  have cov : covers l r (plan n) n := by simpa only [min_self] using (fits n).2
  refine ⟨plan n,(fits n).1,z,cov,valid,attain,fun B sub b ↦ best n B sub (by simpa using b),?_⟩
  intro y yy; let A := plan n
  have cell i (hi : i∈range n) : y i≤∑ e ∈ A,if l e ≤ i ∧ i < r e then y i else 0 := by
    obtain ⟨e,he,hit⟩ := cov i (mem_range.mp hi)
    apply le_trans _ (single_le_sum (s := A)
      (f := fun e ↦ if l e ≤ i ∧ i < r e then y i else 0) _ he)
    · simp [hit]
    · intro j _; split_ifs <;> simp [yy.1]
  apply (sum_le_sum (fun i hi ↦ cell i hi)).trans; rw [sum_comm]; apply sum_le_sum; intro e he
  have rn := (bounds e ((fits n).1 he)).2
  have region : (range n).filter (fun i ↦ l e ≤ i ∧ i < r e)=Ico (l e) (r e) := by
    ext i; simp; omega
  rw [← sum_filter,region]; exact yy.2 e ((fits n).1 he)

end MathlibExt.InformationTheory.PricedBurstRepairDuality
