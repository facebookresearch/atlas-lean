/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Realizability of aggregate bucket capacity curves

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary hash tables, pp. 66–67. Vadhan discusses collisions and storage in finite hash
tables. The common-capacity readout, inverse multiplicities and realization are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.OccupancyCapacityCurveRealization
open Finset

/-- **Aggregate retained load at common capacity.** Each bucket contributes its
load truncated at the same integer cap. The readout counts keys, not occupied buckets.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary hash tables, pp. 66–67. Vadhan considers bucket addresses and static storage.
This counterfactual common-cap readout is defined here. -/
def retained {I : Type*} [Fintype I] (w : I → ℕ) (k : ℕ) := ∑ i,min (w i) k

/-- **Exact realizability of bounded-load capacity curves.** Specify $B$ labeled
buckets and loads at most $K$. A proposed curve from zero to capacity $K$ occurs exactly
when it starts at zero and has integer increments between zero and $B$, nonincreasing
with capacity. More precisely, the count of buckets above $j$ is the increment at $j$.
Thus the curve gives the number at each positive load by adjacent differences, using
zero as the tail beyond $K$; the number of empty buckets is $B$ minus the first tail.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary hash tables, pp. 66–67. Vadhan discusses collisions and finite storage for
hashing. The capped-load characterization and realizing bucket inventory are proved here. -/
theorem realize (B K : ℕ) (r : ℕ → ℕ) :
    (∃ w : Fin B → ℕ,(∀ i,w i≤K) ∧ ∀ j≤K,retained w j=r j) ↔
    r 0=0 ∧ (∀ j<K,r j≤r (j+1) ∧ r (j+1)-r j≤B) ∧
      (∀ j k,j≤k → k<K → r (k+1)-r k≤r (j+1)-r j) := by
  classical
  let d := fun j ↦ r (j+1)-r j
  have step (w : Fin B → ℕ) j : retained w (j+1)=retained w j+#{i | j<w i} := by
    dsimp only [retained]; rw [card_filter,← sum_add_distrib]; apply sum_congr rfl; intro i _
    split_ifs <;> omega
  constructor
  · rintro ⟨w,_,curve⟩; have zero := curve 0 (by omega); simp [retained] at zero
    have slope j (hj : j<K) : r (j+1)-r j=#{i | j<w i} := by
      rw [← curve j (by omega),← curve (j+1) (by omega),step]; omega
    refine ⟨zero.symm,?_,?_⟩
    · intro j hj; have sj := step w j; rw [curve _ (by omega),curve _ (by omega)] at sj
      exact ⟨by omega,(slope j hj).trans_le (by
        simpa using card_le_univ (univ.filter (fun i : Fin B ↦ j<w i)))⟩
    · intro j k le hk; rw [slope k hk,slope j (by omega)]; apply card_le_card
      intro i hi; exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt le (mem_filter.mp hi).2⟩
  · rintro ⟨zero,inc,mono⟩; let w := fun i : Fin B ↦ #((range K).filter (fun j ↦ i.val<d j))
    have tail i j (hj : j<K) : j<w i ↔ i.val<d j := by
      constructor
      · intro gt; by_contra! small
        have sub : (range K).filter (fun x ↦ i.val<d x) ⊆ range j := by
          intro x hx; have h := (mem_filter.mp hx); apply mem_range.mpr; by_contra! le
          have dm := mono j x le (mem_range.mp h.1); change d x≤d j at dm; omega
        have b := card_le_card sub; rw [card_range] at b; change w i≤j at b; omega
      · intro hit; have sub : range (j+1) ⊆ (range K).filter (fun x ↦ i.val<d x) := by
          intro x hx; have le : x≤j := by have := mem_range.mp hx; omega
          have q := mono x j le hj; change d j≤d x at q
          exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
        have b := card_le_card sub; rw [card_range] at b; exact b
    have count j (hj : j<K) : #{i : Fin B | j<w i}=d j := by
      have cap := (inc j hj).2; change d j≤B at cap
      let f : Fin (d j) ↪ Fin B := Fin.castLEEmb cap
      have eq : univ.filter (fun i : Fin B ↦ j<w i)=univ.map f := by
        ext i; constructor
        · intro hi; exact mem_map.mpr ⟨⟨i.val,(tail i j hj).mp (mem_filter.mp hi).2⟩,mem_univ _,rfl⟩
        · intro hi; obtain ⟨z,_,rfl⟩ := mem_map.mp hi
          exact mem_filter.mpr ⟨mem_univ _,(tail _ _ hj).mpr z.isLt⟩
      rw [eq,card_map,card_univ,Fintype.card_fin]
    refine ⟨w,fun i ↦ (card_filter_le ..).trans_eq (card_range _),?_⟩; intro j hj
    induction j with
    | zero => simpa [retained] using zero.symm
    | succ j ih =>
      rw [step,count j (by omega),ih (by omega)]; dsimp [d]; have := (inc j (by omega)).1; omega

end MathlibExt.Combinatorics.OccupancyCapacityCurveRealization
