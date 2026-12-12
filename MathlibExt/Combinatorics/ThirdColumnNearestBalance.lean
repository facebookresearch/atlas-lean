/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Least edits to a proposed third bit column

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5, pairwise independence and random bits, pp. 62–65. Vadhan constructs pairwise-independent
random bits. The constrained nearest-column repair and its median interval are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.ThirdColumnNearestBalance
open Finset

/-- **Edit cost of a proposed column on a fixed uniform tape cell.** The old and
new sets record the tickets assigned one. Count flips in either direction; the other two
bit columns, which define the four cells, are not edited.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5, pairwise independence and random bits, pp. 62–65. Vadhan constructs pairwise-independent
binary outputs. The cell edit objective is defined here. -/
def flips {I : Type*} [DecidableEq I] (A B : Finset I) : ℤ := (A\B).card+(B\A).card

private theorem cell {I : Type*} [Fintype I] [DecidableEq I] (A : Finset I) (k : ℕ)
    (le : k ≤ Fintype.card I) :
    (∀ B : Finset I,B.card=k → |(k:ℤ)-A.card| ≤ flips A B) ∧
      ∃ B : Finset I,B.card=k ∧ flips A B=|(k:ℤ)-A.card| := by
  constructor
  · rintro B rfl; have x := card_sdiff_add_card_inter A B; have y := card_sdiff_add_card_inter B A
    rw [inter_comm B A] at y; dsimp [flips]; rw [abs_eq_max_neg,max_le_iff]; constructor <;> omega
  · by_cases h : k ≤ A.card
    · obtain ⟨B,sub,sz⟩ := exists_subset_card_eq h
      refine ⟨B,sz,?_⟩; dsimp [flips]
      rw [sdiff_eq_empty_iff_subset.mpr sub,card_sdiff_of_subset sub,sz]
      simp only [abs_eq_max_neg]; simp; omega
    · obtain ⟨B,sub,sz⟩ := exists_superset_card_eq (by omega : A.card ≤ k) le
      refine ⟨B,sz,?_⟩; dsimp [flips]
      rw [sdiff_eq_empty_iff_subset.mpr sub,card_sdiff_of_subset sub,sz]
      simp only [abs_eq_max_neg]; simp; omega

/-- **The least edits to a third balanced bit form a four-point median problem.**
Two fixed old bits split uniform tickets into four cells, each of size $m$, indexed in
binary order. A repaired bit must have $m$ ones across each row and each column. For any
candidate diagonal count $k$ from zero through $m$, the specified optimum is attainable
and lower-bounds all repairs at that count. Reflect the two off-diagonal old counts about
$m$. The sum of four distances is minimized at exactly the interval between the middle two
transformed counts, including ties.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5, pairwise independence and random bits, pp. 62–65. Vadhan constructs fair
pairwise-independent bits. The minimum-edit extension and its median interval are proved here. -/
theorem optimum (m : ℕ) (A : Fin 4 → Finset (Fin m)) :
    let fair := fun (B : Fin 4 → Finset (Fin m)) ↦ (B 0).card+(B 1).card=m ∧
      (B 2).card+(B 3).card=m ∧ (B 0).card+(B 2).card=m ∧ (B 1).card+(B 3).card=m
    let c : Fin 4 → ℤ := ![(A 0).card,(m:ℤ)-(A 1).card,(m:ℤ)-(A 2).card,(A 3).card]
    let loss := fun (k : ℕ) ↦ ∑ i,|(k:ℤ)-c i|
    let bill := fun B ↦ ∑ i,flips (A i) (B i)
    (∀ k,k ≤ m → (∃ B,fair B ∧ (B 0).card=k ∧ bill B=loss k) ∧
      ∀ B,fair B → (B 0).card=k → loss k ≤ bill B) ∧
      ∀ a b d e : ℤ,(List.ofFn c).Perm [a,b,d,e] → a ≤ b → b ≤ d → d ≤ e →
        ∀ k : ℕ,d+e-a-b ≤ loss k ∧ (loss k=d+e-a-b ↔ b ≤ k ∧ (k:ℤ) ≤ d) := by
  classical
  intro fair c loss bill; constructor
  · intro k le; let target : Fin 4 → ℕ := ![k,m-k,m-k,k]
    have bound i : target i ≤ Fintype.card (Fin m) := by
      fin_cases i <;> simp [target,le]
    have gap i : |(target i:ℤ)-(A i).card|=|(k:ℤ)-c i| := by
      fin_cases i <;> simp [target,c,Int.natCast_sub le,abs_eq_max_neg] <;> omega
    have cells i := cell (A i) (target i) (bound i)
    constructor
    · choose B sizes edits using fun i ↦ (cells i).2
      refine ⟨B,?_,by simpa [target] using sizes 0,?_⟩
      · dsimp only [fair]; simp_rw [sizes]; simp [target]; omega
      · dsimp only [bill,loss]; exact sum_congr rfl (fun i _ ↦ (edits i).trans (gap i))
    · rintro B ⟨v1,v2,v3,v4⟩ diag
      have sizes i : (B i).card=target i := by fin_cases i <;> simp [target] <;> omega
      apply sum_le_sum; intro i _; rw [← gap]; exact (cells i).1 (B i) (sizes i)
  · intro a b d e perm ab bd de k
    have eq := (perm.map (fun x : ℤ ↦ |(k:ℤ)-x|)).sum_eq
    have h : loss k=|(k:ℤ)-a|+|(k:ℤ)-b|+|(k:ℤ)-d|+|(k:ℤ)-e| := by
      simpa [loss,Fin.sum_univ_four,List.ofFn_succ,add_assoc] using eq
    rw [h]; simp only [abs_eq_max_neg,max_def]; split_ifs <;> omega

end MathlibExt.Combinatorics.ThirdColumnNearestBalance
