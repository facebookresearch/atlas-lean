/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# First available sites in an ordered directory

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, finite dictionary membership, pp. 66–67. Vadhan models dictionary membership at hash
addresses. The ordered scan and its joint activation inversion are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.NextActiveScanEdgeMasses
open Finset

/-- **Whether the first active site at or beyond a start is the indicated site.**
Only starts at or before the indicated site are relevant. A strictly earlier active site
in that range blocks the hit. Failure to find any site is the leftover probability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, finite dictionary membership, pp. 66–67. Vadhan models dictionary membership. The ordered
active-site scan is defined here. -/
def hit (S : Finset ℕ) (a j : ℕ) : Bool := decide (a ≤ j ∧ j∈S ∧ ∀ k∈S, a ≤ k → j ≤ k)

/-- **Moving the start one position identifies consecutive active-site masses.**
Suppose a finite random scenario selects an active set in a linearly ordered directory.
Scanning from each site identifies the individual activation masses and precisely the
masses of ordered pairs that occur consecutively in the set. For sets of at most two sites,
a consecutive pair specifies an exact two-site outcome. The remaining singleton probabilities
are obtained by subtracting its incident pair masses from each activation probability. Two
uniform laws on triples of six sites nevertheless give identical first-hit tables.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, finite dictionary membership, pp. 66–67. Vadhan discusses finite membership tables. The
first-hit differences, recovery for small sets and hidden triple example are proved here. -/
theorem identify {I : Type*} [Fintype I] (w : I → ℝ) (S : I → Finset ℕ) :
    let F := fun a j ↦ ∑ i,if hit (S i) a j then w i else 0
    let V := fun j ↦ ∑ i,if j∈S i then w i else 0
    let E := fun a j ↦ ∑ i,if a∈S i ∧ hit (S i) (a+1) j then w i else 0
    (∀ j,F j j=V j) ∧ (∀ a j,a < j → F (a+1) j-F a j=E a j) ∧
      (∀ G : ℕ → ℕ → ℝ,(∀ a j,a ≤ j → G a j=F a j) ↔
        (∀ j,G j j=V j) ∧ ∀ a j,a < j → G (a+1) j-G a j=E a j) ∧
      ((∀ i,(S i).card ≤ 2) → ∀ a j,a < j → E a j=∑ i,if S i={a,j} then w i else 0) ∧
      ∃ P Q : Fin 4 → Finset ℕ,(∀ r,(P r).card=3 ∧ (Q r).card=3) ∧
        (∀ a j : Fin 6,(univ.filter (fun r ↦ hit (P r) a.val j.val)).card=
          (univ.filter (fun r ↦ hit (Q r) a.val j.val)).card) ∧
        (∃ r,P r={0,2,4}) ∧ ¬∃ r,Q r={0,2,4} := by
  classical
  intro F V E
  have diag j : F j j=V j := by dsimp [F,V,hit]; simp
  have step a j (lt : a < j) : F (a+1) j-F a j=E a j := by
    dsimp only [F,E]; rw [← sum_sub_distrib]; apply sum_congr rfl; intro i _
    have rule : hit (S i) a j=true ↔ hit (S i) (a+1) j=true ∧ a∉S i := by
      simp only [hit,decide_eq_true_eq]; constructor
      · rintro ⟨_,mem,h⟩; exact ⟨⟨by omega,mem,fun k mk le ↦ h k mk (by omega)⟩,
          fun ha ↦ (not_le.mpr lt) (h a ha le_rfl)⟩
      · rintro ⟨⟨_,mem,h⟩,na⟩; refine ⟨lt.le,mem,?_⟩; intro k mk le
        apply h k mk; by_contra! z; exact na ((by omega : k=a) ▸ mk)
    by_cases A : a∈S i <;> by_cases H : hit (S i) (a+1) j=true <;> simp [rule,A,H]
  refine ⟨diag,step,fun G ↦ ⟨?_,?_⟩,?_,?_⟩
  · intro h; exact ⟨fun j ↦ (h j j le_rfl).trans (diag j),fun a j lt ↦ by
      rw [h _ _ lt,h _ _ lt.le,step _ _ lt]⟩
  · rintro ⟨diagG,stepG⟩ a j le
    have down t (cap : t ≤ j) : G (j-t) j=F (j-t) j := by
      induction t with
      | zero => simpa using (diagG j).trans (diag j).symm
      | succ t ih => let u := j-(t+1); have lt : u < j := by dsimp [u]; omega
                     have idx : u+1=j-t := by dsimp [u]; omega
                     have p := stepG u j lt; have q := step u j lt; rw [idx] at p q
                     have z := ih (by omega); change G u j=F u j; linarith only [p,q,z]
    simpa [Nat.sub_sub_self le] using down (j-a) (Nat.sub_le ..)
  · intro small a j lt; apply sum_congr rfl; intro i _
    have rule : (a∈S i ∧ hit (S i) (a+1) j=true) ↔ S i={a,j} := by
      simp only [hit,decide_eq_true_eq]; constructor
      · rintro ⟨ma,_,mj,_⟩; symm; apply eq_of_subset_of_card_le
        · intro u hu; simp only [mem_insert,mem_singleton] at hu; rcases hu with rfl|rfl
          · exact ma
          · exact mj
        · rw [card_pair lt.ne]; exact small i
      · intro e; rw [e]; simp [lt,lt.ne]
    simp only [rule]
  · let P : Fin 4 → Finset ℕ := ![{0,2,4},{0,3,5},{1,2,5},{1,3,4}]
    let Q : Fin 4 → Finset ℕ := ![{0,2,5},{0,3,4},{1,2,4},{1,3,5}]
    exact ⟨P,Q,by decide,by decide,by decide,by decide⟩

end MathlibExt.Combinatorics.NextActiveScanEdgeMasses
