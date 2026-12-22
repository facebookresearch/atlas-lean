/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Many-parent common reports for oriented substitutions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, relative Hamming distance and decoding, pp. 132–134. Vadhan measures the fraction of
coordinates where words disagree. The directed channel, integer budgets and minimal incompatible
families are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.ForwardChannelListObstructions
open Finset

/-- **Integer substitution cost for one proposed common report.** Count coordinates
where the word and report differ. Directional restrictions on permissible symbol changes
are tested separately, so an impossible substitution cannot be paid for by a larger budget.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, relative Hamming distance and decoding, pp. 132–134. Vadhan measures the fraction of
coordinates where words disagree. This cost uses the unnormalized number of such coordinates. -/
def edits {I A : Type*} [Fintype I] [DecidableEq A] (w r : I → A) :=
  (univ.filter (fun k ↦ w k≠r k)).card

/-- **Local agreement and forced edits decide common reports for oriented channels.**
For finitely many sites and a nonempty family of parents, allow each symbol to stay or
move according to a relation with no two-way change between different symbols. Give each
parent a separate integer budget. A common report exists iff every site permits some
common symbol and each parent's number of sites where its own symbol is impossible fits
its budget. One report simultaneously attains all of these coordinatewise lower bounds.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, relative Hamming distance and decoding, pp. 132–134. Vadhan defines ordinary relative
Hamming distance. The many-parent oriented-channel criterion with integer budgets is proved here.
-/
theorem criterion {I A J : Type*} [Fintype I] [DecidableEq A] (R : A → A → Prop)
    (orient : ∀ a b, R a b → R b a → a = b) (w : J → I → A) (t : J → ℕ) :
    let ok := fun i a ↦ ∀ j,R (w j i) a
    let bad := fun j i ↦ ¬ok i (w j i)
    let need := fun j ↦ (univ.filter (fun i ↦ Classical.propDecidable (bad j i) |>.decide)).card
    (∃ r : I → A,(∀ i,ok i (r i)) ∧ ∀ j,edits (w j) r ≤ t j) ↔
      (∀ i,∃ a,ok i a) ∧ ∀ j,need j ≤ t j := by
  classical
  intro ok bad need
  have asSet j : need j=(univ.filter (fun i ↦ bad j i)).card := by simp [need]
  constructor
  · rintro ⟨r,compatible,cost⟩; refine ⟨fun i ↦ ⟨r i,compatible i⟩,?_⟩; intro j
    rw [asSet]; apply le_trans _ (cost j); apply card_le_card; intro i hi
    have no := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,fun eq ↦ no (eq ▸ compatible i)⟩
  · rintro ⟨feas,bound⟩
    let r := fun i ↦ if h : ∃ j,ok i (w j i) then w (Classical.choose h) i
      else Classical.choose (feas i)
    have compat i : ok i (r i) := by
      dsimp [r]; split_ifs with h
      · exact Classical.choose_spec h
      · exact Classical.choose_spec (feas i)
    have keep j i (can : ok i (w j i)) : r i=w j i := by
      have h : ∃ k,ok i (w k i) := ⟨j,can⟩; dsimp only [r]; rw [dite_eq_left h]
      exact orient _ _ (can _) ((Classical.choose_spec h) j)
    refine ⟨r,compat,?_⟩; intro j; apply le_trans _ (bound j); rw [asSet]
    apply card_le_card; intro i hi
    exact mem_filter.mpr ⟨mem_univ _,fun h ↦ (mem_filter.mp hi).2 (keep j i h).symm⟩

/-- **A ternary forward channel has minimally incompatible lists of arbitrarily large size.**
At budget $t$ use $t+2$ coordinates and the same number of parents. Each parent has a one
at its own site and zero elsewhere. A symbol may stay or advance by one modulo three.
The full list has no common report, yet deleting any one named parent gives a common report
at the very same per-parent budget.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, relative Hamming distance and decoding, pp. 132–134. Vadhan studies common received words
for bounded Hamming errors. This explicit forward-error obstruction is proved here. -/
theorem critical (t : ℕ) :
    let word := fun (i k : Fin (t+2)) ↦ if k=i then (1 : Fin 3) else 0
    let fits := fun (r : Fin (t+2) → Fin 3) i ↦
      (∀ k,r k=word i k ∨ r k=word i k+1) ∧ edits (word i) r ≤ t
    (¬∃ r,∀ i,fits r i) ∧ ∀ h,∃ r,∀ i,i≠h → fits r i := by
  classical
  intro word fits
  constructor
  · rintro ⟨r,all⟩; have ones k : r k=1 := by
      obtain ⟨j,ne⟩ := exists_ne k; have a := (all k).1 k; have b := (all j).1 k
      simp only [word,ite_eq_left rfl,ite_eq_right (Ne.symm ne),zero_add] at a b
      rcases a with a|a <;> rcases b with b|b <;> first | exact a | exact b | omega
    let i : Fin (t+2) := 0
    have id : univ.filter (fun k ↦ word i k≠r k)=univ.erase i := by ext k; simp [word,ones]
    have cost := (all i).2; dsimp only [edits] at cost
    rw [id,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin] at cost; omega
  · intro h; let r := fun k ↦ if k=h then (0 : Fin 3) else 1; use r; intro i ne
    constructor
    · intro k; dsimp [r,word]; split_ifs <;> simp_all
    · have id : univ.filter (fun k ↦ word i k≠r k)=(univ.erase h).erase i := by
        ext k; by_cases a : k=i <;> by_cases b : k=h <;> simp [r,word,a,b,ne,Ne.symm ne]
      dsimp [edits]; rw [id,card_erase_of_mem (mem_erase.mpr ⟨ne,mem_univ i⟩),
        card_erase_of_mem (mem_univ h),card_univ,Fintype.card_fin]; omega

end MathlibExt.InformationTheory.ForwardChannelListObstructions
