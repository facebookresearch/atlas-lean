/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-! # Keeping positional comparisons when a set of occurrences is gathered together -/

@[expose] public section
namespace GatherCut
open Finset

/-- **The side of a gathered block determines its canonical occurrence order.**
Positions of a finite word are named, even if they carry equal letters. Keep
positions in their original order within each of the three consecutive groups:
left outsiders, all tagged positions, and right outsiders. Natural ranks need
not start at zero or occupy consecutive numbers; only comparisons are read.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
word positions. This gather is local. Defined here. -/
def rank {n : Nat} (T : Finset (Fin n)) (side : Fin n → Bool) (i : Fin n) :=
  (if i ∈ T then 1 else if side i then 2 else 0)*n+i.val

/-- **Stable gathers attain the least price of losing the given pair reports.**
In a finite word the nonempty tagged set must become contiguous. Every one of
finitely many monitors names an originally increasing pair and has a nonnegative
integer price. Any feasible rival ordering admits a stable gather retaining all the
comparisons that the rival retained. Neither the order of the tags nor the
mutual order of all outsiders is prescribed to the rival.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies finite words. The exact erasure-budget equivalence is local. Proved here. -/
theorem localize {n : Nat} (T : Finset (Fin n)) (non : T.Nonempty) {J : Type*} [Fintype J]
    (s t : J → Fin n) (original : ∀ j, s j < t j) (fee : J → Nat) :
    let block := fun a : Fin n → Nat => ∀ i ∉ T, (∀ k ∈ T, a i < a k) ∨ ∀ k ∈ T, a k < a i
    let lost := fun a : Fin n → Nat => ∑ j, if a (s j) < a (t j) then 0 else fee j
    (∀ side, Function.Injective (rank T side) ∧ block (rank T side)) ∧
      (∀ a, block a → ∃ side, ∀ j, a (s j) < a (t j) → rank T side (s j) < rank T side (t j)) ∧
      ∀ B, (∃ a, Function.Injective a ∧ block a ∧ lost a ≤ B) ↔ ∃ side, lost (rank T side) ≤ B := by
  classical
  intro block lost
  have gen (w : Fin n → Bool) : Function.Injective (rank T w) ∧ block (rank T w) := by
    constructor
    · intro i j eq; apply Fin.ext; dsimp [rank] at eq; split_ifs at eq <;> omega
    · intro i im; cases e : w i
      · left; intro k km; dsimp [rank]; simp [im,km,e]; omega
      · right; intro k km; dsimp [rank]; simp [im,km,e]; omega
  have reduce a (ok : block a) : ∃ side,∀ j, a (s j)<a (t j) →
      rank T side (s j)<rank T side (t j) := by
    let w:=fun i => decide (∀ k ∈ T,a k<a i)
    have left i (im : i ∉ T) (no : w i=false) : ∀ k ∈ T,a i<a k := by
      rcases ok i im with before|after; · exact before
      exact False.elim (Bool.noConfusion ((show w i=true from decide_eq_true after).symm.trans no))
    have right i (yes : w i=true) : ∀ k ∈ T,a k<a i := of_decide_eq_true yes
    obtain ⟨mid,mm⟩:=non; refine ⟨w,?_⟩; intro j good
    let i:=s j; let k:=t j; have ord : i.val<k.val := original j
    change a i<a k at good; change rank T w i<rank T w k
    by_cases im : i ∈ T <;> by_cases km : k ∈ T <;> cases iw : w i <;> cases kw : w k <;>
      simp only [rank,im,km,iw,kw,ite_true,ite_false,Bool.false_eq_true] <;> first | omega | grind
  refine ⟨gen,reduce,?_⟩; intro B; constructor
  · rintro ⟨a,_,ok,c⟩; obtain ⟨w,h⟩:=reduce a ok; refine ⟨w,le_trans ?_ c⟩
    apply sum_le_sum; intro j _; have :=h j; split_ifs <;> grind
  · rintro ⟨w,c⟩; exact ⟨_,(gen w).1,(gen w).2,c⟩

/-- **Two boundary tags suffice to encode every nonnegative directed cut price.**
Start with a left marker, finitely many outsiders in increasing order, and a
right marker. Gather the two markers together while assigning each outsider
to a chosen side. For an increasing arc charge its order comparison. For a
decreasing arc charge the forward comparison of its ends and the comparisons
of its tail to the right marker and of the left marker to its head. Give each
of these reports the arc's nonnegative integer price and omit loops. The observation loss
then equals the cut price plus the fixed sum of decreasing-arc prices, for
every side assignment, including when both directions carry weight.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
word positions. The directed-cut realization is local. Proved here. -/
theorem encode {n : Nat} (fee : Fin n → Fin n → Nat) (w : Fin n → Bool) :
    let left := n
    let right := n+1
    let atSite := fun i : Fin n => if w i then n+2+i.val else i.val
    let failed := fun (x y : Nat) => if x<y then 0 else 1
    let mask := fun i j : Fin n => if i < j then failed (atSite i) (atSite j) else if j < i then
      failed (atSite j) (atSite i)+failed (atSite i) right+failed left (atSite j) else 0
    (∑ i, ∑ j, fee i j*mask i j) = (∑ i, ∑ j, if w i && !w j then fee i j else 0)+
      (∑ i, ∑ j, if j < i then fee i j else 0) := by
  intro left right atSite failed mask
  rw [←sum_add_distrib]; apply sum_congr rfl; intro i _; rw [←sum_add_distrib]
  apply sum_congr rfl; intro j _; rcases lt_trichotomy i j with ij|rfl|ji
  · have q : i.val < j.val := ij
    cases wi : w i <;> cases wj : w j <;>
      simp [mask,atSite,failed,ij,ij.not_gt,wi,wj] <;> omega
  · cases wi : w i <;> simp [mask]
  · have q : j.val < i.val := ji
    cases wi : w i <;> cases wj : w j <;>
      simp only [mask,atSite,failed,left,right,ji.not_gt,ji,wi,wj,ite_true,ite_false,
        Bool.false_eq_true,Bool.not_false,Bool.not_true,Bool.false_and,Bool.true_and] <;>
        split_ifs <;> omega

end GatherCut
