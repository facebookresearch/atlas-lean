/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-!
# Even-multiplicity repair after priced erasures

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, coordinate errors and received words, pp. 132–134. Vadhan measures substitutions at
individual word sites. The all-symbol parity constraint and exact weighted repair criterion are
proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.EvenInventoryErasureRepair
open Finset
variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq A]

/-- **Residual inventory after erasing a mask.** For each alphabet letter count
its occurrences outside the editable sites. Order is not discarded from the word itself;
only its histogram is needed to decide whether the mask can be filled.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, coordinate errors and received words, pp. 132–134. Vadhan studies coordinatewise errors in
words. The residual inventory is used here. -/
def leftCount [DecidableEq I] (x : I → A) (S : Finset I) (a : A) :=
  (univ.filter (fun i ↦ i∉S ∧ x i=a)).card

/-- **Exact priced-mask criterion for even symbol multiplicities.** Over a finite
nonempty alphabet, writable sites can be filled to make every letter count even exactly
when their number equals the number of odd residual counts plus a nonnegative even number.
Thus a budget permits repair exactly when it buys some mask with this numerical property.
A fill may keep original letters at editable sites: when charging only changed sites, one
can always choose that smaller mask. An empty set of positions is allowed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, coordinate errors and received words, pp. 132–134. Vadhan uses errors at word sites. The
even-count completion and budget equivalence are proved here. -/
theorem repair [DecidableEq I] [Nonempty A] (x : I → A) (price : I → ℕ) :
    let count := fun (S : Finset I) (f : S → A) a ↦ ∑ i,(if f i=a then 1 else 0 : ℕ)
    let works := fun (S : Finset I) ↦ ∃ f : S → A,∀ a,Even (leftCount x S a+count S f a)
    let odds := fun S ↦ ∑ a,leftCount x S a%2
    (∀ S,works S ↔ ∃ t,S.card=odds S+2*t) ∧
      ∀ b,(∃ S,works S ∧ (∑ i ∈ S,price i) ≤ b) ↔
        ∃ S t,S.card=odds S+2*t ∧ (∑ i ∈ S,price i) ≤ b := by
  classical
  intro count works odds
  have total (S : Finset I) (f : S → A) : (∑ a,count S f a)=S.card := by
    dsimp [count]; rw [sum_comm]; simp
  have realize (S : Finset I) (c : A → ℕ) (size : (∑ a,c a)=S.card) :
      ∃ f : S → A,∀ a,count S f a=c a := by
    let e : (Σ a,Fin (c a)) ≃ S := Fintype.equivOfCardEq (by simpa using size)
    refine ⟨fun i ↦ (e.symm i).1,?_⟩; intro a
    change (∑ i : S,(if (e.symm i).1=a then 1 else 0 : ℕ))=c a
    rw [← e.sum_comp (fun i ↦ if (e.symm i).1=a then (1:ℕ) else 0)]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_sigma]
    rw [sum_eq_single a]
    · simp
    · intro j _ ne; simp [ne]
    · simp
  have spec S : works S ↔ ∃ t,S.card=odds S+2*t := by
    constructor
    · rintro ⟨f,good⟩; refine ⟨∑ a,count S f a/2,?_⟩
      have cell a : count S f a=leftCount x S a%2+2*(count S f a/2) := by
        obtain ⟨k,h⟩ := good a; omega
      rw [← total S f]; conv_lhs => arg 2; ext a; rw [cell a]
      simp only [odds,sum_add_distrib,mul_sum]
    · rintro ⟨t,h⟩; let z : A := Classical.arbitrary A
      let c := fun a ↦ leftCount x S a%2+if a=z then 2*t else 0
      have mass : (∑ a,c a)=S.card := by simpa [c,odds,sum_add_distrib] using h.symm
      obtain ⟨f,eq⟩ := realize S c mass; refine ⟨f,?_⟩; intro a; rw [eq]; dsimp [c]
      by_cases same : a=z
      · rw [ite_eq_left same]; exact ⟨leftCount x S a/2+leftCount x S a%2+t,by omega⟩
      · rw [ite_eq_right same,add_zero]; exact ⟨leftCount x S a/2+leftCount x S a%2,by omega⟩
  refine ⟨spec,?_⟩; intro b; constructor
  · rintro ⟨S,ok,le⟩; obtain ⟨t,h⟩ := (spec S).mp ok; exact ⟨S,t,h,le⟩
  · rintro ⟨S,t,h,le⟩; exact ⟨S,(spec S).mpr ⟨t,h⟩,le⟩

end MathlibExt.InformationTheory.EvenInventoryErasureRepair
