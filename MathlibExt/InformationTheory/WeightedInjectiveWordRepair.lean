/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Minimum-price repairs to injective words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, words and Hamming substitutions, pp. 132–134. Vadhan models finite words and coordinate
substitutions. The injective-output requirement and minimum-price representative criterion are
proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.WeightedInjectiveWordRepair
open Finset
variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq A]

/-- **Saved coordinate prices.** When repairing a finite word, the total cost of
changes is its total price minus the sum of prices on unchanged coordinates.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, words and Hamming substitutions, pp. 132–134. Vadhan measures substitutions by changed
positions. Here each unchanged position saves its own price. -/
def saved (x y : I → A) (w : I → ℕ) := ∑ i,if y i=x i then w i else 0

/-- **Injective repairs with maximal savings.** Assume at least as many alphabet
symbols as coordinates and strictly positive prices. Choose one heaviest occurrence
of each used symbol. An injective word can retain all of them, filling the other
positions with distinct unused symbols. The maximal saving is the sum of their prices.
An injective word attains it exactly when it retains a maximal-price occurrence in
every used-symbol class. Ties within a class need not be decided in advance.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, words and Hamming substitutions, pp. 132–134. Vadhan defines finite words and Hamming
disagreement. The constrained repair optimum and its equality criterion are proved here. -/
theorem repair (x : I → A) (w : I → ℕ) (pos : ∀ i, 0 < w i)
    (room : Fintype.card I ≤ Fintype.card A) :
    let C := univ.image x
    ∃ pick : C → I,(∀ a,x (pick a)=a ∧ ∀ i,x i=a → w i≤w (pick a)) ∧
      (∃ y : I ↪ A,∀ a,y (pick a)=a) ∧
      ∀ y : I ↪ A,saved x y w≤∑ a,w (pick a) ∧
        (saved x y w=(∑ a,w (pick a)) ↔ ∀ a : C,∃ i,x i=a ∧ y i=a ∧ w i=w (pick a)) := by
  classical
  intro C; let f := fun i ↦ (⟨x i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩ : C)
  have rep (a : C) : ∃ i,f i=a ∧ ∀ j,f j=a → w j≤w i := by
    obtain ⟨i,_,eq⟩ := mem_image.mp a.property
    let T := univ.filter (fun k ↦ f k=a)
    have hit : i ∈ T := mem_filter.mpr ⟨mem_univ _,Subtype.ext eq⟩
    obtain ⟨j,hj,best⟩ := exists_max_image T w ⟨i,hit⟩
    exact ⟨j,(mem_filter.mp hj).2,fun k h ↦ best k (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  choose r good using rep
  have eq a : x (r a)=a := congrArg Subtype.val (good a).1
  have inject : Function.Injective r := fun a b h ↦
    (good a).1.symm.trans ((congrArg f h).trans (good b).1)
  let K := univ.image r
  have count : K.card=C.card := by
    dsimp only [K]; rw [card_image_of_injective _ inject,card_univ]; simp
  have cap : Fintype.card (↥Kᶜ)≤Fintype.card (↥Cᶜ) := by
    simp only [Fintype.card_coe,card_compl,count]; omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le cap
  let y := fun i ↦ if hi : i ∈ K then x i else (e ⟨i,mem_compl.mpr hi⟩).val
  have keep i (hi : i ∈ K) : y i=x i := dite_eq_left hi
  have fresh i (hi : i ∉ K) : y i ∉ C := by
    dsimp only [y]; rw [dite_eq_right hi]; exact mem_compl.mp (e _).property
  have injy : Function.Injective y := by
    intro i j h; by_cases a : i ∈ K <;> by_cases b : j ∈ K
    · rw [keep i a,keep j b] at h; obtain ⟨s,_,rfl⟩ := mem_image.mp a
      obtain ⟨t,_,rfl⟩ := mem_image.mp b
      exact congrArg r (Subtype.ext ((eq s).symm.trans (h.trans (eq t))))
    · exact False.elim (fresh j b (h ▸ (keep i a ▸ (f i).property)))
    · exact False.elim (fresh i a (h.symm ▸ (keep j b ▸ (f j).property)))
    · dsimp only [y] at h; rw [dite_eq_right a,dite_eq_right b] at h
      exact congrArg Subtype.val (e.injective (Subtype.ext h))
  refine ⟨r,fun a ↦ ⟨eq a,fun i hi ↦ (good a).2 i (Subtype.ext hi)⟩,
    ⟨⟨y,injy⟩,fun a ↦ (keep _ (mem_image.mpr ⟨a,mem_univ _,rfl⟩)).trans (eq a)⟩,?_⟩
  intro g; let pay := fun i ↦ if g i=x i then w i else 0
  let cell := fun a : C ↦ ∑ i with f i=a,pay i
  have total : (∑ a,cell a)=saved x g w := by dsimp only [cell,saved,pay]; exact sum_fiberwise _ _ _
  have per a : cell a≤w (r a) ∧ (cell a=w (r a) ↔ ∃ i,x i=a ∧ g i=a ∧ w i=w (r a)) := by
    by_cases h : ∃ i,x i=a ∧ g i=a
    · obtain ⟨k,hk,gk⟩ := h; have fk : f k=a := Subtype.ext hk
      have value : cell a=w k := by
        dsimp only [cell]; rw [sum_eq_single k]; · simp [pay,gk,hk]
        · intro i hi ne; have xi := congrArg Subtype.val (mem_filter.mp hi).2
          have ng : g i≠x i := fun z ↦ ne (g.injective ((z.trans xi).trans gk.symm)); simp [pay,ng]
        · simp [fk]
      rw [value]; refine ⟨(good a).2 k fk,⟨fun h ↦ ⟨k,hk,gk,h⟩,?_⟩⟩
      rintro ⟨i,_,gi,wi⟩; rwa [g.injective (gk.trans gi.symm)]
    · have value : cell a=0 := by
        apply sum_eq_zero; intro i hi; have eq := congrArg Subtype.val (mem_filter.mp hi).2
        exact ite_eq_right (fun k ↦ h ⟨i,eq,k.trans eq⟩)
      rw [value]; exact ⟨Nat.zero_le _,iff_of_false (pos _).ne (fun ⟨i,xi,gi,_⟩ ↦ h ⟨i,xi,gi⟩)⟩
  rw [← total]; refine ⟨sum_le_sum (fun a _ ↦ (per a).1),?_⟩
  constructor
  · intro sum a; apply (per a).2.mp; by_contra h
    exact (sum_lt_sum (fun j _ ↦ (per j).1) ⟨a,mem_univ _,lt_of_le_of_ne (per a).1 h⟩).ne sum
  · intro h; exact sum_congr rfl (fun a _ ↦ (per a).2.mpr (h a))

end MathlibExt.InformationTheory.WeightedInjectiveWordRepair
