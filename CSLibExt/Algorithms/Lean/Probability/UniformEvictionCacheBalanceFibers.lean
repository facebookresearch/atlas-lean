/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Reversible weights of a uniform-eviction cache -/

@[expose] public section
namespace EvictBalance
open Finset

/-- **The product weight of a resident set multiplies the request rates of its keys.**
Rates need not be normalized. Only subsets of the prescribed capacity are observed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random choices, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text gives finite random choices.
This candidate occupancy weight is local. Defined here. -/
def weight {I : Type*} (p : I → ℝ) (S : Finset I) := ∏ i ∈ S,p i

/-- **Neighboring full caches balance if exchanging their differing keys has equal mass flow.**
Given that a request misses, each resident is evicted with the same probability.
The common reciprocal capacity cancels from the two directions, as does the common
normalizing factor of the request rates. Hits give only self transitions.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random choices, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book provides finite probabilistic
paths. The cache exchange condition is local. Defined here. -/
def Balances {I : Type*} [DecidableEq I] (k : Nat) (p : I → ℝ) (w : Finset I → ℝ) :=
  ∀ H : Finset I,H.card=k → ∀ i ∉ H,∀ j ∉ H,w (insert i H)*p j=w (insert j H)*p i

/-- **Balanced cache occupancies have product weights and identify relative request rates.**
Capacity is $k+1$ and request rates are positive. All balances on that layer force a
common multiple of the product law. With at least one nonresident key, two positive
rate vectors balance the same nonzero layer exactly when they are proportional. Thus
normalizing both request laws to total one makes the rates identifiable. We impose no
condition on occupancy values outside the observed layer.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random choices, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies probabilistic
choices. The product law and inverse are local. Proved here. -/
theorem identify {I : Type*} [Fintype I] [DecidableEq I] (k : Nat) (room : k + 1 ≤ Fintype.card I)
    (p : I → ℝ) (pos : ∀ i, 0 < p i) (w : Finset I → ℝ) :
    (Balances k p w ↔ ∃ c : ℝ,∀ S : Finset I,S.card=k+1 → w S=c*weight p S) ∧
      (k+1 < Fintype.card I → (∃ S : Finset I,S.card=k+1 ∧ w S≠0) → Balances k p w →
        ∀ q : I → ℝ,(∀ i,0 < q i) → (Balances k q w ↔ ∃ a : ℝ,0 < a ∧ ∀ i,q i=a*p i)) := by
  classical
  have positive (S : Finset I) : 0 < weight p S := prod_pos (fun i _ => pos i)
  have classify : Balances k p w ↔ ∃ c : ℝ,∀ S : Finset I,S.card=k+1 → w S=c*weight p S := by
    constructor
    · intro bal
      obtain ⟨F,_,fc⟩ := exists_subset_card_eq (s:=(univ : Finset I))
        (by simpa only [card_univ] using room)
      let c := w F/weight p F
      have transport (n : Nat) (S : Finset I) (sc : S.card=k+1) (steps : (S \ F).card=n) :
          w S=c*weight p S := by
        induction n using Nat.strong_induction_on generalizing S with | ind n ih =>
          by_cases same : S=F
          · subst S; dsimp [c]; field_simp [(positive F).ne']
          · have l : ¬S ⊆ F := fun sub => same (eq_of_subset_of_card_le sub (by omega))
            have r : ¬F ⊆ S := fun sub => same (eq_of_subset_of_card_le sub (by omega)).symm
            obtain ⟨i,im⟩ := sdiff_nonempty.mpr l; obtain ⟨j,jm⟩ := sdiff_nonempty.mpr r
            obtain ⟨ins,notF⟩ := mem_sdiff.mp im; obtain ⟨inF,notS⟩ := mem_sdiff.mp jm
            let H := S.erase i; let U := insert j H
            have ci : i ∉ H := by simp [H]
            have cj : j ∉ H := fun m => notS (mem_of_mem_erase m)
            have sz : H.card=k := by simp [H,card_erase_of_mem ins,sc]
            have uc : U.card=k+1 := by rw [show U=insert j H from rfl,card_insert_of_notMem cj,sz]
            have smaller : U \ F=(S \ F).erase i := by
              ext t; by_cases eq : t=j
              · subst t; simp [inF]
              · simp [U,H,eq]; tauto
            have le : (U \ F).card < n := by rw [smaller,←steps]; exact card_erase_lt_of_mem im
            have eq := ih _ le U uc rfl; have edge := bal H sz i ci j cj
            have recover : insert i H=S := insert_erase ins
            rw [recover,eq] at edge; rw [←recover]; unfold weight at edge ⊢
            dsimp only [U] at edge; rw [prod_insert cj] at edge; rw [prod_insert ci]
            apply mul_right_cancel₀ (pos j).ne'; rw [recover]; linear_combination edge
      exact ⟨c,fun S sc => transport _ S sc rfl⟩
    · rintro ⟨c,form⟩ H sz i hi j hj
      rw [form _ (by rw [card_insert_of_notMem hi,sz]),form _ (by rw [card_insert_of_notMem hj,sz])]
      simp only [weight,prod_insert hi,prod_insert hj]; ring
  refine ⟨classify,?_⟩; rintro spare ⟨S,sc,nonzero⟩ bp q qp
  obtain ⟨c,fits⟩ := classify.1 bp
  have cn : c≠0 := fun e => nonzero (by rw [fits _ sc,e,zero_mul])
  obtain ⟨o,_⟩ := card_pos.mp (show 0 < (univ : Finset I).card by simp; omega)
  constructor
  · intro bq; refine ⟨q o/p o,div_pos (qp o) (pos o),?_⟩; intro i
    by_cases same : i=o
    · subst i; field_simp [(pos o).ne']
    · let U := (univ : Finset I) \ {i,o}
      have size : k ≤ U.card := by simp [U,card_sdiff_of_subset (subset_univ _),same]; omega
      obtain ⟨H,sub,sz⟩ := exists_subset_card_eq size
      have ni : i ∉ H := fun m => (mem_sdiff.mp (sub m)).2 (by simp)
      have no : o ∉ H := fun m => (mem_sdiff.mp (sub m)).2 (by simp)
      have eq := bq H sz i ni o no
      rw [fits _ (by rw [card_insert_of_notMem ni,sz]),
        fits _ (by rw [card_insert_of_notMem no,sz])] at eq
      simp only [weight,prod_insert ni,prod_insert no] at eq
      have posH := (positive H).ne'; change (∏ j ∈ H,p j)≠0 at posH
      have cancel : (c*(∏ j ∈ H,p j))*(p i*q o)=(c*(∏ j ∈ H,p j))*(p o*q i) := by
        linear_combination eq
      have ratio := mul_left_cancel₀ (mul_ne_zero cn posH) cancel
      field_simp [(pos o).ne']; linear_combination -ratio
  · rintro ⟨a,_,h⟩ H sz i hi j hj; rw [h,h]; linear_combination a*(bp H sz i hi j hj)

end EvictBalance
