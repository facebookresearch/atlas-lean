/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-! # Identifying two Hamming prototypes from a decision table -/

@[expose] public section
namespace ProtoChoice
open Finset

/-- **Hamming distance counts coordinates at which the words disagree.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean functions on bit inputs, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies Boolean inputs.
This prototype distance is local. Defined here. -/
def distance {I : Type*} [Fintype I] (x a : I → Bool) : Int :=
  ∑ i,if x i=a i then 0 else 1

/-- **An input receives a positive verdict only if the first prototype is strictly nearer.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean functions on bit inputs, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies the Boolean input
model. The tie convention is local. Defined here. -/
def accepts {I : Type*} [Fintype I] (a b x : I → Bool) := distance x a < distance x b

/-- **Directed verdict-changing edges identify exactly the ordered prototype disagreements.**
On finitely many coordinates, a coordinate can switch a negative verdict to positive by setting it
to a specified
bit precisely when the prototypes differ there and the first prototype has that bit.
Consequently all pairs inducing the same table have exactly the same differing bits,
in the same direction; the common bits on every other coordinate can vary freely.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean functions on bit inputs, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies cube coordinates. The
witnesses and the classification are local. Proved here. -/
theorem identify {I : Type*} [Fintype I] [DecidableEq I] (a b : I → Bool) :
    let edge := fun (f : (I → Bool) → Prop) i v => ∃ x,x i= !v ∧ ¬f x ∧ f (Function.update x i v)
    (∀ i v,edge (accepts a b) i v ↔ a i ≠ b i ∧ a i=v) ∧
      ∀ c d,(∀ x,accepts a b x ↔ accepts c d x) ↔
        ∀ i,(a i=b i ∧ c i=d i) ∨ (a i=c i ∧ b i=d i) := by
  classical
  intro edge
  let sign (x y w : Bool) : Int := (if w=y then 0 else 1)-(if w=x then 0 else 1)
  have diff (u v x : I → Bool) : distance x v-distance x u=∑ i,sign (u i) (v i) (x i) := by
    simp only [distance,sign,sum_sub_distrib]
  have detect (u v : I → Bool) i z : edge (accepts u v) i z ↔ u i ≠ v i ∧ u i=z := by
    let D := univ.filter (fun j => u j ≠ v j)
    let K := fun x : I → Bool => D.filter (fun j => x j=u j)
    have majority x : accepts u v x ↔ D.card<2*(K x).card := by
      have row j : sign (u j) (v j) (x j)=
          2*(if j ∈ K x then 1 else 0)-(if j ∈ D then 1 else 0) := by
        cases a' : u j <;> cases b' : v j <;> cases c' : x j <;> simp [sign,K,D,a',b',c']
      have eq := diff u v x; rw [sum_congr rfl (fun j _ => row j),sum_sub_distrib,←mul_sum,
        sum_boole,sum_boole] at eq; simp only [filter_mem_eq_inter,univ_inter] at eq
      dsimp only [accepts]; omega
    constructor
    · rintro ⟨x,_,bad,good⟩; rw [majority] at bad good
      have notSub : ¬K (Function.update x i z) ⊆ K x := fun sub => by
        have := card_le_card sub; omega
      by_contra fail; apply notSub; intro j m; obtain ⟨dj,ym⟩ := mem_filter.mp m
      by_cases eq : j=i
      · subst j; exact (fail ⟨(mem_filter.mp dj).2,by simpa using ym.symm⟩).elim
      · exact mem_filter.mpr ⟨dj,by simpa [Function.update_of_ne eq] using ym⟩
    · rintro ⟨ne,rfl⟩; have im : i ∈ D := mem_filter.mpr ⟨mem_univ _,ne⟩
      have len := card_pos.mpr (show D.Nonempty from ⟨i,im⟩)
      obtain ⟨T,sub,size⟩ := exists_subset_card_eq (s:=D.erase i) (n:=D.card/2)
        (by rw [card_erase_of_mem im]; omega)
      let x := fun j => if j ∈ T then u j else !u j
      have it : i ∉ T := fun m => notMem_erase _ _ (sub m)
      have old : K x=T := by
        ext j; by_cases m : j ∈ T
        · simp [K,x,m,mem_of_mem_erase (sub m)]
        · cases h : u j <;> simp [K,x,m]
      have new' : K (Function.update x i (u i))=insert i T := by
        ext j; by_cases eq : j=i
        · subst j; simp [K,im]
        · have e := Finset.ext_iff.mp old j; simpa [K,eq,Function.update_of_ne] using e
      refine ⟨x,by simp [x,it],?_,?_⟩
      · rw [majority,old,size]; omega
      · rw [majority,new',card_insert_of_notMem it,size]; omega
  refine ⟨detect a b,?_⟩; intro c d; constructor
  · intro agree i
    have same z : (a i ≠ b i ∧ a i=z) ↔ (c i ≠ d i ∧ c i=z) := by
      rw [←detect,←detect]; dsimp [edge]; simp_rw [agree]
    have l := same true; have r := same false
    cases ha : a i <;> cases hb : b i <;> cases hc : c i <;> cases hd : d i <;> simp_all
  · intro axes x; have eq : ∀ i,sign (a i) (b i) (x i)=sign (c i) (d i) (x i) := by
      intro i; rcases axes i with ⟨l,r⟩|⟨l,r⟩ <;> simp [sign,l,r]
    have e := (diff a b x).trans ((sum_congr rfl (fun i _ => eq i)).trans (diff c d x).symm)
    dsimp [accepts]; omega

end ProtoChoice
