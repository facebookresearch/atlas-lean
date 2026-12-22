/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-! # Pivot shares identified by a partial network of two-key observations -/

@[expose] public section
namespace TicketPivot
open Finset

/-- **An observed pair reports the share of its first key among the two positive weights.**
Only the supplied edges are measured. No random-permutation counts are part of this inverse.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies finite random
choices. The pair-share observation is local. Defined here. -/
def Matches {I : Type*} (E : I → I → Prop) (a b : I → ℚ) :=
  ∀ i j,E i j → a i/(a i+a j)=b i/(b i+b j)

/-- **A pooled winner share is identified exactly when all occupied components agree on it.**
The comparison components may have unrelated positive scales. If each component has
the same fraction of requested weight, these scales cancel in the pooled reading.
Conversely double just one component to detect any imbalance. In the balance test
an empty component contributes zero on both sides. Connected adjacent observations
are the special case of one component on an ordered list of keys.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies finite random
computations. The partial-odds inverse is local. Proved here. -/
theorem identify {I K : Type*} [Finite K] [DecidableEq K] (E : I → I → Prop) (tag : I → K)
    (components : ∀ i j, Relation.EqvGen E i j ↔ tag i = tag j) (a : I → ℚ) (pa : ∀ i, 0 < a i)
    (T U : Finset I) (present : T.Nonempty) (sub : U ⊆ T) :
    let mass := fun (b : I → ℚ) (V : Finset I) => ∑ i ∈ V,b i
    let part := fun (V : Finset I) k => V.filter (fun i => tag i=k)
    mass a U/mass a T ≤ 1 ∧ (∀ b : I → ℚ,(∀ i,0<b i) → (Matches E a b ↔
      ∃ c : K → ℚ,(∀ k,0<c k) ∧ ∀ i,b i=c (tag i)*a i)) ∧
      ((∀ b : I → ℚ,(∀ i,0<b i) → Matches E a b → mass b U/mass b T=mass a U/mass a T) ↔
        ∀ k,mass a (part U k)*mass a T=mass a (part T k)*mass a U) := by
  classical
  let := Fintype.ofFinite K
  intro mass part
  have characterize (b : I → ℚ) (pb : ∀ i,0<b i) : Matches E a b ↔
      ∃ c : K → ℚ,(∀ k,0<c k) ∧ ∀ i,b i=c (tag i)*a i := by
    constructor
    · intro same
      have edge i j (e : E i j) : b i/a i=b j/a j := by
        have v := (div_eq_div_iff (add_pos (pa _) (pa _)).ne' (add_pos (pb _) (pb _)).ne').1
          (same i j e)
        apply (div_eq_div_iff (pa _).ne' (pa _).ne').2; linarith
      have connected i j (e : Relation.EqvGen E i j) : b i/a i=b j/a j := by
        induction e with
        | rel i j h => exact edge i j h
        | refl => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ l r => exact l.trans r
      let c := fun k => if h : ∃ i,tag i=k then b h.choose/a h.choose else 1
      refine ⟨c,fun k => by
        dsimp [c]; split_ifs <;> first | exact div_pos (pb _) (pa _) | decide,?_⟩
      intro i; have found : ∃ j,tag j=tag i := ⟨i,rfl⟩
      have h := connected found.choose i ((components ..).2 found.choose_spec)
      dsimp [c]; simp only [dite_eq_left found,h,div_mul_cancel₀ _ (pa _).ne']
    · rintro ⟨c,pos,val⟩ i j e; have same := (components i j).1 (.rel i j e)
      rw [val i,val j,same,←mul_add,mul_div_mul_left _ _ (pos _).ne']
  have sum' (c : K → ℚ) (V : Finset I) :
      mass (fun i => c (tag i)*a i) V=∑ k,c k*mass a (part V k) := by
    dsimp only [mass,part]; rw [←sum_fiberwise V tag (fun i => c (tag i)*a i)]
    apply sum_congr rfl; intro k _; rw [mul_sum]; apply sum_congr rfl; intro i m
    rw [(mem_filter.mp m).2]
  have positive (b : I → ℚ) (pb : ∀ i,0<b i) : 0<mass b T :=
    sum_pos (fun i _ => pb i) present
  have bound : mass a U ≤ mass a T := sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => (pa i).le)
  refine ⟨(div_le_one (positive a pa)).2 bound,characterize,?_⟩; constructor
  · intro invariant k
    let c := fun j : K => if j=k then (2:ℚ) else 1
    let b := fun i => c (tag i)*a i
    have pos j : 0<c j := by dsimp [c]; split_ifs <;> decide
    have pb i : 0<b i := mul_pos (pos _) (pa i)
    have eq := (div_eq_div_iff (positive b pb).ne' (positive a pa).ne').1
      (invariant b pb ((characterize b pb).2 ⟨c,pos,fun _ => rfl⟩))
    have double V : mass b V=mass a V+mass a (part V k) := by
      dsimp only [mass,part]; rw [sum_filter,←sum_add_distrib]; apply sum_congr rfl
      intro i _; by_cases m : tag i=k <;> simp [b,c,m,two_mul]
    rw [double,double] at eq; linarith
  · intro balance b pb fit; obtain ⟨c,_,val⟩ := (characterize b pb).1 fit
    apply (div_eq_div_iff (positive b pb).ne' (positive a pa).ne').2
    rw [show b=(fun i => c (tag i)*a i) from funext val,sum',sum',sum_mul,mul_sum]
    apply sum_congr rfl; intro k _; linear_combination c k*balance k

end TicketPivot
