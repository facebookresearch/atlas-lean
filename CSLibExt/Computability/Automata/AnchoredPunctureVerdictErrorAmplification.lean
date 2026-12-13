/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! # Stability of anchored single-deletion readout panels -/

@[expose] public section
namespace Puncture
open Finset

/-- **Sum a signed terminal readout after deleting each input position separately.**
Deleting two equal letters can give the same word and still counts twice.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic words and runs. The puncture observation is local. Defined here. -/
def del (f : List Bool → ℚ) (w : List Bool) := ∑ i ∈ range w.length,f (w.eraseIdx i)

/-- **The radius depends on the known initial anchors and the remaining input length.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
word inputs. The stability radius is local. Defined here. -/
def radius (j : Nat) : Nat → ℚ
  | 0 => 1/(j+1 : ℚ) | m+1 => (1+(m+1 : ℚ)*radius (j+1) m)/(j+1 : ℚ)
termination_by m => m

/-- **The anchored deletion panel controls every readout with a sharp error radius.**
For words of length $n$, prepend a zero before collecting the sum of all punctured
readouts. If the absolute error in every such sum is at most one, a word beginning
with $j$ known zeroes and having $m$ more bits has absolute error at most the
stated radius. One signed readout on the entire slice attains all these radii on
the words of $j$ zeroes followed by $m$ ones. No unanchored panel is needed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
deterministic runs. The anchored stability and sharpness result is local. Proved here. -/
theorem sharp (n : Nat) :
    let good := fun f => ∀ w : List Bool,w.length=n → |del f (false::w)|≤1
    (∀ f,good f → ∀ j w,j+w.length=n → |f (List.replicate j false++w)|≤radius j w.length) ∧
      ∃ f,good f ∧ ∀ j m,j+m=n →
        |f (List.replicate j false++List.replicate m true)|=radius j m := by
  intro good
  have split f j (w : List Bool) : del f (List.replicate (j+1) false++w)=
      (j+1 : ℚ)*f (List.replicate j false++w)+
      ∑ i ∈ range w.length,f (List.replicate (j+1) false++w.eraseIdx i) := by
    dsimp [del]; rw [List.length_append,List.length_replicate,sum_range_add]; congr 1
    · calc
        _ = ∑ _i ∈ range (j+1),f (List.replicate j false++w) := by
          apply sum_congr rfl; intro i im
          simp [List.eraseIdx_append,List.eraseIdx_replicate,mem_range.mp im]
        _ = _ := by simp
    · apply sum_congr rfl; intro i _; simp [List.eraseIdx_append,show ¬j+1+i≤j by omega]
  constructor
  · intro f ok j w size; generalize len : w.length=m at *; induction m generalizing j w with
    | zero =>
      obtain rfl := List.eq_nil_of_length_eq_zero len
      have e := ok (List.replicate j false) (by simpa using size)
      rw [←List.replicate_succ] at e; have t := split f j []
      simp only [List.append_nil,List.length_nil,
        range_zero,sum_empty,add_zero] at t; rw [t,abs_mul,abs_of_nonneg (by positivity)] at e
      simp only [List.append_nil,radius]; exact (le_div_iff₀ (by positivity)).2 (by linarith)
    | succ m ih =>
      have e := ok (List.replicate j false++w) (by simp [len]; omega)
      rw [←List.cons_append,←List.replicate_succ,split] at e
      let a := (j+1 : ℚ)*f (List.replicate j false++w)
      let b := ∑ i ∈ range w.length,f (List.replicate (j+1) false++w.eraseIdx i)
      have bound : |b|≤(m+1 : ℚ)*radius (j+1) m := calc
        _ ≤ _ := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ range w.length,radius (j+1) m := by
          apply sum_le_sum; intro i im; have h := List.length_eraseIdx_of_lt (mem_range.mp im)
          exact ih (j+1) _ (by omega) (by omega)
        _ = _ := by simp [len]
      have eb : |a+b|≤1 := e; have tri := abs_sub (a+b) b
      rw [add_sub_cancel_right] at tri; change |(j+1 : ℚ)*_|≤_ at tri
      rw [abs_mul,abs_of_nonneg (by positivity)] at tri; rw [radius]
      apply (le_div_iff₀ (by positivity)).2
      linarith
  · let f := fun w : List Bool => (-1:ℚ)^(w.count true)*radius (w.count false) (w.count true)
    have countLaw (F : Nat → Nat → ℚ) (j m : Nat) (w : List Bool) :
        (∑ i ∈ range w.length,F (j+(w.eraseIdx i).count false) (m+(w.eraseIdx i).count true))=
          w.count false*F (j+w.count false-1) (m+w.count true)+
          w.count true*F (j+w.count false) (m+w.count true-1) := by
      induction w generalizing j m with
      | nil => simp
      | cons b w ih =>
        cases b <;> simp only [List.length_cons,sum_range_succ',List.eraseIdx_cons_zero,
          List.eraseIdx_cons_succ,List.count_cons_self,
          List.count_cons_of_ne (by decide : true≠false),
          List.count_cons_of_ne (by decide : false≠true)]
        · have hh := ih (j+1) m
          simp only [Nat.add_right_comm j 1] at hh
          simp only [←Nat.add_assoc j _ 1,Nat.add_one_sub_one] at *
          rw [hh]; push_cast; ring
        · have hh := ih j (m+1)
          simp only [Nat.add_right_comm m 1] at hh
          simp only [←Nat.add_assoc m _ 1,Nat.add_one_sub_one] at *
          rw [hh]; push_cast; ring
    have radpos j m : 0≤radius j m := by
      induction m generalizing j with
      | zero => rw [radius]; positivity
      | succ m ih => rw [radius]; have := ih (j+1); positivity
    refine ⟨f,?_,?_⟩
    · intro w _; have c := countLaw (fun j m => (-1:ℚ)^m*radius j m) 0 0 (false::w)
      change |∑ i ∈ range _,_|≤1
      simp only [Nat.zero_add,List.count_cons_self,
        List.count_cons_of_ne (by decide : false≠true),Nat.add_one_sub_one] at c
      rw [c]; generalize w.count false=j; generalize w.count true=m; cases m with
      | zero => simp [radius]; field_simp; simp
      | succ m =>
        rw [show radius j (m+1)=_ from radius.eq_2 ..,pow_succ]
        push_cast; field_simp; ring_nf; simp
    · intro j m _; simp [f,List.count_append,List.count_replicate,abs_mul,abs_pow,
        abs_of_nonneg (radpos j m)]

end Puncture
