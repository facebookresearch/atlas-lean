/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Recovering two-letter subsequence counts from letter-block ordering costs -/

@[expose] public section
namespace BlockBill
open Finset

/-- **Count all occurrence pairs with the first named letter strictly before the second.**
Repeated occurrences contribute separately.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, word indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
indexed words. This pair reading is local. Defined here. -/
def pairs {A : Type*} [DecidableEq A] (a b : A) : List A → Int
  | [] => 0 | x::w => (if x=a then (w.count b : Int) else 0)+pairs a b w

/-- **The bill counts inverted pairs for sorting into contiguous blocks in a given priority order.**
A pair contributes when its earlier occurrence belongs to a later block. Equal
letters never charge. A different ordering can therefore have a different bill for
the very same word.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, word indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
letter occurrences. The block-order bill is local. Defined here. -/
def bill {A : Type*} [Fintype A] [DecidableEq A] (w : List A) (r : A → Nat) :=
  ∑ i,∑ j,if r j<r i then pairs i j w else 0

/-- **With a fixed letter inventory, all block-order bills determine each unequal pair count.**
Over a finite alphabet, swapping two designated letters at the front of a priority order reverses
only their
mutual pairs. The difference of the two bills gives their imbalance. Their two
counts sum to the product of their multiplicities, so both counts are recovered.
Conversely these pair data suffice for every block-order bill.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, word indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
finite words. The inverse comparison principle is local. Proved here. -/
theorem identify {A : Type*} [Fintype A] [DecidableEq A] (u v : List A) (same : u.Perm v) :
    (∀ r : A → Nat,Function.Injective r → bill u r=bill v r) ↔
      ∀ a b,a ≠ b → pairs a b u=pairs a b v := by
  classical
  have total (w : List A) a b (ne : a≠b) : pairs a b w+pairs b a w=(w.count a : Int)*w.count b := by
    induction w with
    | nil => simp [pairs]
    | cons x w ih => by_cases l : x=a <;> by_cases r : x=b <;>
        simp_all [pairs,Nat.cast_add] <;> linarith
  constructor
  · intro eq a b ne
    let t := Fintype.equivFin A
    let p := fun x => if x=a then 0 else if x=b then 1 else (t x).val+2
    let q := fun x => if x=a then 1 else if x=b then 0 else (t x).val+2
    have injP : Function.Injective p := by
      intro x y h; dsimp [p] at h
      split_ifs at h <;> first | omega | exact t.injective (Fin.ext (by omega)) | grind
    have injQ : Function.Injective q := by
      intro x y h; dsimp [q] at h
      split_ifs at h <;> first | omega | exact t.injective (Fin.ext (by omega)) | grind
    have meas (w : List A) : bill w q-bill w p=pairs a b w-pairs b a w := by
      dsimp only [bill]; rw [←sum_sub_distrib]
      have row i j : (if q j<q i then pairs i j w else 0)-(if p j<p i then pairs i j w else 0)=
          (if i=a ∧ j=b then pairs a b w else 0)-(if i=b ∧ j=a then pairs b a w else 0) := by
        by_cases ia : i=a <;> by_cases ib : i=b <;> by_cases ja : j=a <;> by_cases jb : j=b <;>
          simp_all [p,q]
      simp_rw [←sum_sub_distrib,row,sum_sub_distrib]; simp [ite_and]
    have left := meas u; rw [eq q injQ,eq p injP,meas] at left
    have uu := total u a b ne; have vv := total v a b ne
    rw [same.count_eq a,same.count_eq b] at uu; omega
  · intro h r _; apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _
    by_cases eq : a=b; · simp [eq]
    simp only [h a b eq]

end BlockBill
