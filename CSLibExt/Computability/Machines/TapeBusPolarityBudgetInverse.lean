/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-! # Exact polarity-change budgets on a block data bus -/

@[expose] public section
namespace BusBudget
open Finset

/-- **A phase-changing edge toggles precisely the data wires that would otherwise stay put.**
The two inputs are the ordinary snapshots before and after the edge. The bus width
is the number of named wires; the polarity flag itself is accounted for separately.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and stored symbols, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
stored symbols. The data-wire bill is local. Defined here. -/
def toggles {I : Type*} [Fintype I] (x y : I → Bool) (switch : Bool) :=
  (univ.filter (fun i => x i ≠ (y i ^^ switch))).card

/-- **Successive optimal change budgets reveal the raw distances in decreasing order.**
For finitely many wires and edges, with starting polarity fixed, a set of changing edges
determines every later flag
by cumulative parity. Any maximum-distance unselected edge extends an optimum by one
change. The difference of the two optimal bills is the bus width minus twice that
edge distance. This recovers all distances in decreasing order, not their time order.
Every selection among tied distances is included in the criterion.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and stored symbols, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
storage cells. The optimal bus schedules and inverse law are local. Proved here. -/
theorem optimize {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (x y : J → I → Bool) :
    let d := fun i => toggles (x i) (y i) false
    let bill := fun (S : Finset J) => ∑ i,(toggles (x i) (y i) (decide (i ∈ S)) : Int)
    let best := fun S : Finset J => ∀ T : Finset J,T.card=S.card → bill S ≤ bill T
    (∀ S,best S ↔ ∀ i ∈ S,∀ j ∉ S,d j ≤ d i) ∧
      ∀ S,best S → ∀ j ∉ S,(∀ h ∉ S,d h ≤ d j) → best (insert j S) ∧
        bill (insert j S)-bill S=(Fintype.card I : Int)-2*d j := by
  classical
  intro d bill best
  let n : Int := Fintype.card I; let val := fun (S : Finset J) => ∑ i ∈ S,(d i : Int)
  have flip i : (toggles (x i) (y i) true : Int)=n-d i := by
    let P := fun t => x i t ≠ y i t
    have e : univ.filter (fun t => x i t ≠ (y i t ^^ true))=univ.filter (fun t => ¬P t) := by
      ext t; cases a : x i t <;> cases b : y i t <;> simp [P,a,b]
    have sum := card_filter_add_card_filter_not (s:=univ) P
    have base : d i=(univ.filter P).card := by simp only [d,toggles,Bool.xor_false,P]
    change ((univ.filter (fun t => x i t ≠ (y i t ^^ true))).card:Int)=n-d i
    rw [e,base]; rw [card_univ] at sum; dsimp only [n]; omega
  have cost (S : Finset J) : bill S=(∑ i,(d i:Int))+(S.card:Int)*n-2*val S := by
    have row i : (toggles (x i) (y i) (decide (i ∈ S)) : Int)=
        (d i:Int)+(if i ∈ S then n-2*d i else 0) := by
      by_cases m : i ∈ S
      · simp only [m,decide_true,ite_true,flip]; ring
      · simp [m,d]
    dsimp only [bill]; rw [sum_congr rfl (fun i _ => row i),sum_add_distrib,sum_ite_mem,univ_inter,
      sum_sub_distrib,sum_const,←mul_sum]; simp only [nsmul_eq_mul,val]; ring
  have optimal S : best S ↔ ∀ i ∈ S,∀ j ∉ S,d j ≤ d i := by
    constructor
    · intro opt i im j jm; let T := insert j (S.erase i)
      have no : j ∉ S.erase i := fun m => jm (mem_of_mem_erase m)
      have card : T.card=S.card := by
        dsimp [T]; rw [card_insert_of_notMem no,card_erase_of_mem im]
        have := card_pos.mpr ⟨i,im⟩; omega
      have h := opt T card; rw [cost,cost,card] at h
      have gain : val T=(d j:Int)+(val S-d i) := by
        dsimp [val,T]; rw [sum_insert no,←sum_erase_add _ _ im]; ring
      rw [gain] at h; omega
    · intro sorted T card; have size := card_sdiff_comm card
      by_cases empty : (T \ S)=∅
      · have TS : T ⊆ S := sdiff_eq_empty_iff_subset.mp empty
        have eq := eq_of_subset_of_card_le TS card.ge; rw [eq]
      · obtain ⟨j,jm,win⟩ := exists_max_image (T \ S) d (nonempty_iff_ne_empty.mpr empty)
        have top : ∑ i ∈ T \ S,(d i:Int) ≤ (T \ S).card*(d j:Int) := by
          calc _ ≤ ∑ _i ∈ T \ S,(d j:Int) := sum_le_sum (fun i m => by exact_mod_cast win i m)
               _ = _ := by simp
        have low : (S \ T).card*(d j:Int) ≤ ∑ i ∈ S \ T,(d i:Int) := by
          calc _ = ∑ _i ∈ S \ T,(d j:Int) := by simp
               _ ≤ _ := sum_le_sum (fun i m => by
                 exact_mod_cast sorted i (mem_sdiff.mp m).1 j (mem_sdiff.mp jm).2)
        have a : T \ (S ∩ T)=T \ S := by ext; simp
        have b : S \ (S ∩ T)=S \ T := by ext; simp
        have c := sum_sdiff (f:=fun i => (d i:Int)) (inter_subset_right (s₁:=S) (s₂:=T))
        have e := sum_sdiff (f:=fun i => (d i:Int)) (inter_subset_left (s₁:=S) (s₂:=T))
        rw [a] at c; rw [b] at e; rw [size] at top; rw [cost,cost,card]; dsimp [val]; omega
  refine ⟨optimal,?_⟩; intro S opt j jm big; constructor
  · apply (optimal _).2; intro i im h hm
    obtain ⟨_,hs⟩ := not_or.mp (fun q => hm (mem_insert.mpr q))
    rcases mem_insert.mp im with rfl|si
    · exact big h hs
    · exact (optimal S).1 opt _ si _ hs
  · rw [cost,cost,card_insert_of_notMem jm]
    simp only [val,sum_insert jm,Nat.cast_add,Nat.cast_one]; ring

end BusBudget
