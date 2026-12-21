/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic

/-! # Head travel through a quota of ordered tape requests -/

@[expose] public section
namespace QuotaHead

/-- **Travel includes the initial approach, the selected visits and the final leg.**

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes unit movements between tape addresses. Defined here. -/
def travel (f : Int) : Int → List Int → Int
  | h,[] => |h-f| | h,a::s => |h-a|+travel f a s

/-- **A budget is feasible if an ordered sublist of exactly the requested size fits it.**
Equal addresses may occur at different request positions. Skipping a request does not
move the head.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies the tape head model. Defined here. -/
def Feasible (h f : Int) (s : List Int) (k : Nat) (budget : Int) :=
  ∃ v,v.Sublist s ∧ v.length=k ∧ travel f h v≤budget

/-- **The quota recurrence minimizes travel, with no value for an impossible quota.**
The first request may be skipped or served. Serving it consumes one quota slot.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
the unit motion setting. Defined here. -/
def best (f : Int) : Int → List Int → Nat → Option Int
  | h,[],k => if k=0 then some |h-f| else none
  | h,a::s,k =>
    let skip := best f h s k
    match k with
    | 0 => skip
    | j+1 => match skip,(best f a s j).map (|h-a|+·) with
      | none,t => t | t,none => t | some x,some y => some (min x y)

/-- **The optimum is attained, and reducing the required number of visits never costs more.**
The threshold characterizes every budget, not only the optimum value. No visit is
possible past the list length, and quota zero still pays the direct trip to the finish.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text specifies
tape motion. Proved here. -/
theorem optimum (s : List Int) (h f : Int) (k : Nat) :
    (∀ B,Feasible h f s k B ↔ ∃ c,best f h s k=some c ∧ c≤B) ∧
    ((best f h s k).isSome ↔ k≤s.length) ∧
    ∀ j≤k,∀ B,Feasible h f s k B → Feasible h f s j B := by
  have law (v : List Int) (a : Int) (n : Nat) (B : Int) : Feasible a f v n B ↔
      ∃ c,best f a v n=some c ∧ c≤B := by
    induction v generalizing a n B with
    | nil => simp [Feasible,best,travel]; omega
    | cons x s ih =>
      have split : Feasible a f (x::s) n B ↔ Feasible a f s n B ∨
          ∃ j,n=j+1 ∧ Feasible x f s j (B-|a-x|) := by
        constructor
        · rintro ⟨v,sub,sz,cost⟩; rcases List.sublist_cons_iff.mp sub with su|⟨w,rfl,sw⟩
          · exact Or.inl ⟨v,su,sz,cost⟩
          · right; refine ⟨w.length,sz.symm,w,sw,rfl,?_⟩; simp only [travel] at cost; omega
        · rintro (⟨v,sub,sz,cost⟩|⟨j,rfl,w,sub,sz,cost⟩)
          · exact ⟨v,sub.cons _,sz,cost⟩
          · exact ⟨x::w,sub.cons_cons _,by simp [sz],by simp only [travel]; omega⟩
      rw [split]; cases n with
      | zero => simp [best,ih]
      | succ n => simp only [Nat.add_right_cancel_iff,exists_eq_left']; rw [ih,ih]
                  cases e : best f a s (n+1) <;> cases g : best f x s n <;>
                    simp [best,e,g] <;> omega
  have drop (v : List Int) (x y : Int) : travel f x v≤|x-y|+travel f y v := by
    cases v with
    | nil => have tri := abs_add_le (x-y) (y-f); rw [show x-y+(y-f)=x-f by ring] at tri; exact tri
    | cons a s => have tri := abs_add_le (x-y) (y-a); rw [show x-y+(y-a)=x-a by ring] at tri
                  simp only [travel]; omega
  have tr {u v : List Int} (sv : u.Sublist v) (x : Int) : travel f x u≤travel f x v := by
    induction sv generalizing x with
    | slnil => rfl
    | cons a sv ih => exact (drop _ x a).trans (Int.add_le_add_left (ih a) _)
    | cons_cons a sv ih => exact Int.add_le_add_left (ih a) _
  refine ⟨law s h k,?_,?_⟩
  · constructor
    · intro pos; obtain ⟨c,e⟩ := Option.isSome_iff_exists.mp pos
      obtain ⟨v,sub,sz,_⟩ := (law s h k c).2 ⟨c,e,le_rfl⟩; exact sz ▸ sub.length_le
    · intro le; have m := (law s h k (travel f h (s.take k))).1
        ⟨_,List.take_sublist ..,by simp [le],le_rfl⟩
      obtain ⟨c,e,_⟩ := m; simp [e]
  · rintro j le B ⟨v,sv,sz,cost⟩; exact ⟨v.take j,(List.take_sublist ..).trans sv,
      by simp [sz,le],(tr (List.take_sublist ..) h).trans cost⟩

end QuotaHead
