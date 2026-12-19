/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-! # Even versus odd source-crossing counts of shuffles -/

@[expose] public section
namespace ShuffleSign

/-- **Tagged shuffle schedules have one false per first-source letter and one true per second.**
They retain the order within each source and distinguish positions, not output spellings.
The recursion lists a single schedule if either source is empty.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 25, p. 15, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise defines shuffles. Defined here. -/
def schedules : Nat → Nat → List (List Bool)
  | 0,n => [List.replicate n true] | m+1,0 => [List.replicate (m+1) false]
  | m+1,n+1 => (schedules m (n+1)).map (false::·) ++ (schedules (m+1) n).map (true::·)

/-- **The inversion number counts cross-source pairs in which the second source comes first.**
A false letter before a true contributes nothing; a true contributes once for every false
after it. This is independent of actual terminal labels.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 25, p. 15, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise defines shuffles. Defined here. -/
def crossings : List Bool → Nat
  | [] => 0 | false::s => crossings s | true::s => s.count false+crossings s

/-- **The signed imbalance is zero for two odd lengths and otherwise a half-size binomial.**
For all natural source lengths, sum one over even schedules and minus one over odd ones,
using the inversion parity. With at least one even length the resulting integer is the
binomial coefficient choosing the halved first length from the sum of the two halved
lengths, with halves rounded down. The empty shuffle contributes one.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 25, p. 15, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise defines shuffles. Proved here. -/
theorem signed {m n : Nat} :
    let xs := schedules m n
    (∀ s ∈ xs, s.count false=m ∧ s.count true=n) ∧ xs.Nodup ∧
    ((xs.map (fun s => (-1:Int)^crossings s)).sum)=
      if m%2=1 ∧ n%2=1 then (0:Int) else ((m/2+n/2).choose (m/2):Nat) := by
  let mass := fun m n => ((schedules m n).map (fun s => (-1:Int)^crossings s)).sum
  have valid (a b : Nat) : (schedules a b).Nodup ∧
      ∀ s ∈ schedules a b, s.count false=a ∧ s.count true=b := by
    induction a,b using schedules.induct with
    | case1 b => simp [schedules,List.count_replicate]
    | case2 a => simp [schedules,List.count_replicate]
    | case3 a b il ir =>
      refine ⟨by simp [schedules,List.nodup_append,List.Nodup.map List.cons_injective,il.1,ir.1],?_⟩
      intro s mem; simp only [schedules,List.mem_append,List.mem_map] at mem
      rcases mem with ⟨u,h,rfl⟩|⟨u,h,rfl⟩
      · have := il.2 _ h; simp_all
      · have := ir.2 _ h; simp_all
  have pure' (a : Bool) (k : Nat) : crossings (List.replicate k a)=0 := by
    induction k with
    | zero => rfl
    | succ k ih => cases a <;> simp_all [List.replicate_succ,crossings,List.count_replicate]
  have rec' (a b : Nat) : mass (a+1) (b+1)=mass a (b+1)+(-1:Int)^(a+1)*mass (a+1) b := by
    dsimp [mass]; simp only [schedules,List.map_append,List.sum_append,List.map_map,
      Function.comp_def,crossings]
    congr 1
    have mul (L : List (List Bool)) :
        (L.map (fun s => (-1:Int)^(a+1)*(-1)^crossings s)).sum=
          (-1)^(a+1)*(L.map (fun s => (-1:Int)^crossings s)).sum := by
      induction L with | nil => simp | cons x L ih => simp [ih,mul_add]
    rw [←mul]; congr 1; apply List.map_congr_left; intro s h
    simp [pow_add,((valid _ _).2 s h).1]
  have sign (a : Nat) : (-1:Int)^a=if a%2=1 then -1 else 1 := by
    rcases Nat.even_or_odd a with ev|od
    · rw [ev.neg_one_pow]; obtain ⟨k,e⟩ := ev; rw [ite_eq_right (by omega)]
    · rw [od.neg_one_pow]; obtain ⟨k,e⟩ := od; rw [ite_eq_left (by omega)]
  let val := fun a b : Nat => if a%2=1 ∧ b%2=1 then (0:Int) else ((a/2+b/2).choose (a/2):Nat)
  have vrec (a b : Nat) : val (a+1) (b+1)=val a (b+1)+(-1:Int)^(a+1)*val (a+1) b := by
    rw [sign]; dsimp [val]; generalize ha : a/2=i; generalize hb : b/2=j
    rcases Nat.mod_two_eq_zero_or_one a with ea|ea <;>
      rcases Nat.mod_two_eq_zero_or_one b with eb|eb
    all_goals have la : (a+1)/2=i+a%2 := by omega
    all_goals have lb : (b+1)/2=j+b%2 := by omega
    · simp [la,lb,ea,eb,Nat.add_mod]
    · simp [la,lb,ea,eb,Nat.add_mod]
    · simp [la,lb,ea,eb,Nat.add_mod,Nat.add_assoc]
    · simp only [Nat.add_mod, ea, Nat.mod_succ, Nat.reduceAdd, Nat.mod_self, zero_ne_one, eb,
        and_self, ↓reduceIte, la, lb, Nat.add_assoc, and_false, and_true, one_mul]
      rw [show i+(1+(j+1))=(i+(j+1))+1 by omega,show i+(1+j)=i+(j+1) by omega]
      exact_mod_cast (Nat.choose_succ_succ (i+(j+1)) i)
  have law (a b : Nat) : mass a b=val a b := by
    induction a,b using schedules.induct with
    | case1 b => simp [mass,schedules,pure',val]
    | case2 a => simp [mass,schedules,pure',val]
    | case3 a b il ir => rw [rec',vrec,il,ir]
  exact ⟨(valid m n).2,(valid m n).1,law m n⟩

/-- **The schedule list includes every tag word with the specified two source lengths.**
The two counts constrain all tag positions, including when one source or both sources
are empty. Repeated equal letters in the underlying untagged streams are immaterial.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 25, p. 15, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise defines shuffles. Proved here. -/
theorem complete (s : List Bool) (m n : Nat) :
    s ∈ schedules m n ↔ s.count false=m ∧ s.count true=n := by
  constructor
  · exact fun h => (signed (m:=m) (n:=n)).1 s h
  · rintro ⟨rfl,rfl⟩; induction s with
    | nil => simp [schedules]
    | cons b s ih => cases b with
      | false => cases eq : s.count true with
        | zero =>
          have same : ∀ a ∈ s,a=false := by
            intro a ha; cases a <;> simp_all [List.count_eq_zero]
          have rep : s=List.replicate s.length false := List.eq_replicate_of_mem same
          rw [rep]; simp [List.count_replicate,schedules,List.replicate_succ]
        | succ n => simpa [schedules,eq] using ih
      | true => cases eq : s.count false with
        | zero =>
          have same : ∀ a ∈ s,a=true := by
            intro a ha; cases a <;> simp_all [List.count_eq_zero]
          have rep : s=List.replicate s.length true := List.eq_replicate_of_mem same
          rw [rep]; simp [List.count_replicate,schedules,List.replicate_succ]
        | succ m => simpa [schedules,eq] using ih

end ShuffleSign
