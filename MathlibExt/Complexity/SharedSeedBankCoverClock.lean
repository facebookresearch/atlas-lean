/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-! # First simultaneous coverage by a shared one-sided seed bank -/

@[expose] public section
namespace SeedBank

/-- **Enumerate ordered banks of a prescribed length from the seed pool with replacement.**
Pool entries are tickets, so a duplicated entry carries its multiplicity at every draw.
An empty pool admits just the empty bank at length zero.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.5–7.6, repeated one-sided trials and fixed random strings, pp. 125–127,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the finite sampling model for
outcomes of repeated one-sided trials. -/
def banks {K : Type*} (pool : List K) : Nat → List (List K)
  | 0 => [[]] | n+1 => pool.flatMap (fun r => (banks pool n).map (r::·))

/-- **Find the first prefix at which no requested inputs remain uncovered.**
One seed removes its entire success set at once, so no independence between the input
classes is implicit. Exhausting the bank early reports none; an empty initial set needs
zero draws.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.5–7.6, repeated one-sided trials and fixed random strings, pp. 125–127,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This records when fixed shared random
strings have supplied every required success. -/
def time {K I : Type*} [DecidableEq I] (good : K → Finset I) (s : Finset I) : List K → Option Nat
  | [] => if s=∅ then some 0 else none
  | r::rs => if s=∅ then some 0 else (time good (s \ good r) rs).map (·+1)

/-- **Compute the number of successful banks from a remaining set, without listing the banks.**
A seed transition removes every input it covers and sums the counts for the residual set.
The parameter is a draw budget, not the number of distinct seeds or classes.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.5–7.6, repeated one-sided trials and fixed random strings, pp. 125–127,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is an exact finite recurrence for
simultaneous one-sided coverage. -/
def covers {K I : Type*} [DecidableEq I] (pool : List K) (good : K → Finset I) :
    Nat → Finset I → Nat
  | 0,s => if s=∅ then 1 else 0
  | n+1,s => (pool.map (fun r => covers pool good n (s \ good r))).sum

/-- **First completions are the successful banks minus all extensions of earlier successes.**
At positive horizon $n+1$, subtract the size of the pool times the horizon-$n$ success
count. The remainder counts precisely the banks first covering all requested inputs on
the last draw. Counting the same shared seed against each input separately would in
general lose the overlaps among success sets.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.5–7.6, repeated one-sided trials and fixed random strings, pp. 125–127,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text amplifies one-sided procedures
and discusses fixing random strings. The joint residual-set recurrence and first-completion
clock are derived for this coverage model. -/
theorem first {K I : Type*} [DecidableEq I] (pool : List K) (good : K → Finset I)
    (s : Finset I) (n : Nat) :
    let done := fun k t => ((banks pool k).filter (fun w => (time good t w).isSome)).length
    let last := fun k t => ((banks pool k).filter (fun w => time good t w==some k)).length
    done n s=covers pool good n s ∧
      covers pool good (n+1) s=pool.length*covers pool good n s+last (n+1) s := by
  intro done last
  have total (k : Nat) : (banks pool k).length=pool.length^k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [banks,List.length_flatMap,ih,pow_succ,mul_comm]
  have empty (k : Nat) : covers pool good k ∅=pool.length^k := by
    induction k with | zero => simp [covers] | succ k ih => simp [covers,ih,pow_succ,mul_comm]
  have eTime (w : List K) : time good ∅ w=some 0 := by cases w <;> simp [time]
  have counted (k : Nat) (t : Finset I) : done k t=covers pool good k t := by
    induction k generalizing t with
    | zero => by_cases e : t=∅ <;> simp [done,time,banks,covers,e]
    | succ k ih => by_cases e : t=∅
                   · subst t; simp [done,eTime,total,empty]
                   · have eq := List.map_congr_left (l:=pool) (fun r _ => ih (t \ good r))
                     simpa [done,banks,covers,List.filter_flatMap,List.filter_map,
                       List.length_flatMap,Function.comp_def,time,e] using congrArg List.sum eq
  have split (k : Nat) (t : Finset I) : covers pool good (k+1) t=
      pool.length*covers pool good k t+last (k+1) t := by
    by_cases e : t=∅
    · subst t; simp [empty,last,eTime,pow_succ,mul_comm]
    · induction k generalizing t with
      | zero =>
        have leaf (r : K) : (if t ⊆ good r then 1 else 0)=
            (([[r]] : List (List K)).filter (fun w => time good t w==some 1)).length := by
          by_cases yes : t ⊆ good r <;> simp [time,e,Finset.sdiff_eq_empty_iff_subset,yes]
        simpa [covers,last,banks,e,List.length_flatMap,List.filter_flatMap] using
          congrArg List.sum (List.map_congr_left (l:=pool) (fun r _ => leaf r))
      | succ k ih =>
        have sub (z : Finset I) : covers pool good (k+1) z=pool.length*covers pool good k z+
            last (k+1) z := by
          by_cases h : z=∅
          · subst z; simp [empty,last,eTime,pow_succ,mul_comm]
          · exact ih z h
        have sum (xs : List K) (f g : K → Nat) (c : Nat) :
            (xs.map (fun r => c*f r+g r)).sum=c*(xs.map f).sum+(xs.map g).sum := by
          induction xs with | nil => simp | cons a xs ind => simp [ind,Nat.mul_add]; omega
        have next (m : Nat) (w : List K) (r : K) :
            (time good t (r::w)==some (m+1))=(time good (t \ good r) w==some m) := by
          simp [time,e]
        have step : last (k+2) t=(pool.map (fun r => last (k+1) (t \ good r))).sum := by
          simp [last,banks,List.filter_flatMap,List.filter_map,List.length_flatMap,
            Function.comp_def,next (k+1)]
        rw [step]; change (pool.map (fun r => covers pool good (k+1) (t \ good r))).sum=_
        calc
          _=(pool.map (fun r =>
              pool.length*covers pool good k (t \ good r)+last (k+1) (t \ good r))).sum :=
              congrArg List.sum (List.map_congr_left (fun r _ => sub _))
          _=_ := sum ..
  exact ⟨counted ..,split ..⟩

end SeedBank
