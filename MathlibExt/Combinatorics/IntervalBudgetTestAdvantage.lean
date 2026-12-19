/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Ordered tests with a bounded acceptance-run budget

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.1.1, Definition 7.1, p. 214; §6.1.1, Definition 6.2, p. 169. Vadhan restricts distinguishing
tests by computational resources. Here the restriction is combinatorial, on the number of
intervals, with no circuit-size claim.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.IntervalBudgetTestAdvantage

/-- **Cost and score of an ordered acceptance pattern.** Scan a signed discrepancy
list together with a Boolean mask. Selecting a point adds its score; a fresh run of selected
points costs one interval. The Boolean argument records whether a run is open on entry.
The semantics below use masks of the same length as the list.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.1.1, Definition 7.1, p. 214; §6.1.1, Definition 6.2, p. 169. Vadhan defines advantage of a
test by the gap in its acceptance probabilities. Here test complexity means a bound on contiguous
runs of accepted alphabet positions. -/
def evaluate : Bool → List ℝ → List Bool → ℕ × ℝ
  | prev,x::xs,b::bs => let tail := evaluate b xs bs
    ((if b && !prev then 1 else 0)+tail.1,(if b then x else 0)+tail.2)
  | _,_,_ => (0,0)

/-- **Best signed discrepancy at an interval budget.** At each position either skip
it or take it. Extending a current run costs nothing; opening a new one consumes one of
the remaining intervals. An initially open run can be extended even when the budget is zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.1.1, Definition 7.1, p. 214; §6.1.1, Definition 6.2, p. 169. The source discusses restricted
distinguishing tests. This finite recursion maximizes over an ordered test family rather than
over bounded circuits. -/
noncomputable def opt : Bool → ℕ → List ℝ → ℝ
  | _,_,[] => 0
  | true,k,x::xs => max (opt false k xs) (x+opt true k xs)
  | false,0,_::xs => opt false 0 xs
  | false,k+1,x::xs => max (opt false (k+1) xs) (x+opt true k xs)

private theorem spec (xs : List ℝ) (prev : Bool) (k : ℕ) :
    (∀ bs,bs.length=xs.length → (evaluate prev xs bs).1 ≤ k →
      (evaluate prev xs bs).2 ≤ opt prev k xs) ∧
      ∃ bs,bs.length=xs.length ∧ (evaluate prev xs bs).1 ≤ k ∧
        (evaluate prev xs bs).2=opt prev k xs := by
  induction xs generalizing prev k with
  | nil => exact ⟨by intro bs h _; simp_all [evaluate,opt],[],by simp [evaluate,opt]⟩
  | cons x xs ih =>
    have bound (bs : List Bool) (len : bs.length=(x::xs).length)
        (ok : (evaluate prev (x::xs) bs).1 ≤ k) :
        (evaluate prev (x::xs) bs).2 ≤ opt prev k (x::xs) := by
      cases bs with
      | nil => simp at len
      | cons b bs =>
        have l : bs.length=xs.length := by simpa using len
        cases b with
        | false =>
          have t : (evaluate false xs bs).1 ≤ k := by simpa [evaluate] using ok
          have h := (ih false k).1 bs l t
          cases prev with
          | false =>
            cases k with
            | zero => simpa [evaluate,opt] using h
            | succ k => simpa only [evaluate,opt,Bool.false_eq_true,ite_false,zero_add] using
                (le_max_of_le_left h : _ ≤ max (opt false (k+1) xs) (x+opt true k xs))
          | true => simpa only [evaluate,opt,Bool.false_eq_true,ite_false,zero_add] using
              (le_max_of_le_left h : _ ≤ max (opt false k xs) (x+opt true k xs))
        | true =>
          cases prev with
          | true =>
            have t : (evaluate true xs bs).1 ≤ k := by simpa [evaluate] using ok
            exact le_max_of_le_right (add_le_add le_rfl ((ih true k).1 bs l t))
          | false =>
            cases k with
            | zero => simp [evaluate] at ok
            | succ k =>
              have t : (evaluate true xs bs).1 ≤ k := by simp [evaluate] at ok; omega
              exact le_max_of_le_right (add_le_add le_rfl ((ih true k).1 bs l t))
    refine ⟨bound,?_⟩
    obtain ⟨skipMask,l₀,b₀,s₀⟩ := (ih false k).2
    have skipOK : (evaluate prev (x::xs) (false::skipMask)).1 ≤ k := by simp [evaluate,b₀]
    have skipScore : (evaluate prev (x::xs) (false::skipMask)).2=opt false k xs := by
      simp [evaluate,s₀]
    by_cases can : prev=true ∨ 0<k
    · let rest := if prev then k else k-1; obtain ⟨takeMask,l₁,b₁,s₁⟩ := (ih true rest).2
      have takeOK : (evaluate prev (x::xs) (true::takeMask)).1 ≤ k := by
        cases prev <;> simp_all [evaluate,rest]; omega
      have takeScore : (evaluate prev (x::xs) (true::takeMask)).2=x+opt true rest xs := by
        simp [evaluate,s₁]
      have eq : opt prev k (x::xs)=max (opt false k xs) (x+opt true rest xs) := by
        cases prev <;> cases k <;> simp_all [opt,rest]
      rcases le_total (opt false k xs) (x+opt true rest xs) with h|h
      · exact ⟨true::takeMask,by simp [l₁],takeOK,
          takeScore.trans ((max_eq_right h).symm.trans eq.symm)⟩
      · exact ⟨false::skipMask,by simp [l₀],skipOK,
          skipScore.trans ((max_eq_left h).symm.trans eq.symm)⟩
    · have h : prev=false := by cases prev <;> simp_all
      have z : k=0 := by omega
      exact ⟨false::skipMask,by simp [l₀],skipOK,by simpa [h,z,opt] using skipScore⟩

/-- **The signed and absolute interval budgets are attained.** On a finite list of
real discrepancies the recursion gives exactly the largest signed score of a mask with
at most the given number of runs. The absolute advantage is the larger of the two signed
optima obtained before and after negating all discrepancies. This comparison does not
require the total discrepancy to vanish; for differences of probability laws it gives a
restricted statistical distance. Runs start closed before the first alphabet position.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.1.1, Definition 7.1, p. 214; §6.1.1, Definition 6.2, p. 169. Vadhan defines
indistinguishability for a restricted class. This statement computes an actual maximizer for
interval masks and keeps signed and absolute scores distinct. -/
theorem optimal (xs : List ℝ) (k : ℕ) :
    let allowed := fun b ↦ b.length=xs.length ∧ (evaluate false xs b).1 ≤ k
    let val := fun b ↦ (evaluate false xs b).2
    (∀ b,allowed b → val b ≤ opt false k xs) ∧ (∃ b,allowed b ∧ val b=opt false k xs) ∧
      IsGreatest {r : ℝ | ∃ b,allowed b ∧ |val b|=r}
        (max (opt false k xs) (opt false k (xs.map Neg.neg))) := by
  intro allowed val
  have neg (p : Bool) (b : List Bool) : evaluate p (xs.map Neg.neg) b=
      ((evaluate p xs b).1,-(evaluate p xs b).2) := by
    induction xs generalizing p b with
    | nil => simp [evaluate]
    | cons x xs ih => cases b with
      | nil => simp [evaluate]
      | cons c b => cases c <;> simp [evaluate,ih,add_comm]
  obtain ⟨bound,b,lb,kb,hb⟩ := spec xs false k
  have pos := fun c (h : allowed c) ↦ bound c h.1 h.2
  refine ⟨pos,⟨b,⟨lb,kb⟩,hb⟩,?_⟩
  obtain ⟨lower,c,lc,kc,hc⟩ := spec (xs.map Neg.neg) false k
  simp only [List.length_map,neg] at lower lc kc hc
  have ub (v) (h : allowed v) : |val v| ≤ max (opt false k xs) (opt false k (xs.map Neg.neg)) := by
    rw [abs_le]; refine ⟨?_,(pos v h).trans (le_max_left ..)⟩
    have := lower v h.1 h.2
    linarith [le_max_right (opt false k xs) (opt false k (xs.map Neg.neg))]
  refine ⟨?_,fun r ⟨v,h,eq⟩ ↦ eq ▸ ub v h⟩
  rcases le_total (opt false k xs) (opt false k (xs.map Neg.neg)) with h|h
  · refine ⟨c,⟨lc,kc⟩,le_antisymm (ub c ⟨lc,kc⟩) ?_⟩; rw [max_eq_right h,← hc]; exact neg_le_abs _
  · refine ⟨b,⟨lb,kb⟩,le_antisymm (ub b ⟨lb,kb⟩) ?_⟩; rw [max_eq_left h,← hb]; exact le_abs_self _

end MathlibExt.Combinatorics.IntervalBudgetTestAdvantage
