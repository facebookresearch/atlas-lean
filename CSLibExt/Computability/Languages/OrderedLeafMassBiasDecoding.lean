/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic

/-! # Feasible common branch biases from ordered terminal masses -/

@[expose] public section
namespace BiasParse

/-- **A common-bias derivation spends its incoming mass at a leaf or splits it at a fork.**
The list gives the ordered terminal masses. All forks use the same left fraction.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
binary forks. The shared-bias mass model is local. Defined here. -/
inductive Reads (p : ℚ) : ℚ → List ℚ → Prop
  | stop (m) : Reads p m [m]
  | cut {m x y} : Reads p (m*p) x → Reads p (m*(1-p)) y → Reads p m (x++y)

/-- **A finite split test checks whether a proposed fraction can spend the given mass list.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
two ordered children. The bounded feasibility test is local. Defined here. -/
def fits : Nat → ℚ → ℚ → List ℚ → Bool
  | 0, _, _, _ => false
  | n+1, p, m, w => decide (w=[m]) || (List.range (w.length-1)).any (fun j =>
      fits n p (m*p) (w.take (j+1)) && fits n p (m*(1-p)) (w.drop (j+1)))

/-- **Candidate biases are nonempty proper prefix sums passing a bounded split test.**
The initial mass is one. For each interior candidate the test visits possible cuts
of consecutive sublists and carries the two masses prescribed at each such cut.
Its depth budget is the number of entries. It never outputs a tree.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
ordered parses. The finite unknown-bias filter is local. Defined here. -/
def candidates (w : List ℚ) : Finset ℚ :=
  ((Finset.Ico 1 w.length).image (fun j => (w.take j).sum)).filter
    (fun p => 0 < p ∧ p < 1 ∧ fits w.length p 1 w=true)

/-- **The filtered prefix sums are exactly the feasible unknown common biases.**
For a report of at least two terminal masses, every feasible interior bias occurs
among at most one fewer candidates than there are leaves. Conversely every retained
value admits a mass derivation for the entire report. No shape is supplied or sought.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
ordered binary forks. The parameter criterion is local. Proved here. -/
theorem identify (w : List ℚ) (many : 1 < w.length) :
    (∀ p,p ∈ candidates w ↔ 0 < p ∧ p < 1 ∧ Reads p 1 w) ∧
      (candidates w).card ≤ w.length-1 := by
  have facts {p m : ℚ} {xs : List ℚ} (h : Reads p m xs) : xs.sum=m ∧ 0<xs.length := by
    induction h with
    | stop => simp
    | cut _ _ il ir => rw [List.sum_append,List.length_append,il.1,ir.1]; exact ⟨by ring,by omega⟩
  have sound (n : Nat) (p m : ℚ) (xs : List ℚ) (h : fits n p m xs=true) : Reads p m xs := by
    induction n generalizing m xs with
    | zero => simp [fits] at h
    | succ n ih =>
      simp only [fits,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,Bool.and_eq_true] at h
      rcases h with rfl|⟨j,_,l,r⟩
      · exact .stop _
      · simpa using Reads.cut (ih _ _ l) (ih _ _ r)
  have complete {p m : ℚ} {xs : List ℚ} (h : Reads p m xs) (n : Nat) (en : xs.length≤n) :
      fits n p m xs=true := by
    induction h generalizing n with
    | stop => cases n <;> simp_all [fits]
    | @cut m a b x y il ir =>
      have ap := (facts x).2; have bp := (facts y).2; rw [List.length_append] at en
      cases n with
      | zero => omega
      | succ n =>
        simp only [fits,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,Bool.and_eq_true]
        right; use a.length-1
        have k : a.length-1+1=a.length := by omega
        refine ⟨by simp [List.length_append]; omega,?_,?_⟩
        · simpa [k] using il n (by omega)
        · simpa [k] using ir n (by omega)
  constructor
  · intro p; simp only [candidates,Finset.mem_filter]; constructor
    · rintro ⟨_,lo,hi,pass⟩; exact ⟨lo,hi,sound w.length p 1 w pass⟩
    · rintro ⟨lo,hi,h⟩; refine ⟨?_,lo,hi,complete h _ le_rfl⟩
      cases h with
      | stop => simp at many
      | @cut _ a b x y =>
        have left := facts x; have right := facts y
        apply Finset.mem_image.mpr; refine ⟨a.length,?_,?_⟩
        · simp [List.length_append]; omega
        · simpa using left.1
  · exact (Finset.card_filter_le ..).trans (Finset.card_image_le.trans (by simp))

end BiasParse
