/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Count
import Mathlib.Tactic

/-! # A capacity-based census for a fixed number of labeled bins -/

@[expose] public section
namespace PackingCensus

/-- **Count feasible assignments to three labeled bins by residual capacities.**
Items are read in list order and remain distinct even if their sizes coincide. At each
branch place the next item in one bin with enough remaining capacity. The empty suffix
has one feasible assignment for any capacities.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 6.5, p. 236, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
This recurrence counts the indexed packing witnesses in the exercise. -/
def count : List Nat → Nat → Nat → Nat → Nat
  | [],_,_,_ => 1
  | w::ws,a,b,c => (if w ≤ a then count ws (a-w) b c else 0) +
      (if w ≤ b then count ws a (b-w) c else 0) + (if w ≤ c then count ws a b (c-w) else 0)

/-- **Enumerate simultaneous load triples without using capacity pruning.**
For each remaining assignment produce one triple of loads. Equal triples may occur many
times; each occurrence represents a different assignment of item indices, not a new load value.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 6.5, p. 236, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
This unpruned enumeration is the comparison specification for the recurrence. -/
def loads : List Nat → List (Nat × Nat × Nat)
  | [] => [(0,0,0)]
  | w::ws => let l := loads ws
             l.map (fun (x,y,z) => (w+x,y,z)) ++ l.map (fun (x,y,z) => (x,w+y,z)) ++
               l.map (fun (x,y,z) => (x,y,w+z))

/-- **Pruning by residual capacity counts every feasible assignment exactly once.**
Filter the exhaustive load list against three capacity bounds. Its length equals the
branching count, while the unfiltered list has three choices per input item. This works
for nonnegative integer weights and includes zero weights and empty bins.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 6.5, p. 236, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The algorithmic census and its proof are supplied here for use on the listed instance. -/
theorem exactCount (ws : List Nat) (a b c : Nat) : count ws a b c =
    ((loads ws).filter (fun (x,y,z) => decide (x ≤ a ∧ y ≤ b ∧ z ≤ c))).length ∧
    (loads ws).length = 3^ws.length := by
  let fit := fun (a b c : Nat) (p : Nat × Nat × Nat) => decide (p.1 ≤ a ∧ p.2.1 ≤ b ∧ p.2.2 ≤ c)
  have eq (w : Nat) (l : List (Nat × Nat × Nat)) (a b c : Nat) :
      (((l.map (fun p => (w+p.1,p.2))).filter (fit a b c)).length =
        if w ≤ a then (l.filter (fit (a-w) b c)).length else 0) ∧
      (((l.map (fun p => (p.1,w+p.2.1,p.2.2))).filter (fit a b c)).length =
        if w ≤ b then (l.filter (fit a (b-w) c)).length else 0) ∧
      (((l.map (fun p => (p.1,p.2.1,w+p.2.2))).filter (fit a b c)).length =
        if w ≤ c then (l.filter (fit a b (c-w))).length else 0) := by
    have branch (f : Nat × Nat × Nat → Nat × Nat × Nat) (P : Nat × Nat × Nat → Bool)
        (ok : Prop) [Decidable ok] (key : ∀ p, fit a b c (f p) = (decide ok && P p)) :
        ((l.map f).filter (fit a b c)).length = if ok then (l.filter P).length else 0 := by
      induction l with
      | nil => simp
      | cons x l ih =>
        by_cases v : ok <;> cases h : P x <;>
          simp [key,v,h,ih]
    refine ⟨branch _ _ _ ?_,branch _ _ _ ?_,branch _ _ _ ?_⟩ <;>
      rintro ⟨x,y,z⟩ <;> apply Bool.eq_iff_iff.mpr <;> simp [fit] <;> omega
  induction ws generalizing a b c with
  | nil => simp [count,loads]
  | cons w ws ih =>
    obtain ⟨u,v,z⟩ := eq w (loads ws) a b c
    change _ = ((loads (w::ws)).filter (fit a b c)).length ∧ _
    simp only [count,loads,List.filter_append,List.length_append,List.length_map,List.length_cons]
    rw [u,v,z,(ih _ _ _).1,(ih _ _ _).1,(ih _ _ _).1,(ih a b c).2]; simp [fit,pow_succ]; omega

/-- **The eight fractional items have thirty labeled packings into three unit bins.**
Scale volumes by ninety, preserving feasibility without rounded comparisons. The count
is thirty at capacity $(90,90,90)$ and zero at $(90,90,0)$, so the minimum is three bins.
In item order the sizes are $(15,45,18,10,54,18,45,55)/90$. This counts the two half-sized and two
fifth-sized items by their indices as in the exercise, with labeled bins.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 6.5, p. 236, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The exercise gives one arrangement. The exact census and optimal bin count are proved here. -/
theorem eight : let ws := [15,45,18,10,54,18,45,55]
    count ws 90 90 90 = 30 ∧ count ws 90 90 0 = 0 := by decide

end PackingCensus
