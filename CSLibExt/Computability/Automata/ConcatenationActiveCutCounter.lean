/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
public import Mathlib.Data.List.Count
import Mathlib.Tactic

/-! # Keeping multiplicities of active cut states -/

@[expose] public section
namespace CutCounter

/-- **Feed letters to the left state and to every active right computation.**
Each time the left prefix is accepted, start one additional copy at the right start state.
Right states form a list rather than a set: different cuts can lead to the same state.
The caller handles the time-zero spawn, since no letter is read at that boundary.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§2.6, proof of Theorem 2.6.2 and Figure 2.2, pp. 50–51,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This is a
multiplicity-sensitive version of the concatenation construction. -/
def advance {A P Q : Type*} (L : DFA A P) [DecidablePred (· ∈ L.accept)] (R : DFA A Q)
    (z : P × List Q) (a : A) : P × List Q :=
  let p := L.step z.1 a; let right := z.2.map (fun q => R.step q a)
  (p,if p ∈ L.accept then right++[R.start] else right)

/-- **List prefix/suffix cuts in chronological order, including both endpoints.**
A word of length $n$ has $n+1$ cut positions. Appending a letter extends all old suffixes
and introduces just the cut after the new final letter.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§2.6, proof of Theorem 2.6.2 and Figure 2.2, pp. 50–51,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. These are the
candidate transitions from the left recognizer to the right one. -/
def cuts {A : Type*} (w : List A) := (List.range (w.length+1)).map (fun i => (w.take i,w.drop i))

/-- **Each active right state corresponds to exactly one accepted-left cut position.**
For two DFAs, the forward scan records, in order, the right state reached from every cut
whose left prefix is accepted. For any continuation $v$, counting current states from
which $v$ is accepted counts precisely the old cuts whose extended suffix is accepted.
With $v$ empty this counts all successful decompositions of the current word. It does not
count paths inside epsilon loops of the general nondeterministic construction.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§2.6, proof of Theorem 2.6.2 and Figure 2.2, pp. 50–51,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The source proves
regularity of concatenation. The ordered inventory and exact cut count are established here
for deterministic constituent machines. -/
theorem count {A P Q : Type*} (L : DFA A P) [DecidablePred (· ∈ L.accept)] (R : DFA A Q)
    [DecidablePred (· ∈ R.accept)] (w v : List A) :
    let init := (L.start,if L.start ∈ L.accept then [R.start] else [])
    let z := w.foldl (advance L R) init
    let ok := (cuts w).filter (fun p => decide (L.eval p.1 ∈ L.accept))
    z.1=L.eval w ∧ z.2=ok.map (fun p => R.eval p.2) ∧
    (z.2.filter (fun q => decide (R.evalFrom q v ∈ R.accept))).length=
      (ok.filter (fun p => decide (R.eval (p.2++v) ∈ R.accept))).length := by
  intro init z ok
  have snoc (u : List A) (a : A) :
      cuts (u++[a])=(cuts u).map (fun (l,r) => (l,r++[a])) ++ [(u++[a],[])] := by
    unfold cuts
    rw [List.length_append,List.length_singleton,List.range_succ,List.map_append]
    simp only [List.map_singleton,List.take_length_add_append,List.map_map,Function.comp_def]
    congr 1
    · apply List.map_congr_left; intro i hi
      have h : i ≤ u.length := by simpa using hi
      simp [List.take_append,List.drop_append,Nat.sub_eq_zero_of_le h]
    · have len : u.length+1=(u++[a]).length := by simp
      rw [len]; simp
  have inv (u : List A) :
      (u.foldl (advance L R) init).1=L.eval u ∧ (u.foldl (advance L R) init).2=
      (((cuts u).filter (fun p => decide (L.eval p.1 ∈ L.accept))).map (fun p => R.eval p.2)) := by
    induction u using List.reverseRecOn with
    | nil => by_cases hs : L.start ∈ L.accept <;> simp [init,cuts,hs,DFA.eval]
    | append_singleton u a ih =>
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,advance,ih,snoc,
        List.filter_append]
      by_cases e : L.step (L.eval u) a ∈ L.accept <;>
        simp [e,List.filter_map,List.map_map,Function.comp_def]
  obtain ⟨l,r⟩ := inv w
  refine ⟨l,r,?_⟩; rw [show z.2=ok.map (fun p => R.eval p.2) from r]
  simp [List.filter_map,Function.comp_def,DFA.eval,DFA.evalFrom_of_append]

end CutCounter
