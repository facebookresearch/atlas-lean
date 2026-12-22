/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Recognizing two strict surpluses by marking distinct tape cells -/

@[expose] public section
namespace PairedSurplus

/-- **One marking pass on a fixed-length tape.**
Search from the left for the first unmarked occurrence of the requested letter. On success
replace that cell by a mark and preserve every other cell, including old marks. Report failure
when the entire tape contains no such letter. The next pass starts at the left again.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Chapter 4, Exercise 4.3, p. 153,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This pass is part of
the algorithm supplied here for the one-tape exercise. -/
def strike (a : Fin 3) : List (Option (Fin 3)) → Option (List (Option (Fin 3)))
  | [] => none
  | x::xs => if x = some a then some (none::xs) else (strike a xs).map (x::·)

private theorem none_iff (a : Fin 3) (w : List (Option (Fin 3))) :
    strike a w = none ↔ w.count (some a) = 0 := by
  induction w with
  | nil => simp [strike]
  | cons x w ih => by_cases h : x = some a <;> simp [strike,h,ih,eq_comm]

private theorem effect (a : Fin 3) (w u : List (Option (Fin 3))) (ok : strike a w = some u) :
    w.length = u.length ∧ ∀ b : Fin 3, w.count (some b) =
      u.count (some b) + if a=b then 1 else 0 := by
  induction w generalizing u with
  | nil => contradiction
  | cons x w ih => by_cases h : x = some a
                   · subst x; have e : none::w = u := by simpa [strike] using ok
                     subst u
                     refine ⟨rfl,?_⟩; intro b; by_cases eq : a=b
                     · subst b; simp
                     · simp [eq]
                   · obtain ⟨v,hv,e⟩ := Option.map_eq_some_iff.mp (by simpa [strike,h] using ok)
                     subst u; obtain ⟨len,c⟩ := ih v hv
                     refine ⟨by simp [len],?_⟩; intro b
                     rw [List.count_cons,List.count_cons,c b]; omega

/-- **Run synchronized cancellations with a finite round budget.**
Seek one letter of each kind, in order zero, one, two, marking the found cells. If zero is
absent, accept exactly if both other letters remain. If either partner of a zero is missing,
reject. Zero fuel is a timeout returning false. The second result is a charge for marking
searches, not a count of head moves: zero fuel charges nothing; each round charges three when
no zero is found (even when the search for two is skipped because one is missing), two when a
zero is found but no one, three when zero and one are found but no two, and three plus the
charge of the remaining rounds after a full cancellation.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Chapter 4, Exercise 4.3, p. 153,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This is an explicit
pass algorithm for the exercise's two strict inequalities. -/
def run : Nat → List (Option (Fin 3)) → Bool × Nat
  | 0,_ => (false,0)
  | k+1,w => match strike 0 w with
    | none => ((strike 1 w).isSome && (strike 2 w).isSome,3)
    | some u => match strike 1 u with
      | none => (false,2)
      | some v => match strike 2 v with
        | none => (false,3)
        | some z => let r := run k z; (r.1,3+r.2)

/-- **Correct comparison for arbitrary symbol order with a uniform pass bound.**
For a tape with $m$ unmarked zeros, a budget greater than $m$ suffices. Acceptance is
equivalent to having strictly more unmarked ones than zeros and strictly more unmarked twos
than zeros. At most $3(m+1)$ marking searches are charged. Existing marks do not count and
marked cells are never removed, so the passes can reuse the same tape segment.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Chapter 4, Exercise 4.3, p. 153,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The exercise asks for
a one-tape recognizer. The invariant and search bound are proved here at pass granularity. -/
theorem correct (k : Nat) (w : List (Option (Fin 3))) (hk : w.count (some 0) < k) :
    ((run k w).1 = true ↔ w.count (some 0) < w.count (some 1) ∧
      w.count (some 0) < w.count (some 2)) ∧
    (run k w).2 ≤ 3*(w.count (some 0)+1) := by
  induction k generalizing w with
  | zero => omega
  | succ k ih =>
    cases e : strike 0 w with
    | none =>
      have eq := (none_iff _ _).1 e
      have test (a) : (strike a w).isSome = true ↔ 0 < w.count (some a) := by
        cases t : strike a w with
        | none => simp [(none_iff _ _).1 t]
        | some u => have ne : ¬strike a w = none := by rw [t]; simp
                    exact iff_of_true rfl (Nat.pos_of_ne_zero (mt (none_iff _ _).2 ne))
      simp [run,e,Bool.and_eq_true,test,eq]
    | some u =>
      have c := (effect _ _ _ e).2
      cases f : strike 1 u with
      | none => have no := (none_iff _ _).1 f; simp [run,e,f,c]; omega
      | some v =>
        have d := (effect _ _ _ f).2
        cases g : strike 2 v with
        | none => have no := (none_iff _ _).1 g; simp [run,e,f,g,c,d]; omega
        | some z =>
          have zc := (effect _ _ _ g).2
          simp [c,d,zc] at hk
          obtain ⟨acc,bd⟩ := ih z (by omega)
          simp [run,e,f,g,c,d,zc,acc]; omega

end PairedSurplus
