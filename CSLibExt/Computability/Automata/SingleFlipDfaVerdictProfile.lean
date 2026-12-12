/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
import Mathlib.Tactic

/-! # All single-bit perturbations of a deterministic run -/

@[expose] public section
namespace FlipProfile

/-- **For each suffix position record its accepting starting states.**
The final entry is the accepting set itself. The table for a prepended letter is its
inverse image of the next suffix test; the other entries can be reused unchanged.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
extended transitions and their recursion, pp. 3–5,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This is the
backwards form of an extended deterministic transition. -/
def suffixes {Q : Type*} (M : DFA Bool Q) [DecidablePred (· ∈ M.accept)] :
    List Bool → (Q → Bool) × List (Q → Bool)
  | [] => (fun q => decide (q ∈ M.accept),[])
  | b::w => let (f,fs) := suffixes M w; (fun q => f (M.step q b),f::fs)

/-- **Read the verdict after toggling each successive letter, without changing the prefix run.**
At a position apply the stored suffix test to the opposite successor; then advance the
actual state on the original bit. The suffix list is obtained from the backward pass.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
extended transitions and their recursion, pp. 3–5,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This pairs ordinary
prefix states with backward continuation predicates. -/
def scan {Q : Type*} (M : DFA Bool Q) : Q → List Bool → List (Q → Bool) → List Bool
  | q,b::w,f::fs => f (M.step q (!b)) :: scan M (M.step q b) w fs
  | _,_,_ => []

/-- **The two passes return exactly the ordered verdicts of the one-bit substitutions.**
For every starting state the output agrees with running the automaton afresh on each
edited word. Hence its true entries count accepting edits by position. The empty input
gives no edits. This is a correctness statement, not a unit-time claim for closures used
to represent predicates on large state spaces.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
extended transitions and their recursion, pp. 3–5,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture defines
extended runs. The per-position counterfactual profile and its suffix-sharing construction are
developed here. -/
theorem profile {Q : Type*} (M : DFA Bool Q) [DecidablePred (· ∈ M.accept)] (w : List Bool)
    (q : Q) :
    let out := scan M q w (suffixes M w).2
    out=(List.range w.length).map (fun i => decide (M.evalFrom q (w.modify i (!·)) ∈ M.accept)) ∧
    out.count true=((List.range w.length).filter
      (fun i => decide (M.evalFrom q (w.modify i (!·)) ∈ M.accept))).length := by
  have back (u : List Bool) (s : Q) : (suffixes M u).1 s=decide (M.evalFrom s u ∈ M.accept) := by
    induction u generalizing s with
    | nil => rfl
    | cons b u ih => exact ih (M.step s b)
  have law (u : List Bool) (s : Q) : scan M s u (suffixes M u).2=
      (List.range u.length).map (fun i => decide (M.evalFrom s (u.modify i (!·)) ∈ M.accept)) := by
    induction u generalizing s with
    | nil => rfl
    | cons b u ih =>
      simp only [suffixes,scan,List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,
        Function.comp_def,back,ih]; rfl
  intro out; have h := law w q; refine ⟨h,?_⟩; dsimp only [out]; rw [h]
  simp [List.count_eq_length_filter,List.filter_map,Function.comp_def]

end FlipProfile
