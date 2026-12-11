/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
import Mathlib.Tactic

/-! # Local letter diamonds characterize order-insensitive acceptance -/

@[expose] public section
namespace LetterDiamonds

/-- **Two states agree observationally when every suffix gives the same acceptance verdict.**
The states need not be identical. Unreachable states do not constrain a language property
of the machine's designated start state.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§§3.2–3.3 and §3.8, pp. 3–5 and 13–14,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This is the suffix
test in the text's discussion of distinguishability. -/
def Agree {A Q : Type*} (M : DFA A Q) (p q : Q) := M.acceptsFrom p=M.acceptsFrom q

/-- **A language ignores letter order exactly when reachable two-letter diamonds agree.**
For each reachable state and each ordered pair of letters, traverse the pair in either
order. Equality of the resulting right languages is necessary and sufficient for acceptance
to be invariant under every permutation of positions. If distinct reachable states have
different right languages, equality of states is also necessary and sufficient.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§§3.2–3.3 and §3.8, pp. 3–5 and 13–14,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The textbook
compares extended runs by suffixes. The adjacent-interchange criterion and the reachable-state
qualification below are additional results. -/
theorem criterion {A Q : Type*} (M : DFA A Q) :
    let inv := ∀ x y : List A, x.Perm y → (x ∈ M.accepts ↔ y ∈ M.accepts)
    let state := fun (w : List A) a b => M.step (M.step (M.eval w) a) b
    (inv ↔ ∀ w a b, Agree M (state w a b) (state w b a)) ∧
    ((∀ x y, Agree M (M.eval x) (M.eval y) → M.eval x=M.eval y) →
      (inv ↔ ∀ w a b, state w a b=state w b a)) := by
  intro inv state
  have right (p q : Q) : Agree M p q ↔
      ∀ z, (M.evalFrom p z ∈ M.accept ↔ M.evalFrom q z ∈ M.accept) :=
    Set.ext_iff
  have join (u v : List A) : M.eval (u++v)=M.evalFrom (M.eval u) v := M.evalFrom_of_append ..
  have equiv : inv ↔ ∀ w a b, Agree M (state w a b) (state w b a) := by
    constructor
    · intro h w a b; apply (right ..).2; intro z
      have f := h (w++a::b::z) (w++b::a::z) ((List.Perm.swap b a z).append_left w)
      change M.eval _ ∈ M.accept ↔ M.eval _ ∈ M.accept at f
      simpa only [join,DFA.evalFrom_cons,state] using f
    · intro h x y perm
      have more (u v : List A) (p : u.Perm v) (w : List A) :
          M.evalFrom (M.eval w) u ∈ M.accept ↔ M.evalFrom (M.eval w) v ∈ M.accept := by
        induction p generalizing w with
        | nil => rfl
        | cons a _ ih => simpa [join] using ih (w++[a])
        | swap a b z => exact (right ..).1 (h w b a) z
        | trans _ _ ih jh => exact (ih w).trans (jh w)
      exact more x y perm []
  refine ⟨equiv,fun sep => equiv.trans ⟨?_,?_⟩⟩
  · intro h w a b; have d := sep (w++[a,b]) (w++[b,a])
    simp only [join,DFA.evalFrom_cons,DFA.evalFrom_nil] at d; exact d (h w a b)
  · intro h w a b; rw [h w a b]; rfl

end LetterDiamonds
