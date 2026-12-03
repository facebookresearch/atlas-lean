/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Transducers.SynchronousAutomaton
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Fintype.Powerset

/-!
# The word problem for automaton semigroups and monoids

To compare two products of actions of a finite deterministic synchronous transducer, form the
cascade of states for each product. Search the finite collection of relations between the two
cascade state types for one that relates the starting states and matches the transitions. A
matched transition must be missing on both sides or emit the same letter and lead to related
successors. No assumption of completeness is needed. The empty product represents the identity.

## References

* Daniele D’Angeli, Emanuele Rodaro and Jan Philipp Wächter, *Automaton semigroups and groups:
  on the undecidability of problems related to freeness and finiteness*, Israel Journal of
  Mathematics 237 (2020), 15–52, §2 (composition of automata),
  https://doi.org/10.1007/s11856-020-1972-5.
* Pierre Gillibert, *The finiteness problem for automaton semigroups is undecidable*,
  International Journal of Algebra and Computation 24 (2014), no. 1, 1–9, §1 (word problem for
  complete automata), https://doi.org/10.1142/S0218196714500015.
-/

public section

namespace Cslib.Automata.SynchronousAutomaton

variable {Q P A : Type*}

private def compose (T : SynchronousAutomaton Q A) (U : SynchronousAutomaton P A) :
    SynchronousAutomaton (Q × P) A where
  step s a :=
    match U.step s.2 a with
    | none => none
    | some (p, b) => (T.step s.1 b).map fun (q, c) => ((q, p), c)

private theorem compose_runOut (T : SynchronousAutomaton Q A) (U : SynchronousAutomaton P A)
    (q : Q) (p : P) (w : List A) :
    (compose T U).runOut (q, p) w = (U.runOut p w).bind (T.runOut q) := by
  induction w generalizing q p with
  | nil => simp
  | cons a w ih =>
    rw [runOut_cons, U.runOut_cons]
    cases hu : U.step p a with
    | none => simp [compose, hu]
    | some v =>
      rcases v with ⟨p', b⟩
      cases ht : T.step q b with
      | none => cases h : U.runOut p' w <;> simp [compose, hu, ht, h, runOut_cons]
      | some v =>
        rcases v with ⟨q', c⟩
        have hc : (compose T U).step (q, p) a = some ((q', p'), c) := by
          simp [compose, hu, ht]
        cases h : U.runOut p' w <;> simp [hc, h, ht, runOut_cons, ih]

private def stepsMatch (T : SynchronousAutomaton Q A) (U : SynchronousAutomaton P A)
    [DecidableEq Q] [DecidableEq P] (R : Finset (Q × P)) (s : Q × P) (a : A) : Prop :=
  match T.step s.1 a, U.step s.2 a with
  | none, none => True
  | some (q, b), some (p, c) => b = c ∧ (q, p) ∈ R
  | _, _ => False

private instance [DecidableEq Q] [DecidableEq P] [DecidableEq A]
    (T : SynchronousAutomaton Q A) (U : SynchronousAutomaton P A)
    (R : Finset (Q × P)) (s : Q × P) (a : A) : Decidable (stepsMatch T U R s a) := by
  unfold stepsMatch
  split <;> infer_instance

private def IsBisimulation (T : SynchronousAutomaton Q A) (U : SynchronousAutomaton P A)
    [DecidableEq Q] [DecidableEq P] (R : Finset (Q × P)) : Prop :=
  ∀ s : Q × P, s ∈ R → ∀ a, stepsMatch T U R s a

private instance [Fintype Q] [Fintype P] [Fintype A] [DecidableEq Q] [DecidableEq P]
    [DecidableEq A] (T : SynchronousAutomaton Q A) (U : SynchronousAutomaton P A)
    (R : Finset (Q × P)) : Decidable (IsBisimulation T U R) := by
  unfold IsBisimulation
  infer_instance

private theorem bisimulation_iff [Finite Q] [Finite P] [DecidableEq Q] [DecidableEq P]
    (T : SynchronousAutomaton Q A) (U : SynchronousAutomaton P A) (q : Q) (p : P) :
    (∃ R : Finset (Q × P), (q, p) ∈ R ∧ IsBisimulation T U R) ↔
      ∀ w, T.runOut q w = U.runOut p w := by
  constructor
  · rintro ⟨R, hs, hR⟩ w
    induction w generalizing q p with
    | nil => simp
    | cons a w ih =>
      have h := hR (q, p) hs a
      cases ht : T.step q a <;> cases hu : U.step p a
      · simp [runOut_cons, ht, hu]
      · simp [stepsMatch, ht, hu] at h
      · simp [stepsMatch, ht, hu] at h
      · rename_i t u
        obtain ⟨q', b⟩ := t
        obtain ⟨p', c⟩ := u
        have h' : b = c ∧ (q', p') ∈ R := by simpa [stepsMatch, ht, hu] using h
        obtain ⟨rfl, hp⟩ := h'
        simp [runOut_cons, ht, hu, ih q' p' hp]
  · intro h
    classical
    let _ := Fintype.ofFinite Q
    let _ := Fintype.ofFinite P
    let R : Finset (Q × P) := Finset.univ.filter fun s => ∀ w, T.runOut s.1 w = U.runOut s.2 w
    have mem (q : Q) (p : P) : (q, p) ∈ R ↔ ∀ w, T.runOut q w = U.runOut p w := by
      simp [R]
    refine ⟨R, (mem q p).mpr h, ?_⟩
    rintro ⟨q, p⟩ hs a
    have h := (mem q p).mp hs
    have ha := h ([a])
    cases ht : T.step q a <;> cases hu : U.step p a
    · simp [stepsMatch, ht, hu]
    · rename_i u
      obtain ⟨p', c⟩ := u
      simp [runOut_cons, ht, hu] at ha
    · rename_i t
      obtain ⟨q', b⟩ := t
      simp [runOut_cons, ht, hu] at ha
    · rename_i t u
      obtain ⟨q', b⟩ := t
      obtain ⟨p', c⟩ := u
      have hb : b = c := by simpa [runOut_cons, ht, hu] using ha
      subst c
      simp only [stepsMatch, ht, hu, true_and, mem]
      intro w
      have hw := h (a :: w)
      simp only [runOut_cons, ht, hu, Option.bind_some] at hw
      exact (Option.map_inj_right (fun _ _ e => (List.cons.inj e).2)).mp hw

universe u

private def CascadeState (Q : Type u) : ℕ → Type u
  | 0 => PUnit
  | n + 1 => Q × CascadeState Q n

private instance cascadeFintype (Q : Type*) [Fintype Q] (n : ℕ) : Fintype (CascadeState Q n) :=
  match n with
  | 0 => inferInstanceAs (Fintype PUnit)
  | n + 1 =>
    letI := cascadeFintype Q n
    inferInstanceAs (Fintype (Q × CascadeState Q n))

private instance cascadeDecidableEq (Q : Type*) [DecidableEq Q] (n : ℕ) :
    DecidableEq (CascadeState Q n) :=
  match n with
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | n + 1 =>
    letI := cascadeDecidableEq Q n
    inferInstanceAs (DecidableEq (Q × CascadeState Q n))

private def cascade (T : SynchronousAutomaton Q A) (n : ℕ) :
    SynchronousAutomaton (CascadeState Q n) A :=
  match n with
  | 0 => ⟨fun q a => some (q, a)⟩
  | n + 1 => compose T (cascade T n)

private def cascadeStart : (w : List Q) → CascadeState Q w.length
  | [] => PUnit.unit
  | q :: w => (q, cascadeStart w)

private theorem cascade_zero (T : SynchronousAutomaton Q A) (q : CascadeState Q 0) (w : List A) :
    (cascade T 0).runOut q w = some w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [runOut_cons]
    change ((cascade T 0).runOut q w).map (a :: ·) = _
    rw [ih]
    rfl

private theorem cascade_stateAction (T : SynchronousAutomaton Q A) (u : List Q) :
    (cascade T u.length).stateAction (cascadeStart u) = (u.map T.stateAction).prod := by
  induction u with
  | nil =>
    funext w
    change (cascade T 0).stateAction (cascadeStart []) w = w
    cases w <;> simp [stateAction_apply, cascade_zero]
  | cons q u ih =>
    rw [List.map_cons, List.prod_cons, ← ih]
    funext w
    cases w with
    | none => rfl
    | some w =>
      change (compose T (cascade T u.length)).runOut (q, cascadeStart u) w = _
      rw [compose_runOut]
      rfl

private theorem stateAction_eq_iff (T : SynchronousAutomaton Q A) (U : SynchronousAutomaton P A)
    (q : Q) (p : P) :
    T.stateAction q = U.stateAction p ↔ ∀ w, T.runOut q w = U.runOut p w := by
  constructor
  · intro h w
    simpa only [stateAction_apply, Option.bind_some] using congrFun h (some w)
  · intro h
    funext w
    cases w <;> simp [stateAction_apply, h]

/-- **Decidable word problem.** For a deterministic synchronous table whose states and
alphabet have finite enumerations and decidable equality, two lists of states can be tested for
equality of their composed actions on all finite words, including equality of where they are
undefined. Products act with the rightmost state first; the empty list acts as the identity.
The algorithm searches for a bisimulation between the finite cascades for the two lists. This
includes the complete case of Pierre Gillibert, §1 of *The finiteness problem for automaton
semigroups is undecidable*, https://doi.org/10.1142/S0218196714500015. -/
def decideWordProblem [Fintype Q] [Fintype A] [DecidableEq Q] [DecidableEq A]
    (T : SynchronousAutomaton Q A) (u v : List Q) :
    Decidable ((u.map T.stateAction).prod = (v.map T.stateAction).prod) :=
  decidable_of_iff
    (∃ R : Finset (CascadeState Q u.length × CascadeState Q v.length),
      (cascadeStart u, cascadeStart v) ∈ R ∧ IsBisimulation (cascade T u.length)
        (cascade T v.length) R) <|
    (bisimulation_iff _ _ _ _).trans <| by
      rw [← cascade_stateAction T u, ← cascade_stateAction T v, stateAction_eq_iff]

end Cslib.Automata.SynchronousAutomaton
