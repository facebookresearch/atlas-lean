/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.NFA
import Mathlib.Tactic

/-! # Synchronous witnesses for nondeterministic transitions -/

@[expose] public section
namespace RunWitness

/-- **Deterministic verifier with a proposed successor on each input letter.**
A pair consists of an ordinary input symbol and a proposed next NFA state. The verifier
starts at the named state $q$, follows a proposal only when the NFA allows that transition,
and enters a permanent rejecting state on failure. It accepts exactly when it ends in a state
$t$ (not the rejecting state) with $t$ an accepting state of the NFA. Valid transitions must be
decidable.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
§4.2, p. 3, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The
source describes the synchronous proof alphabet; this verifier uses states as proofs. -/
def verifier {A Q : Type*} (M : NFA A Q) [∀ q a, DecidablePred (· ∈ M.step q a)] (q : Q) :
    DFA (A × Q) (Option Q) where
  start := some q
  accept := {o | ∃ t ∈ M.accept, o = some t}
  step o p := o.bind fun s => if p.2 ∈ M.step s p.1 then some p.2 else none

private theorem dead {A Q : Type*} (M : NFA A Q) [∀ q a, DecidablePred (· ∈ M.step q a)]
    (q : Q) (z : List (A × Q)) : (verifier M q).evalFrom none z = none := by
  induction z with
  | nil => rfl
  | cons p z ih => exact ih

private theorem paths {A Q : Type*} (M : NFA A Q) [∀ q a, DecidablePred (· ∈ M.step q a)]
    (initial s t : Q) (w : List A) : Nonempty (M.Path s t w) ↔
    ∃ z : List (A × Q), z.map Prod.fst = w ∧ (verifier M initial).evalFrom (some s) z = some t := by
  induction w generalizing s with
  | nil =>
    constructor
    · rintro ⟨p⟩; cases p; exact ⟨[],rfl,rfl⟩
    · rintro ⟨z,hz,ok⟩; have e : z = [] := List.map_eq_nil_iff.mp hz; subst z
      have e := Option.some.inj ok; subst t; exact ⟨.nil _⟩
  | cons a w ih =>
    constructor
    · rintro ⟨p⟩; cases p with
      | cons u _ _ _ _ h rest =>
        obtain ⟨z,hz,ok⟩ := (ih u).1 ⟨rest⟩
        refine ⟨(a,u)::z,by simp [hz],?_⟩
        change (verifier M initial).evalFrom (if u ∈ M.step s a then some u else none) z = _
        simpa [h] using ok
    · rintro ⟨z,hz,ok⟩; cases z with
      | nil => contradiction
      | cons p z =>
        obtain ⟨b,u⟩ := p; obtain ⟨rfl,hw⟩ := List.cons.inj hz
        change (verifier M initial).evalFrom (if u ∈ M.step s b then some u else none) z = _ at ok
        by_cases h : u ∈ M.step s b
        · obtain ⟨rest⟩ := (ih u).2 ⟨z,hw,by simpa [h] using ok⟩
          exact ⟨.cons _ _ _ _ _ h rest⟩
        · simp [h,dead] at ok

/-- **Accepted words are precisely projections of verified paired words.**
For a nondeterministic machine with singleton start $q$ and decidable transitions, its word
$w$ is accepted exactly when some paired word accepted by the verifier (a valid trajectory
ending in an accepting state) projects to $w$. Its second projection then has the same length
as $w$, which follows from the projection condition: there is one witness per symbol and no
additional end certificate.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
§4.2, p. 3, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This
proves the existential proof-tape interpretation with concrete successor choices. -/
theorem projection {A Q : Type*} (M : NFA A Q) [∀ q a, DecidablePred (· ∈ M.step q a)]
    (q : Q) (hs : M.start = {q}) (w : List A) : w ∈ M.accepts ↔
    ∃ z ∈ (verifier M q).accepts, z.map Prod.fst = w ∧ (z.map Prod.snd).length = w.length := by
  rw [NFA.accepts_iff_exists_path]; constructor
  · rintro ⟨s,h,t,ht,p⟩; rw [hs] at h; have e : s=q := h; subst s
    obtain ⟨z,hz,ok⟩ := (paths M q q t w).1 p
    exact ⟨z,⟨t,ht,ok⟩,hz,by simp [←hz]⟩
  · rintro ⟨z,⟨t,ht,ok⟩,hz,_⟩; exact ⟨q,by simp [hs],t,ht,(paths M q q t w).2 ⟨z,hz,ok⟩⟩

end RunWitness
