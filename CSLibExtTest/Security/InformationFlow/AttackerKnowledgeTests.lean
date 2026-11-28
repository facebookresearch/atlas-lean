/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.IMP.Equivalence
import CSLibExt.Security.InformationFlow.AttackerKnowledge

/-! Regression tests for low-event runs and the knowledge sets computed from them. -/

namespace Cslib.Security.InformationFlow.Tests

private def policy (x : Nat) : Bool := x != 0

private def store (low high : Nat) : IMP.State := fun x => if x = 0 then low else high

private def publicValue (value : Nat) : {x : Nat // policy x = false} → Nat := fun _ => value

private theorem lowProjection_eq (s : IMP.State) :
    (fun x : {x : Nat // policy x = false} => s x.val) = publicValue (s 0) := by
  funext x
  have hx : x.val = 0 := by simpa [policy] using x.property
  simp [publicValue, hx]

private theorem lowEquiv_store (s t : IMP.State) : LowEquiv policy false s t ↔ s 0 = t 0 := by
  change LowEquiv policy (⊥ : Bool) s t ↔ _
  rw [lowEquiv_bot_iff]
  constructor
  · exact fun h => h 0 (by decide)
  · intro h x hx
    change policy x = false at hx
    have hx' : x = 0 := by simpa [policy] using hx
    simpa [hx'] using h

/-! ### Single steps and traces -/

-- A marked high write really changes the high store, but has no visible event.
example : (observationLTS policy).Tr
    (.running (c := .assign 1 (.const 7)) (.assign true) (store 0 0)) none
    (.running .skip (Function.update (store 0 0) 1 7)) :=
  ⟨.assign _ _ _, .assign _ _ _ _⟩

-- The low assignment writes the existing value and still emits the entire low projection.
private theorem same_write_step (s : IMP.State) : (observationLTS policy).Tr
    (.running (c := .assign 0 (.var 0)) (.assign false) s) (some (.write (publicValue (s 0))))
    (.running .skip (Function.update s 0 (s 0))) := by
  refine ⟨.assign _ _ _, ?_⟩
  have h := MarkedStep.assign (Γ := policy) s 0 (.var 0) false
  have hevent : (fun x : {x : Nat // policy x = false} =>
      Function.update s 0 (s 0) x.val) = publicValue (s 0) := by
    rw [lowProjection_eq]
    simp
  simpa only [IMP.AExp.eval_var, show policy 0 = false by rfl, ite_true, Bool.false_eq_true,
    ite_false, hevent] using h

example : Emits policy (.running (c := .assign 0 (.var 0)) (.assign false) (store 4 7))
    [.write (publicValue 4)] (.running .skip (Function.update (store 4 7) 0 4)) :=
  ⟨[some (.write (publicValue 4))], LTS.MTr.single _ (same_write_step _), rfl⟩

-- The write uses the new low value, and the mark produces `.release` rather than `.write`.
example : (observationLTS policy).Tr
    (.running (c := .assign 0 (.var 1)) (.assign true) (store 4 7))
    (some (.release (publicValue 7))) (.running .skip (Function.update (store 4 7) 0 7)) := by
  refine ⟨.assign _ _ _, ?_⟩
  have h := MarkedStep.assign (Γ := policy) (store 4 7) 0 (.var 1) true
  simp only [IMP.AExp.eval_var, show policy 0 = false by rfl, ite_true, lowProjection_eq,
    Function.update_self] at h
  exact h

-- `skip; skip` first steps silently and emits termination only on the next step.
example (s : IMP.State) :
    Emits policy (.running (.seq .skip .skip) s) [.terminate] (.terminated s) := by
  refine ⟨[none, some .terminate], ?_, rfl⟩
  refine LTS.MTr.stepL (s2 := .running .skip s) ?_ ?_
  · exact ⟨.seqSkip _ _, .seqSkip _ _⟩
  · exact LTS.MTr.single _ ⟨rfl, rfl⟩

example (s t : IMP.State) (label : Option (LowEvent policy)) :
    ¬ (observationLTS policy).Tr (.running (.seq .skip .skip) s) label (.terminated t) :=
  fun h => h

example (s : IMP.State) (q : ObservationConfig) (event : LowEvent policy)
    (more : List (LowEvent policy)) : ¬ Emits policy (.terminated s) (event :: more) q := by
  rintro ⟨labels, h, htrace⟩
  cases h with
  | refl => cases htrace
  | stepL hstep _ => exact hstep

private theorem skip_complete_trace {s t : IMP.State} {trace : List (LowEvent policy)}
    (h : Emits policy (.running .skip s) trace (.terminated t)) : trace = [.terminate] := by
  obtain ⟨labels, hrun, rfl⟩ := h
  cases hrun with
  | stepL hstep hrest =>
    rename_i event q rest
    cases q with
    | running m u =>
      obtain ⟨himp, _⟩ := hstep
      exact (IMP.Step.skip_not_step himp).elim
    | terminated u =>
      obtain ⟨hevent, _⟩ := hstep
      subst event
      cases hrest with
      | refl => rfl
      | stepL hnext _ => exact hnext.elim

-- The empty observation is a prefix, but not itself a complete trace of `skip`.
example (s : IMP.State) : [] ∉ traceLanguage policy .skip s := by
  rintro ⟨_, _, _, h⟩
  cases skip_complete_trace h

example (s : IMP.State) : ¬ AdmissibleObservation policy .skip s [.write (publicValue 0)] := by
  rintro ⟨_, ⟨_, _, _, h⟩, ⟨_, hp⟩⟩
  rw [skip_complete_trace h] at hp
  cases hp

/-! ### Attacker knowledge with a silent divergent branch -/

-- Both cases make the same low write. Only a zero secret selects the terminating branch.
private def loop : IMP.Cmd := .while (.truth true) .skip
private def branch : IMP.Cmd := .ite (.eq (.var 1) (.const 0)) .skip loop
private def branchMarks : CommandMarks branch := .ite .skip (.while .skip)
private def program : IMP.Cmd := .seq (.assign 0 (.var 0)) branch
private def programMarks : CommandMarks program := .seq (.assign false) branchMarks

private def updated (s : IMP.State) : IMP.State := Function.update s 0 (s 0)

-- The loop really can cycle silently; it is not a stuck configuration.
example (s : IMP.State) : (observationLTS policy).MTr
    (.running (c := loop) (.while .skip) s) [none, none, none]
    (.running (c := loop) (.while .skip) s) := by
  refine LTS.MTr.stepL (s2 :=
    .running (c := .ite (.truth true) (.seq .skip loop) .skip)
      (.ite (.seq .skip (.while .skip)) .skip) s) ?_ ?_
  · exact ⟨.whileStep _ _ _, .whileStep _ _ _⟩
  · refine LTS.MTr.stepL (s2 := .running (.seq .skip (.while (b := .truth true) .skip)) s) ?_ ?_
    · exact ⟨.iteTrue rfl, .iteTrue rfl _ _⟩
    · exact LTS.MTr.single _ ⟨.seqSkip _ _, .seqSkip _ _⟩

private theorem write_prefix (s : IMP.State) : (observationLTS policy).MTr
    (.running programMarks s) [some (.write (publicValue (s 0))), none]
    (.running branchMarks (updated s)) := by
  obtain ⟨h, hm⟩ := same_write_step s
  refine LTS.MTr.stepL (s2 := .running (.seq .skip branchMarks) (updated s)) ?_ ?_
  · exact ⟨.seqStep h, .seqStep hm branchMarks⟩
  · exact LTS.MTr.single _ ⟨.seqSkip _ _, .seqSkip _ _⟩

private theorem finishes (s : IMP.State) (hs : s 1 = 0) :
    Emits policy (.running programMarks s) [.write (publicValue (s 0)), .terminate]
      (.terminated (updated s)) := by
  have hb : (IMP.BExp.eq (.var 1) (.const 0)).eval (updated s) = true := by
    simpa [updated, Function.update_of_ne (by decide : (1 : Nat) ≠ 0)] using hs
  refine ⟨[some (.write (publicValue (s 0))), none, none, some .terminate], ?_, rfl⟩
  refine (write_prefix s).comp _ ?_
  refine LTS.MTr.stepL (s2 := .running .skip (updated s)) ?_ ?_
  · exact ⟨.iteTrue hb, .iteTrue hb .skip (.while .skip)⟩
  · exact LTS.MTr.single _ ⟨rfl, rfl⟩

-- Forget the release marks to check nontermination against the unlabelled IMP semantics.
private def erase : ObservationConfig → IMP.Config
  | .running (c := c) _ s => (c, s)
  | .terminated s => (.skip, s)

private theorem erase_step {q q' : ObservationConfig} {label : Option (LowEvent policy)}
    (h : (observationLTS policy).Tr q label q') : IMP.Steps (erase q) (erase q') := by
  cases q with
  | terminated s => exact h.elim
  | running m s =>
    cases q' with
    | running n t =>
      obtain ⟨hs, _⟩ := h
      exact IMP.Steps.single hs
    | terminated t =>
      cases m with
      | skip =>
        obtain ⟨_, rfl⟩ := h
        exact .refl
      | assign | seq | ite | «while» => exact h.elim

private theorem erase_run {q q' : ObservationConfig} {labels : List (Option (LowEvent policy))}
    (h : (observationLTS policy).MTr q labels q') : IMP.Steps (erase q) (erase q') := by
  induction h with
  | refl => exact .refl
  | stepL hstep _ ih => exact (erase_step hstep).trans ih

private theorem loop_not_bigStep {c : IMP.Cmd} {s t : IMP.State} (h : IMP.BigStep c s t)
    (hc : c = loop) : False := by
  induction h with
  | whileFalse hb => cases hc; simp at hb
  | whileTrue _ _ _ _ ih => exact ih hc
  | skip | assign | seq | iteTrue | iteFalse => cases hc

private theorem does_not_finish (s : IMP.State) (hs : s 1 ≠ 0) (trace : List (LowEvent policy))
    (t : IMP.State) : ¬ Emits policy (.running programMarks s) trace (.terminated t) := by
  rintro ⟨_, h, _⟩
  have hterm : IMP.Terminates program s t := erase_run h
  obtain ⟨m, hm, hbranch⟩ := IMP.BigStep.seq_iff.mp (.of_terminates hterm)
  have hupdate : m = updated s := IMP.BigStep.assign_iff.mp hm
  subst m
  rcases IMP.BigStep.ite_iff.mp hbranch with ⟨hg, _⟩ | ⟨_, hloop⟩
  · exact hs (by simpa [updated, Function.update_of_ne (by decide : (1 : Nat) ≠ 0)] using hg)
  · exact loop_not_bigStep hloop rfl

-- The complete trace belongs to the language, and its proper and full prefixes are admissible.
private def low₀ := store 0 0

private theorem complete_trace : [.write (publicValue 0), .terminate] ∈
    traceLanguage policy programMarks low₀ :=
  ⟨low₀, updated low₀, LowEquiv.refl _ _ _, finishes low₀ rfl⟩

example : [.write (publicValue 0), .terminate] ∈ traceLanguage policy programMarks low₀ :=
  complete_trace

example : AdmissibleObservation policy programMarks low₀ [] ∧
    AdmissibleObservation policy programMarks low₀ [.write (publicValue 0)] ∧
    AdmissibleObservation policy programMarks low₀ [.write (publicValue 0), .terminate] :=
  ⟨⟨_, complete_trace, ⟨_, rfl⟩⟩, ⟨_, complete_trace, ⟨[.terminate], rfl⟩⟩,
    ⟨_, complete_trace, ⟨[], rfl⟩⟩⟩

-- At the empty observation, every input with public value zero is a raw candidate.
example (s : IMP.State) : s ∈ attackerKnowledge policy programMarks low₀ [] ↔ s 0 = 0 := by
  constructor
  · intro h
    exact lowEquiv_store s low₀ |>.mp h.1
  · intro hs
    exact ⟨(lowEquiv_store s low₀).mpr hs, _, [], .refl, rfl⟩

-- Independently check exact initial knowledge: the public value and the secret must both be zero.
private theorem initial_membership (s : IMP.State) :
    s ∈ initialKnowledge policy programMarks low₀ ↔ s 0 = 0 ∧ s 1 = 0 := by
  constructor
  · rintro ⟨hLow, t, trace, h⟩
    exact ⟨(lowEquiv_store s low₀).mp hLow, by_contra fun hs => does_not_finish s hs trace t h⟩
  · rintro ⟨hLow, hs⟩
    exact ⟨(lowEquiv_store s low₀).mpr hLow, _, _, finishes s hs⟩

example (s : IMP.State) : s ∈ terminationInsensitiveKnowledge policy programMarks low₀ [] ↔
    s 0 = 0 ∧ s 1 = 0 := by
  constructor
  · intro h
    exact (initial_membership s).mp h.2
  · intro hs
    have h₀ := (initial_membership s).mpr hs
    exact ⟨⟨h₀.1, _, [], .refl, rfl⟩, h₀⟩

-- A divergent input can generate a nonempty admissible observation and still be excluded
-- by termination-insensitive knowledge, at both the empty and nonempty observations.
example : store 0 1 ∈ attackerKnowledge policy programMarks low₀ [.write (publicValue 0)] ∧
    store 0 1 ∉ terminationInsensitiveKnowledge policy programMarks low₀ [] ∧
    store 0 1 ∉ terminationInsensitiveKnowledge policy programMarks low₀ [.write (publicValue 0)] := by
  refine ⟨⟨(lowEquiv_store _ _).mpr rfl, _, _, write_prefix (store 0 1), rfl⟩, ?_, ?_⟩
  · intro h
    exact (by decide : (1 : Nat) ≠ 0) ((initial_membership _).mp h.2).2
  · intro h
    exact (by decide : (1 : Nat) ≠ 0) ((initial_membership _).mp h.2).2

-- A client simplifies the knowledge set before using it in another set expression.
example : terminationInsensitiveKnowledge policy programMarks low₀ [] ∪ {store 0 1} =
    initialKnowledge policy programMarks low₀ ∪ {store 0 1} := by
  rw [terminationInsensitiveKnowledge_nil]

end Cslib.Security.InformationFlow.Tests
