/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.IMP.SmallStep
public import CSLibExt.Security.InformationFlow.LowEquivalence
public import Cslib.Foundations.Semantics.LTS.Basic

/-!
# Attacker knowledge for programs with low events

The security policy `Γ : ℕ → Bool` assigns each IMP variable a level (`false` for low, `true`
for high). Release marks distinguish declassifying assignments from ordinary assignments in the
underlying IMP syntax. The marks follow existing IMP small steps, including loop unfolding.
Assignments to low variables emit their updated low projection, tagged as a release for a
marked assignment. High writes and control steps are silent. A whole program at `skip` emits a
final termination event and moves to a state with no next step.

**High-target convention.** If `Γ x = true`, `x := declassify(e)` evaluates `e` and updates `x`
in one silent step to `skip`, just like an ordinary high assignment. Figure 11's (S-DECL)
requires a low target, and its expression rules do not explicitly let (S-ASGN) evaluate
`declassify(e)`. The silent-write convention resolves that gap, as suggested by the (T-DECL)
case of the technical report's proof of Theorem 1 (Appendix A). A standalone high-target
`declassify` assignment therefore has the sole complete trace `[.terminate]`, and its initial
knowledge is the entire initial low class (all stores when every variable is high).

The IMP instance uses natural numbers, truncated subtraction, and Boolean guards; an arithmetic
guard from the source can be expressed as a Boolean test for nonzero. IMP's extra step when
unfolding a loop is silent. Timing and cryptographic primitives are not modelled.

The trace language contains the observations of terminating runs from a fixed initial low
class, and its prefixes are the admissible observations. The attacker knowledge at an
observation includes all stores in the class that produce the observation on a finite run
fragment, whether or not the run can terminate. Initial knowledge consists of the stores
that can terminate. Intersecting the two gives termination-insensitive knowledge, which at
the empty observation is exactly initial knowledge.

## References

* Aslan Askarov and Andrei Sabelfeld, *Gradual Release: Unifying Declassification, Encryption
  and Key Release Policies*, Proceedings of the 2007 IEEE Symposium on Security and Privacy,
  §2, Figure 1, “Semantics and low events” and “Knowledge”
  (<https://www.cs.cornell.edu/~aslan/askarov-sabelfeld-sp07.pdf>).
* Aslan Askarov and Andrei Sabelfeld, *Gradual Release: Unifying Declassification, Encryption
  and Key Release Policies*, Chalmers University of Technology technical report (2007),
  Appendix, Figure 11, especially (S-ASGN-L), (S-DECL) and (S-SEQ2)
  (<https://www.cs.cornell.edu/~aslan/sp07full.pdf>).
-/

@[expose] public section

namespace Cslib.Security.InformationFlow

/-- **Release marks on IMP commands.** For an IMP command `c`, `CommandMarks c` marks each
assignment in `c` independently: `.assign false` is an ordinary assignment and `.assign true`
is `x := declassify(e)`. No other part of the command is changed. See Askarov and Sabelfeld
(2007), §2, Figure 1. -/
inductive CommandMarks : IMP.Cmd → Type where
  | skip : CommandMarks .skip
  | assign {x : Nat} {e : IMP.AExp} (release : Bool) : CommandMarks (.assign x e)
  | seq {c d : IMP.Cmd} : CommandMarks c → CommandMarks d → CommandMarks (.seq c d)
  | ite {b : IMP.BExp} {c d : IMP.Cmd} :
      CommandMarks c → CommandMarks d → CommandMarks (.ite b c d)
  | while {b : IMP.BExp} {c : IMP.Cmd} : CommandMarks c → CommandMarks (.while b c)

/-- **Low events.** For an IMP security policy `Γ`, an assignment to a low variable records the
new values of all variables with `Γ x = false`: `.write` for an ordinary low write and `.release`
for a declassifying low write. High writes, including declassifying ones under the IMP
high-target convention, do not produce a low event. Termination produces `.terminate` with no
store payload. See Askarov and Sabelfeld (2007), §2, “Semantics and low events”, and the technical
report, Appendix, Figure 11. -/
inductive LowEvent (Γ : Nat → Bool) where
  | write (low : {x : Nat // Γ x = false} → Nat)
  | release (low : {x : Nat // Γ x = false} → Nat)
  | terminate

/-- **Low events along an IMP step.** `MarkedStep Γ h marks event marks'` refines an IMP step
`h` with source and target release marks and an optional low event. A low write emits the
updated low projection even if the value is unchanged, tagged according to the assignment's
mark. By the IMP high-target convention, a marked assignment to a high variable evaluates
its expression, updates the variable, and steps silently to `skip`, just like an ordinary high
assignment. This resolves the missing high-target `declassify` case in Figure 11 of Askarov and
Sabelfeld's technical report (2007); see also Appendix A, Theorem 1, case (T-DECL).
A step in the first command of a sequence propagates its event; every other control step is
silent. Unfolding a loop copies its marks to the unrolled body and the residual loop. A finishing
`skip` is handled separately, not by an IMP command step. -/
inductive MarkedStep (Γ : Nat → Bool) :
    {c d : IMP.Cmd} → {s t : IMP.State} → IMP.Step (c, s) (d, t) →
      CommandMarks c → Option (LowEvent Γ) → CommandMarks d → Prop where
  | assign (s : IMP.State) (x : Nat) (e : IMP.AExp) (release : Bool) :
      MarkedStep Γ (IMP.Step.assign s x e) (.assign release)
        (if Γ x = false then
          let low := fun y : {y : Nat // Γ y = false} => Function.update s x (e.eval s) y.val
          some (if release then .release low else .write low)
        else none) .skip
  | seqSkip {d : IMP.Cmd} (s : IMP.State) (m : CommandMarks d) :
      MarkedStep Γ (IMP.Step.seqSkip d s) (.seq .skip m) none m
  | seqStep {c c' d : IMP.Cmd} {s t : IMP.State} {h : IMP.Step (c, s) (c', t)}
      {m : CommandMarks c} {m' : CommandMarks c'} {event : Option (LowEvent Γ)}
      (hm : MarkedStep Γ h m event m') (n : CommandMarks d) :
      MarkedStep Γ (IMP.Step.seqStep h) (.seq m n) event (.seq m' n)
  | iteTrue {b : IMP.BExp} {c d : IMP.Cmd} {s : IMP.State} (h : b.eval s = true)
      (m : CommandMarks c) (n : CommandMarks d) :
      MarkedStep Γ (IMP.Step.iteTrue h) (.ite m n) none m
  | iteFalse {b : IMP.BExp} {c d : IMP.Cmd} {s : IMP.State} (h : b.eval s = false)
      (m : CommandMarks c) (n : CommandMarks d) :
      MarkedStep Γ (IMP.Step.iteFalse h) (.ite m n) none n
  | whileStep (b : IMP.BExp) {c : IMP.Cmd} (s : IMP.State) (m : CommandMarks c) :
      MarkedStep Γ (IMP.Step.whileStep b c s) (.while m) none (.ite (.seq m (.while m)) .skip)

/-- **Configurations for low-event runs.** A running configuration contains a marked IMP
command (which may be `skip`) and a store. A terminated configuration contains only the final
store. -/
inductive ObservationConfig where
  | running {c : IMP.Cmd} (marks : CommandMarks c) (store : IMP.State)
  | terminated (store : IMP.State)

/-- **Low-event transition system.** Running configurations follow `MarkedStep` (`none` means
a silent step). A top-level `skip` emits `.terminate` and moves to the terminated configuration
with the same store. No transition leaves a terminated configuration; a `skip` in a sequence
is handled by a silent IMP step instead. See Askarov and Sabelfeld (2007), §2, and the technical
report, Appendix, Figure 11. -/
def observationLTS (Γ : Nat → Bool) : LTS ObservationConfig (Option (LowEvent Γ)) where
  Tr
    | .running (c := c) marks s, event, .running (c := d) marks' t =>
        ∃ h : IMP.Step (c, s) (d, t), MarkedStep Γ h marks event marks'
    | .running .skip s, event, .terminated t => event = some .terminate ∧ s = t
    | _, _, _ => False

/-- **Finite run with a low trace.** `Emits Γ q trace q'` means a finite sequence of zero or
more steps of `observationLTS Γ` goes from `q` to `q'` with `trace` as its labels in order after
omitting silent steps. The final configuration may be running or terminated. See Askarov and
Sabelfeld (2007), §2, “Semantics and low events”. -/
def Emits (Γ : Nat → Bool) (q : ObservationConfig) (trace : List (LowEvent Γ))
    (q' : ObservationConfig) : Prop :=
  ∃ labels, (observationLTS Γ).MTr q labels q' ∧ labels.filterMap id = trace

variable {c : IMP.Cmd}

/-- **Terminating trace language.** For policy `Γ`, marked command `marks` and representative
store `low₀`, $L(c, M^0_L)$ consists of the low traces of finite runs from initial stores agreeing
with `low₀` at every low variable to any terminated store. Every such trace includes a final
termination event. Under the IMP high-target convention, a standalone declassifying assignment
to a high variable has the singleton trace `[.terminate]` as its only complete trace, not an
empty trace language from a stuck command. See Askarov and Sabelfeld (2007), §2, “Knowledge”. -/
def traceLanguage (Γ : Nat → Bool) (marks : CommandMarks c) (low₀ : IMP.State) :
    Set (List (LowEvent Γ)) :=
  {trace | ∃ initial final, LowEquiv Γ false initial low₀ ∧
    Emits Γ (.running marks initial) trace (.terminated final)}

/-- **Admissible observations.** Under policy `Γ` and with marked command `marks` and initial
low projection represented by `low₀`, an observation belongs to $\hat L(c, M^0_L)$ if it is a
prefix of some trace in `traceLanguage Γ marks low₀`. Full traces count as prefixes; the empty
observation qualifies exactly when the language is nonempty. See Askarov and Sabelfeld
(2007), §2, “Knowledge”. -/
def AdmissibleObservation (Γ : Nat → Bool) (marks : CommandMarks c) (low₀ : IMP.State)
    (trace : List (LowEvent Γ)) : Prop :=
  ∃ complete ∈ traceLanguage Γ marks low₀, trace <+: complete

/-- **Attacker knowledge for programs with low events.** For policy `Γ`, marked IMP command
`marks`, representative store `low₀` of the observed initial low projection $M^0_L$, and low
trace $\vec\ell$, the set $k(c,M^0_L,\vec\ell)$ consists of the initial stores agreeing with
`low₀` at every low variable and admitting a finite run emitting exactly $\vec\ell$, to either
a running or a terminated configuration. The empty trace is emitted by the zero-step run,
so at that trace the set is the whole initial low class. The source uses the set on admissible
observations; the formula here is total on finite lists, without requiring that the observed
trace extend to termination. A smaller set means more knowledge. See Askarov and Sabelfeld
(2007), §2, “Knowledge”. -/
def attackerKnowledge (Γ : Nat → Bool) (marks : CommandMarks c) (low₀ : IMP.State)
    (trace : List (LowEvent Γ)) : Set IMP.State :=
  {initial | LowEquiv Γ false initial low₀ ∧ ∃ q, Emits Γ (.running marks initial) trace q}

/-- **Initial knowledge.** For policy `Γ`, marked command `marks` and an initial low projection
represented by `low₀`, $k(c,M^0_L)$ consists of initial stores agreeing with `low₀` on every low
variable from which the command has a finite run to some terminated store, with any low trace.
Under the IMP high-target convention, a standalone declassifying assignment to a high variable
terminates from every store, so its initial knowledge is the whole initial low class.
See Askarov and Sabelfeld (2007), §2, “Knowledge”. -/
def initialKnowledge (Γ : Nat → Bool) (marks : CommandMarks c) (low₀ : IMP.State) : Set IMP.State :=
  {initial | LowEquiv Γ false initial low₀ ∧ ∃ final trace,
    Emits Γ (.running marks initial) trace (.terminated final)}

/-- **Termination-insensitive knowledge.** For policy `Γ`, marked command `marks`, an initial
low projection represented by `low₀` and a trace $\vec\ell$, $k_\downarrow(c,M^0_L,\vec\ell)$
is the intersection of the attacker knowledge for $\vec\ell$ and initial knowledge. A store
must admit both the observed fragment and a terminating run. The formula is defined for all
finite lists; at the empty observation it gives initial knowledge. See Askarov and Sabelfeld
(2007), §2, “Knowledge” and Proposition 1's empty-prefix convention. -/
def terminationInsensitiveKnowledge (Γ : Nat → Bool) (marks : CommandMarks c) (low₀ : IMP.State)
    (trace : List (LowEvent Γ)) : Set IMP.State :=
  attackerKnowledge Γ marks low₀ trace ∩ initialKnowledge Γ marks low₀

namespace ObservationConfig

/- Running-to-running transitions refine one IMP step. -/
theorem tr_running_iff {Γ : Nat → Bool} {c d : IMP.Cmd} {m : CommandMarks c}
    {n : CommandMarks d} {s t : IMP.State} {event : Option (LowEvent Γ)} :
    (observationLTS Γ).Tr (.running m s) event (.running n t) ↔
      ∃ h : IMP.Step (c, s) (d, t), MarkedStep Γ h m event n := Iff.rfl

/-- **Assignment transition.** An IMP assignment evaluates `e` in the input store `s`, updates
`x`, and steps to `skip`. It emits the updated low projection if `Γ x = false`, using the
release label if the assignment is marked. A write to a high variable is silent. -/
theorem tr_assign (Γ : Nat → Bool) (s : IMP.State) (x : Nat) (e : IMP.AExp) (release : Bool) :
    let t := Function.update s x (e.eval s)
    let low := fun y : {y : Nat // Γ y = false} => t y.val
    (observationLTS Γ).Tr (.running (.assign (x := x) (e := e) release) s)
      (if Γ x = false then some (if release then .release low else .write low) else none)
      (.running .skip t) :=
  tr_running_iff.mpr ⟨IMP.Step.assign s x e, MarkedStep.assign s x e release⟩

/-- **Transitions into a terminated configuration.** For policy `Γ`, marked IMP command `m`,
stores `s` and `t`, and an optional event, a running configuration can step to `.terminated t`
exactly when its command is `skip`, the event is `.terminate`, and the store is unchanged. -/
theorem tr_terminated_iff {Γ : Nat → Bool} {c : IMP.Cmd} {m : CommandMarks c}
    {s t : IMP.State} {event : Option (LowEvent Γ)} :
    (observationLTS Γ).Tr (.running m s) event (.terminated t) ↔
      c = .skip ∧ event = some .terminate ∧ s = t := by
  cases m <;> simp [observationLTS]

/-- **Completed configurations are terminal.** For any policy `Γ` and store `s`, the terminated
configuration has no outgoing transition, silent or otherwise. -/
theorem terminated_isTerminal (Γ : Nat → Bool) (s : IMP.State) :
    (observationLTS Γ).IsTerminal (.terminated s) :=
  fun _ q h => by cases q <;> exact h

end ObservationConfig

/- Finite runs present their low trace by filtering out silent labels. -/
theorem emits_iff {Γ : Nat → Bool} {q q' : ObservationConfig} {trace : List (LowEvent Γ)} :
    Emits Γ q trace q' ↔
      ∃ labels, (observationLTS Γ).MTr q labels q' ∧ labels.filterMap id = trace := Iff.rfl

/- Membership in the terminating trace language requires an initial store in the given low class. -/
theorem mem_traceLanguage_iff {Γ : Nat → Bool} {marks : CommandMarks c} {low₀ : IMP.State}
    {trace : List (LowEvent Γ)} :
    trace ∈ traceLanguage Γ marks low₀ ↔ ∃ initial final, LowEquiv Γ false initial low₀ ∧
      Emits Γ (.running marks initial) trace (.terminated final) := Iff.rfl

/- An admissible observation is a prefix of a complete trace. -/
theorem admissibleObservation_iff {Γ : Nat → Bool} {marks : CommandMarks c} {low₀ : IMP.State}
    {trace : List (LowEvent Γ)} :
    AdmissibleObservation Γ marks low₀ trace ↔
      ∃ complete ∈ traceLanguage Γ marks low₀, trace <+: complete := Iff.rfl

/- Raw knowledge imposes the low-equivalence and finite-fragment conditions. -/
theorem mem_attackerKnowledge_iff {Γ : Nat → Bool} {marks : CommandMarks c}
    {low₀ initial : IMP.State} {trace : List (LowEvent Γ)} :
    initial ∈ attackerKnowledge Γ marks low₀ trace ↔
      LowEquiv Γ false initial low₀ ∧ ∃ q, Emits Γ (.running marks initial) trace q := Iff.rfl

/- Membership in initial knowledge requires a terminating run. -/
theorem mem_initialKnowledge_iff {Γ : Nat → Bool} {marks : CommandMarks c}
    {low₀ initial : IMP.State} :
    initial ∈ initialKnowledge Γ marks low₀ ↔ LowEquiv Γ false initial low₀ ∧ ∃ final trace,
      Emits Γ (.running marks initial) trace (.terminated final) := Iff.rfl

/- Termination-insensitive knowledge combines raw knowledge with initial knowledge. -/
theorem mem_terminationInsensitiveKnowledge_iff {Γ : Nat → Bool} {marks : CommandMarks c}
    {low₀ initial : IMP.State} {trace : List (LowEvent Γ)} :
    initial ∈ terminationInsensitiveKnowledge Γ marks low₀ trace ↔
      initial ∈ attackerKnowledge Γ marks low₀ trace ∧ initial ∈ initialKnowledge Γ marks low₀ :=
  Iff.rfl

/-- **Knowledge at the empty observation.** For every policy, marked command and initial low
projection, termination-insensitive knowledge at the empty trace is initial knowledge: each
initial store admits the zero-step run. See Askarov and Sabelfeld (2007), §2, Proposition 1. -/
@[simp] theorem terminationInsensitiveKnowledge_nil (Γ : Nat → Bool) (marks : CommandMarks c)
    (low₀ : IMP.State) :
    terminationInsensitiveKnowledge Γ marks low₀ [] = initialKnowledge Γ marks low₀ := by
  ext initial
  exact ⟨fun h => h.2, fun h => ⟨⟨h.1, _, [], .refl, rfl⟩, h⟩⟩

end Cslib.Security.InformationFlow
