/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.ProgramBehaviors
public import CSLibExt.Security.SecureCompilation.Basic

/-!
# Notions of semantic preservation

Which observations must source and target programs share? The answer depends on whose
behaviors are quantified over and on whether safety restricts a *program* or a *behavior*.
`profile` constructs the seven properties from whole-program semantics; it does not require
that compilation satisfy any of them. Bisimulation here means equality of observations,
not the existence of a bisimulation relation between execution states.

Source: Xavier Leroy, *A formally verified compiler back-end*,
<https://xavierleroy.org/publi/compcert-backend.pdf>,
Journal of Automated Reasoning 43 (2009), §2.1, Definitions 1–7 and Figure 2;
§§3.4–3.5 for the observations. Leroy assumes every program has at least one behavior.
We use this assumption only on the arrows that need a witness.
-/

@[expose] public section

namespace Cslib.Languages.SemanticPreservation

open Cslib.Security.SecureCompilation

/-- The seven comparison questions. A specification is supplied individually and excludes wrong
behaviors. The fields are propositions to investigate, not proofs that a transformation is sound. -/
structure Profile {Obs : Type*} (wrong : Set Obs) where
  bisimulation : Prop
  backward : Prop
  safeBackward : Prop
  forward : Prop
  safeForward : Prop
  preservesSpec : {p : Set Obs // p ⊆ wrongᶜ} → Prop
  preservesSafety : Prop

/-- **Notions of semantic preservation.** Compare the behavior sets of programs in two
possibly different languages over common observations. Equality and the two inclusions compare
all behaviors. Safe backward inclusion assumes the *entire source* avoids `wrong`; safe forward
inclusion transports each *individual source behavior* outside `wrong`. Preservation of a given
wrong-excluding specification transports satisfaction of that set, and preservation of safety
transports satisfaction of the complement of `wrong`. -/
def profile {Src Tgt Obs : Type*} (S : Src → Set Obs) (T : Tgt → Set Obs)
    (s : Src) (t : Tgt) (wrong : Set Obs) : Profile wrong where
  bisimulation := S s = T t
  backward := T t ⊆ S s
  safeBackward := S s ⊆ wrongᶜ → T t ⊆ S s
  forward := S s ⊆ T t
  safeForward := S s \ wrong ⊆ T t
  preservesSpec p := S s ⊆ p.val → T t ⊆ p.val
  preservesSafety := S s ⊆ wrongᶜ → T t ⊆ wrongᶜ

section Laws

variable {Src Tgt Obs : Type*} {S : Src → Set Obs} {T : Tgt → Set Obs}
  {s : Src} {t : Tgt} {wrong : Set Obs}

local notation "Q" => profile S T s t wrong

/-- Observational equality is exactly the conjunction of the two unrestricted simulations. -/
theorem bisimulation_iff : (Q).bisimulation ↔ (Q).forward ∧ (Q).backward :=
  ⟨fun h => ⟨h.le, h.ge⟩, fun ⟨f, b⟩ => Set.Subset.antisymm f b⟩

/-- Unrestricted backward inclusion applies in particular to a safe source. -/
theorem safeBackward_of_backward (h : (Q).backward) : (Q).safeBackward := fun _ => h

/-- Unrestricted forward inclusion transports every non-wrong source behavior. -/
theorem safeForward_of_forward (h : (Q).forward) : (Q).safeForward := fun _ hb => h hb.1

private theorem reverse_subset {a b : Set Obs} (ha : a.Nonempty) (hb : b.Subsingleton)
    (h : a ⊆ b) : b ⊆ a := by
  obtain ⟨x, hx⟩ := ha
  intro y hy
  exact hb (h hx) hy ▸ hx

/-- If the source has a behavior and the target has at most one, forward inclusion `S s ⊆ T t`
gives backward inclusion `T t ⊆ S s`: a transported source behavior is the only target behavior. -/
theorem backward_of_forward_of_source_nonempty_of_target_subsingleton (hs : (S s).Nonempty)
    (ht : (T t).Subsingleton) (h : (Q).forward) : (Q).backward := reverse_subset hs ht h

/-- If the target has a behavior and the source has at most one, backward inclusion `T t ⊆ S s`
gives forward inclusion `S s ⊆ T t`: a target behavior is the only source behavior. -/
theorem forward_of_backward_of_target_nonempty_of_source_subsingleton (ht : (T t).Nonempty)
    (hs : (S s).Subsingleton) (h : (Q).backward) : (Q).forward := reverse_subset ht hs h

/-- If the source has a behavior and the target has at most one, safe forward inclusion gives safe
backward inclusion: when the source avoids `wrong`, `T t ⊆ S s`, because a transported source
behavior is the only target behavior. -/
theorem safeBackward_of_safeForward_of_source_nonempty_of_target_subsingleton
    (hs : (S s).Nonempty) (ht : (T t).Subsingleton)
    (h : (Q).safeForward) : (Q).safeBackward := by
  intro safe
  exact reverse_subset hs ht fun _ hx => h ⟨hx, safe hx⟩

/-- If the target has a behavior and the source has at most one, safe backward inclusion gives
safe forward inclusion `S s \ wrong ⊆ T t`: a non-wrong source behavior shows that the whole source
avoids `wrong`, and a target behavior is then the only source behavior. -/
theorem safeForward_of_safeBackward_of_target_nonempty_of_source_subsingleton
    (ht : (T t).Nonempty) (hs : (S s).Subsingleton)
    (h : (Q).safeBackward) : (Q).safeForward := by
  rintro x ⟨hx, good⟩
  have safe : S s ⊆ wrongᶜ := fun _ hy => hs hx hy ▸ good
  exact reverse_subset ht hs (h safe) hx

/-- Safe backward inclusion transports any supplied wrong-excluding specification. -/
theorem preservesSpec_of_safeBackward (h : (Q).safeBackward) (p : {a : Set Obs // a ⊆ wrongᶜ}) :
    (Q).preservesSpec p := fun sat => (h (sat.trans p.property)).trans sat

/-- Requiring transport for *every* admissible specification recovers safe backward inclusion:
use the safe source's own behavior set as the specification. -/
theorem safeBackward_iff_forall_spec : (Q).safeBackward ↔ ∀ p, (Q).preservesSpec p := by
  refine ⟨fun h p => preservesSpec_of_safeBackward h p, ?_⟩
  intro h safe
  exact h ⟨S s, safe⟩ (fun _ hx => hx)

/-- Safety is the particular specification allowing exactly the observations outside `wrong`. -/
theorem preservesSafety_iff : (Q).preservesSafety ↔ (Q).preservesSpec ⟨wrongᶜ, fun _ hx => hx⟩ :=
  Iff.rfl

/-- In particular, safe backward inclusion preserves safety, even for empty behavior sets. -/
theorem preservesSafety_of_safeBackward (h : (Q).safeBackward) : (Q).preservesSafety :=
  fun safe => (h safe).trans safe

end Laws

/-- Four observable cases using the existing trace carrier. A present outcome is a normal
return, `none` marks going wrong, and divergence (finite or infinite trace) has no outcome. -/
abbrev Observation (Event Result : Type*) := Trace Event (Option Result)

/-- Only a finite trace ending in the wrong marker goes wrong; silent divergence does not. -/
def wrongObservations {Event Result : Type*} : Set (Observation Event Result) :=
  {b | match b with
    | .terminated _ none => True
    | _ => False}

section Legacy

open ProgramBehaviors OperationalSemantics

variable {Label Config : Type*}

/-- Embed the three operational behaviors. This semantics has neither a separate result value
(hence `Unit`) nor silently divergent observations. -/
def observe : Behavior Label → Observation Label Unit
  | .terminates xs => .terminated xs (some ())
  | .reacts stream => .infinite stream.get
  | .goesWrong xs => .terminated xs none

/-- The embedding loses no trace information or distinction between the three behaviors. -/
theorem observe_injective : Function.Injective (observe (Label := Label)) := by
  rintro (xs | stream | xs) (ys | stream' | ys) h <;> try solve | simp_all [observe]
  exact congrArg Behavior.reacts (DFunLike.coe_injective (Trace.infinite.inj h))

/-- No silently divergent trace is representable by the operational behavior embedding. -/
theorem observe_ne_diverged (b : Behavior Label) (xs : List Label) : observe b ≠ .diverged xs := by
  cases b <;> simp [observe]

/-- Whole-program semantics on the common trace carrier induced by the operational model. -/
def observedBeh (sem : OpSem Config Label) (c : Config) : Set (Observation Label Unit) :=
  observe '' Beh sem c

/-- Unlike an arbitrary language's behavior set, each operational configuration has a witness. -/
theorem observedBeh_nonempty (sem : OpSem Config Label) (c : Config) :
    (observedBeh sem c).Nonempty := (exists_behavior sem c).image observe

/-- Avoiding wrong observations is exactly the operational condition of never reaching a stuck
configuration. -/
theorem observedBeh_safe_iff (sem : OpSem Config Label) (c : Config) :
    observedBeh sem c ⊆ wrongObservationsᶜ ↔ sem.Safe c := by
  constructor
  · intro h d steps stuck
    obtain ⟨xs, path⟩ := steps
    have mem := (goesWrong_mem_iff sem).2 ⟨d, path, stuck⟩
    exact h (Set.mem_image_of_mem observe mem) trivial
  · rintro h _ ⟨b, hb, rfl⟩
    cases b with
    | terminates xs => exact id
    | reacts f => exact id
    | goesWrong xs =>
      obtain ⟨d, path, stuck⟩ := (goesWrong_mem_iff sem).1 hb
      exact (h d ⟨xs, path⟩ stuck).elim

variable (S T : OpSem Config Label) (s t : Config)

/-- The homogeneous `Preserves1` is observational equality after embedding. -/
theorem bisimulation_iff_preserves1 :
    (profile (observedBeh S) (observedBeh T) s t wrongObservations).bisimulation ↔
      Preserves1 S T s t := Set.image_eq_image observe_injective

/-- The homogeneous `Preserves2` corresponds to Definition 3 (safe backward inclusion),
not Definition 2 (unrestricted backward inclusion). -/
theorem safeBackward_iff_preserves2 :
    (profile (observedBeh S) (observedBeh T) s t wrongObservations).safeBackward ↔
      Preserves2 S T s t := by
  change (observedBeh S s ⊆ wrongObservationsᶜ → observe '' Beh T t ⊆ observe '' Beh S s) ↔ _
  rw [observedBeh_safe_iff, Set.image_subset_image_iff observe_injective]
  rfl

end Legacy

end Cslib.Languages.SemanticPreservation
