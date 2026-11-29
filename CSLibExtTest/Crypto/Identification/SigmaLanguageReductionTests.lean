/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Identification.SigmaLanguageReduction

/-!
# Tests for Sigma-protocol language reductions

The toy protocol's valid statement–witness pairs are equal bits. The maps negate both bits.
The tests enumerate acceptance and the fixed-challenge transcript distribution, then check
extraction and the distinction between witness extraction and witness-existence reflection.
-/

namespace Cslib.Crypto.Identification

open Cslib.Probability.PMF

private def sameBit (x w : Bool) : Prop := w = x

private def toyCommit (x w k : Bool) : Bool := k ^^ (x && w)

private def toyRespond (x w k e : Bool) : Bool := (toyCommit x w k) ^^ (e && w)

private def toyVerify (x a e z : Bool) : Bool := z == (a ^^ (e && x))

private def toy : SigmaProtocol Bool Bool Bool Bool Bool Bool :=
  ⟨sameBit, toyCommit, toyRespond, toyVerify⟩

private theorem toy_fields : toy.Rel = sameBit ∧ toy.commit = toyCommit ∧
    toy.respond = toyRespond ∧ toy.verify = toyVerify :=
  SigmaProtocol.mk_fields sameBit toyCommit toyRespond toyVerify

private noncomputable def toySim (x e : Bool) : PMF (Bool × Bool) :=
  (uniformOfFintype Bool).map fun k => (k ^^ x, (k ^^ x) ^^ (e && x))

private def toyExtract (_x _a _e z _e' z' : Bool) : Bool := z ^^ z'

private def flipWitness (_x w : Bool) : Bool := !w

private abbrev derived : SigmaProtocol Bool Bool Bool Bool Bool Bool :=
  toy.derive sameBit Bool.not flipWitness

-- Exhaustively check completeness of the derived protocol, independently of `derive_properties`.
example : derived.Complete := by
  apply derived.complete_iff.2
  intro x w hw k e
  have h : w = x := (toy.derive_rel_iff sameBit Bool.not flipWitness x w).1 hw
  subst w
  rw [SigmaProtocol.derive_verify, SigmaProtocol.derive_commit, SigmaProtocol.derive_respond,
    toy_fields.2.2.2, toy_fields.2.1, toy_fields.2.2.1]
  cases x <;> cases k <;> cases e <;> rfl

-- At original statement and witness `false`, the uniform coin determines one of two pairs.
-- Fixed challenge `false`: `(true, true)` or `(false, false)`.
-- Fixed challenge `true`: `(true, false)` or `(false, true)`.
example (e : Bool) : derived.challengeTranscript false false e =
    (uniformOfFintype Bool).map (fun k =>
      if k then (false, e) else (true, !e)) := by
  rw [SigmaProtocol.challengeTranscript_eq_map]
  congr 1
  funext k
  rw [SigmaProtocol.derive_commit, SigmaProtocol.derive_respond, toy_fields.2.1, toy_fields.2.2.1]
  cases k <;> cases e <;> rfl

-- Match the simulator on the mapped statement by enumerating all bits, including both challenges.
example : derived.SpecialHVZK (fun x e => toySim (!x) e) := by
  apply derived.specialHVZK_iff.2
  intro x w hw e
  have h : w = x := (toy.derive_rel_iff sameBit Bool.not flipWitness x w).1 hw
  subst w
  rw [SigmaProtocol.challengeTranscript_eq_map, toySim]
  congr 1
  funext k
  rw [SigmaProtocol.derive_commit, SigmaProtocol.derive_respond, toy_fields.2.1, toy_fields.2.2.1]
  cases x <;> cases k <;> cases e <;> rfl

-- These two transcripts accept at the original statement `false`, with shared commitment `true`.
private theorem acceptsPair :
    derived.verify false true false true = true ∧ derived.verify false true true false = true := by
  simp only [SigmaProtocol.derive_verify, toy_fields.2.2.2]
  exact ⟨rfl, rfl⟩

example : derived.verify false true true true = false := by
  rw [SigmaProtocol.derive_verify, toy_fields.2.2.2]
  rfl

-- Extract `true` for the mapped statement `true`, then negate it to get the original witness.
example : toy.Rel true (toyExtract true true false true true false) ∧
    derived.Rel false (flipWitness false (toyExtract true true false true true false)) := by
  rw [SigmaProtocol.derive_rel_iff, toy_fields.1]
  exact ⟨rfl, rfl⟩

-- Forward preservation can hold vacuously; a fork for the same verifier need not imply that the
-- original relation is inhabited unless there is also witness-existence reflection.
example : let Q := toy.derive (fun _ (_ : Unit) => False) Bool.not (fun _ _ => true)
    Q.verify false true false true = true ∧ Q.verify false true true false = true ∧
      ¬ ∃ w, Q.Rel false w := by
  dsimp only
  constructor
  · rw [SigmaProtocol.derive_verify, toy_fields.2.2.2]
    rfl
  constructor
  · rw [SigmaProtocol.derive_verify, toy_fields.2.2.2]
    rfl
  · rintro ⟨w, hw⟩
    exact (toy.derive_rel_iff _ Bool.not _ false w).1 hw

-- Client: transfer all three properties from a source satisfying them.
example : derived.Complete ∧ derived.SpecialHVZK (fun x e => toySim (!x) e) ∧
    derived.SpecialSound (fun x a e z e' z' => flipWitness x (toyExtract (!x) a e z e' z')) := by
  have forward (x w : Bool) (h : sameBit x w) : toy.Rel (!x) (flipWitness x w) := by
    rw [toy_fields.1]
    exact congrArg Bool.not h
  have hComplete : toy.Complete := toy.complete_iff.2 (by
    intro x w hw k e
    rw [toy_fields.1] at hw
    have h : w = x := hw
    subst w
    rw [toy_fields.2.2.2, toy_fields.2.1, toy_fields.2.2.1]
    cases x <;> cases k <;> cases e <;> rfl)
  have hSim : toy.SpecialHVZK toySim := toy.specialHVZK_iff.2 (by
    intro x w hw e
    rw [toy_fields.1] at hw
    have h : w = x := hw
    subst w
    rw [SigmaProtocol.challengeTranscript_eq_map, toySim]
    congr 1
    funext k
    rw [toy_fields.2.1, toy_fields.2.2.1]
    cases x <;> cases k <;> cases e <;> rfl)
  have hSound : toy.SpecialSound toyExtract := (toy.specialSound_iff toyExtract).2 (by
    intro x a e z e' z' he h₁ h₂
    rw [toy_fields.2.2.2] at h₁ h₂
    rw [toy_fields.1]
    cases x <;> cases a <;> cases e <;> cases z <;> cases e' <;> cases z' <;>
      first | rfl | contradiction)
  have hBack (x w' : Bool) (h : toy.Rel (!x) w') : sameBit x (flipWitness x w') := by
    rw [toy_fields.1] at h
    have hh : w' = !x := h
    exact (congrArg Bool.not hh).trans (Bool.not_not x)
  have h := toy.derive_properties sameBit Bool.not flipWitness
  exact ⟨(h.1 forward).1 hComplete, (h.1 forward).2 toySim hSim,
    (h.2 toyExtract hSound).2 flipWitness hBack⟩

-- A second client uses the target-witness and reflection conclusions without a map back.
example (ext : Bool → Bool → Bool → Bool → Bool → Bool → Bool) (hExt : toy.SpecialSound ext) :
    toy.Rel true (ext true true false true true false) ∧ ∃ w, sameBit false w := by
  have h := (toy.derive_properties sameBit Bool.not flipWitness).2 ext hExt
  have hFork := h.1 false true false true true false (by decide) acceptsPair.1 acceptsPair.2
  exact ⟨hFork.1, hFork.2 (fun x _ => ⟨x, rfl⟩)⟩

end Cslib.Crypto.Identification
