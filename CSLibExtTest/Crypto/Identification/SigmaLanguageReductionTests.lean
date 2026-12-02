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

private def toy : SigmaProtocol Bool Bool Bool Bool Bool Bool where
  Rel := sameBit
  commit x w k := k ^^ (x && w)
  respond x w k e := (k ^^ (x && w)) ^^ (e && w)
  verify x a e z := z == (a ^^ (e && x))

private noncomputable def toySim (x e : Bool) : PMF (Bool × Bool) :=
  (uniformOfFintype Bool).map fun k => (k ^^ x, (k ^^ x) ^^ (e && x))

private def toyExtract (_x _a _e z _e' z' : Bool) : Bool := z ^^ z'

private def flipWitness (_x w : Bool) : Bool := !w

private abbrev derived : SigmaProtocol Bool Bool Bool Bool Bool Bool :=
  toy.derive sameBit Bool.not flipWitness

-- Exhaustively check completeness of the derived protocol, independently of the transfer lemmas.
example : derived.Complete := by
  intro x w hw k e
  have h : w = x := (toy.derive_rel_iff sameBit Bool.not flipWitness x w).1 hw
  subst w
  rw [SigmaProtocol.derive_verify, SigmaProtocol.derive_commit, SigmaProtocol.derive_respond]
  cases x <;> cases k <;> cases e <;> rfl

-- At original statement and witness `false`, the uniform coin determines one of two pairs.
-- Fixed challenge `false`: `(true, true)` or `(false, false)`.
-- Fixed challenge `true`: `(true, false)` or `(false, true)`.
example (e : Bool) : derived.challengeTranscript false false e =
    (uniformOfFintype Bool).map (fun k => if k then (false, e) else (true, !e)) := by
  rw [SigmaProtocol.challengeTranscript]
  congr 1
  funext k
  rw [SigmaProtocol.derive_commit, SigmaProtocol.derive_respond]
  cases k <;> cases e <;> rfl

-- Match the simulator on the mapped statement by enumerating all bits, including both challenges.
example : derived.SpecialHVZK (fun x e => toySim (!x) e) := by
  intro x w hw e
  have h : w = x := (toy.derive_rel_iff sameBit Bool.not flipWitness x w).1 hw
  subst w
  simp only [SigmaProtocol.challengeTranscript, toySim]
  congr 1
  funext k
  rw [SigmaProtocol.derive_commit, SigmaProtocol.derive_respond]
  cases x <;> cases k <;> cases e <;> rfl

-- These two transcripts accept at the original statement `false`, with shared commitment `true`.
private theorem acceptsPair :
    derived.verify false true false true = true ∧ derived.verify false true true false = true := by
  simp only [SigmaProtocol.derive_verify]
  exact ⟨rfl, rfl⟩

example : derived.verify false true true true = false := by
  rw [SigmaProtocol.derive_verify]
  rfl

-- Extract `true` for the mapped statement `true`, then negate it to get the original witness.
example : toy.Rel true (toyExtract true true false true true false) ∧
    derived.Rel false (flipWitness false (toyExtract true true false true true false)) := by
  rw [SigmaProtocol.derive_rel_iff]
  exact ⟨rfl, rfl⟩

-- Forward preservation can hold vacuously; a fork for the same verifier need not imply that the
-- original relation is inhabited unless there is also witness-existence reflection.
example : let Q := toy.derive (fun _ (_ : Unit) => False) Bool.not (fun _ _ => true)
    Q.verify false true false true = true ∧ Q.verify false true true false = true ∧
      ¬ ∃ w, Q.Rel false w := by
  dsimp only
  constructor
  · rw [SigmaProtocol.derive_verify]
    rfl
  constructor
  · rw [SigmaProtocol.derive_verify]
    rfl
  · rintro ⟨w, hw⟩
    exact (toy.derive_rel_iff _ Bool.not _ false w).1 hw

-- Client: transfer all three properties from a source satisfying them, using their named lemmas.
example : derived.Complete ∧ derived.SpecialHVZK (fun x e => toySim (!x) e) ∧
    derived.SpecialSound (fun x a e z e' z' => flipWitness x (toyExtract (!x) a e z e' z')) := by
  have forward (x w : Bool) (h : sameBit x w) : toy.Rel (!x) (flipWitness x w) :=
    congrArg Bool.not h
  have hComplete : toy.Complete := by
    intro x w hw k e
    have h : w = x := hw
    subst w
    cases x <;> cases k <;> cases e <;> rfl
  have hSim : toy.SpecialHVZK toySim := by
    intro x w hw e
    have h : w = x := hw
    subst w
    rw [SigmaProtocol.challengeTranscript, toySim]
    congr 1
    funext k
    cases x <;> cases k <;> cases e <;> rfl
  have hSound : toy.SpecialSound toyExtract := by
    intro x a e z e' z' he h₁ h₂
    cases x <;> cases a <;> cases e <;> cases z <;> cases e' <;> cases z' <;>
      first | rfl | contradiction
  have hBack (x w' : Bool) (h : toy.Rel (!x) w') : sameBit x (flipWitness x w') := by
    have hh : w' = !x := h
    exact (congrArg Bool.not hh).trans (Bool.not_not x)
  exact ⟨toy.derive_complete sameBit Bool.not flipWitness forward hComplete,
    toy.derive_specialHVZK sameBit Bool.not flipWitness forward hSim,
    toy.derive_specialSound sameBit Bool.not flipWitness hSound hBack⟩

-- A second client extracts at the mapped statement and reflects existence without a map back.
example (ext : Bool → Bool → Bool → Bool → Bool → Bool → Bool) (hExt : toy.SpecialSound ext) :
    toy.Rel true (ext true true false true true false) ∧ ∃ w, sameBit false w := by
  have he : false ≠ true := by decide
  exact ⟨toy.rel_ext_of_derive_verify_of_verify sameBit Bool.not flipWitness hExt he
      acceptsPair.1 acceptsPair.2,
    toy.exists_witness_of_derive_verify_of_verify sameBit Bool.not flipWitness hExt
      (fun x _ => ⟨x, rfl⟩) he acceptsPair.1 acceptsPair.2⟩

end Cslib.Crypto.Identification
