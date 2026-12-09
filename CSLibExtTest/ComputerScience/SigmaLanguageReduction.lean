/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.SigmaLanguageReduction
import Mathlib.Tactic.NormNum

/-!
# Tests for security under Sigma language reductions

A protocol with three coins and three challenges has both true and false statements. Negating
statements and shifting witnesses by a statement-dependent amount gives a nonidentity reduction.
The tests exercise completeness, simulator transfer, arbitrary soundness bounds, and the
special-soundness bound. Explicit false-statement adversaries attain probabilities `1 / 3`,
`1 / 6`, and `0`.
-/

namespace CSLibExtTest.ComputerScience.SigmaLanguageReduction

open Cslib.Crypto.Identification Cslib.Crypto.Framework Cslib.Probability.PMF

private def protocol : SigmaProtocol Bool (Fin 3) (Fin 3) (Fin 3) (Fin 3) (Fin 3) where
  Rel x w := x = false ∧ w = 1
  commit _ w k := k + w
  respond _ w k e := k + w + e
  verify x a e z := if x then decide (e = a ∧ z = 0) else z == a + e

private def relation (x : Bool) (w : Fin 3) : Prop := x = true ∧ w = 0

private def witnessMap (w : Fin 3) (x : Bool) : Fin 3 := w + if x then 1 else 2

private abbrev derived := protocol.derive relation Bool.not (fun x w => witnessMap w x)

private noncomputable def simulator (_ : Bool) (e : Fin 3) : PMF (Fin 3 × Fin 3) :=
  (uniformOfFintype (Fin 3)).map fun k => (k + 1, k + 1 + e)

private theorem preserve : ∀ x w, relation x w → protocol.Rel (!x) (witnessMap w x) := by
  rintro x w ⟨rfl, rfl⟩
  exact ⟨rfl, rfl⟩

private theorem reflect : ∀ x, (∃ w, protocol.Rel (!x) w) → ∃ w, relation x w := by
  rintro x ⟨w, hw⟩
  cases x with
  | false => exact Bool.noConfusion hw.1
  | true => exact ⟨0, rfl, rfl⟩

private theorem protocol_complete : protocol.Complete := by
  rintro x w ⟨rfl, rfl⟩ k e
  simp [protocol]

private theorem protocol_specialHVZK : protocol.SpecialHVZK simulator := by
  rintro x w ⟨rfl, rfl⟩ e
  rfl

private theorem protocol_specialSound :
    protocol.SpecialSound (fun _ _ _ _ _ _ => 1) := by
  intro x a e z e' z' he h h'
  cases x with
  | false => exact ⟨rfl, rfl⟩
  | true =>
    have h₁ : e = a ∧ z = 0 := by simpa [protocol] using h
    have h₂ : e' = a ∧ z' = 0 := by simpa [protocol] using h'
    exact (he (h₁.1.trans h₂.1.symm)).elim

private theorem true_statement : derived.Rel true 0 := by
  rw [SigmaProtocol.derive_rel_iff]
  exact ⟨rfl, rfl⟩

private theorem false_statement : ∀ w, ¬ derived.Rel false w := by
  simp [SigmaProtocol.derive_rel_iff, relation]

example (k e : Fin 3) :
    derived.verify true (derived.commit true 0 k) e (derived.respond true 0 k e) = true := by
  have complete :=
    (protocol.reduceLanguage_security relation witnessMap Bool.not).1 preserve |>.1
      protocol_complete
  exact complete true 0 true_statement k e

example (e : Fin 3) :
    derived.challengeTranscript true 0 e = simulator false e := by
  have hvzk :=
    (protocol.reduceLanguage_security relation witnessMap Bool.not).1 preserve |>.2
      simulator protocol_specialHVZK
  exact hvzk true 0 true_statement e

example (ε : ℝ) (h : protocol.StatisticallySound ε) : derived.StatisticallySound ε :=
  (protocol.reduceLanguage_security relation witnessMap Bool.not).2.1 reflect ε h

example : protocol.StatisticallySound (1 / 3) ∧ derived.StatisticallySound (1 / 3) := by
  obtain ⟨source, target⟩ :=
    (protocol.reduceLanguage_security relation witnessMap Bool.not).2.2
      (fun _ _ _ _ _ _ => 1) protocol_specialSound
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using And.intro source (target reflect)

example (R : Type) [Fintype R] [Nonempty R] (a : R → Fin 3) (z : R → Fin 3 → Fin 3) :
    winProb (derived.cheatGame false a z) ≤ 1 / 3 := by
  have bound :=
    (protocol.reduceLanguage_security relation witnessMap Bool.not).2.2
      (fun _ _ _ _ _ _ => 1) protocol_specialSound |>.2 reflect
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using
    bound R false false_statement a z

example : (∃ w, derived.Rel true w) ∧ (∀ w, ¬ derived.Rel false w) := by
  exact ⟨⟨0, true_statement⟩, false_statement⟩

example : ¬ (∀ x, (∃ w, protocol.Rel (!x) w) → ∃ _ : Fin 3, False) := by
  intro h
  obtain ⟨_, hw⟩ := h true ⟨1, rfl, rfl⟩
  exact hw

private def commitment (r : Bool) : Fin 3 := if r then 1 else 0

private theorem tight_probability :
    winProb (derived.cheatGame false commitment (fun _ _ => 0)) = 1 / 3 := by
  have count : (Finset.univ.filter fun ω : Bool × Fin 3 =>
      protocol.verify true (commitment ω.1) ω.2 0 = true).card = 2 := by decide
  simp only [SigmaProtocol.cheatGame, SigmaProtocol.derive_verify, Bool.not_false]
  rw [winProb_map_uniform, count]
  norm_num

private theorem mixed_probability :
    winProb (derived.cheatGame false commitment (fun r _ => if r then 1 else 0)) = 1 / 6 := by
  have count : (Finset.univ.filter fun ω : Bool × Fin 3 =>
      protocol.verify true (commitment ω.1) ω.2 (if ω.1 then 1 else 0) = true).card = 1 := by
    decide
  simp only [SigmaProtocol.cheatGame, SigmaProtocol.derive_verify, Bool.not_false]
  rw [winProb_map_uniform, count]
  norm_num

private theorem zero_probability :
    winProb (derived.cheatGame false commitment (fun _ _ => 1)) = 0 := by
  have count : (Finset.univ.filter fun ω : Bool × Fin 3 =>
      protocol.verify true (commitment ω.1) ω.2 1 = true).card = 0 := by decide
  simp only [SigmaProtocol.cheatGame, SigmaProtocol.derive_verify, Bool.not_false]
  rw [winProb_map_uniform, count]
  norm_num

example : ¬ derived.StatisticallySound (1 / 4) := by
  intro h
  have bound := h Bool false false_statement commitment (fun _ _ => 0)
  rw [tight_probability] at bound
  norm_num at bound

example : winProb (derived.cheatGame false commitment (fun r _ => if r then 1 else 0)) <
    winProb (derived.cheatGame false commitment (fun _ _ => 0)) := by
  rw [mixed_probability, tight_probability]
  norm_num

example : winProb (derived.cheatGame false commitment (fun _ _ => 1)) <
    winProb (derived.cheatGame false commitment (fun r _ => if r then 1 else 0)) := by
  rw [zero_probability, mixed_probability]
  norm_num

end CSLibExtTest.ComputerScience.SigmaLanguageReduction
