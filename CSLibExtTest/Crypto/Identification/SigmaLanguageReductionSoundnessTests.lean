/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Identification.SigmaLanguageReductionSoundness
import CSLibExt.Crypto.Framework.Averaging

/-!
# Tests for quantitative soundness of derived Sigma protocols

Both maps negate a bit. The only valid derived pair is `(false, true)`. For a false statement,
a plan can accept only when the challenge equals its commitment, and only with response `true`.
-/

namespace Cslib.Crypto.Identification

open Cslib.Crypto.Framework Cslib.Probability.PMF

private def toy : SigmaProtocol Bool Bool Bool Bool Bool Bool where
  Rel x w := x = true ∧ w = false
  commit _ w k := k ^^ w
  respond x w k e := (k ^^ w) ^^ (x && e)
  verify x a e z := if x then z == (a ^^ e) else (a == e) && z

private def rel (x w : Bool) : Prop := x = false ∧ w = true

private def flipWitness (_ : Bool) (w : Bool) : Bool := !w

private abbrev derived := toy.derive rel Bool.not flipWitness

private noncomputable def sim (x e : Bool) : PMF (Bool × Bool) :=
  if x then (uniformOfFintype Bool).map (fun k => if k then (true, !e) else (false, e))
  else PMF.pure (false, false)

-- Exhaust the coins and challenges at the only valid derived pair, without transfer.
example (k e : Bool) :
    derived.verify false (derived.commit false true k) e (derived.respond false true k e) =
      true := by
  rw [SigmaProtocol.derive_verify, SigmaProtocol.derive_commit, SigmaProtocol.derive_respond]
  cases k <;> cases e <;> rfl

-- A fair coin gives `(false, e)` or `(true, !e)` with equal probability at either challenge.
-- Compute the honest distribution from the public commitment and response APIs.
example (e : Bool) :
    (uniformOfFintype Bool).map (fun k => (derived.commit false true k,
      derived.respond false true k e)) = sim (!false) e := by
  simp only [SigmaProtocol.derive_commit, SigmaProtocol.derive_respond, Bool.not_false, sim, ite_true]
  congr 1
  funext k
  cases k <;> cases e <;> rfl

private noncomputable def trial (P : SigmaProtocol Bool Bool Bool Bool Bool Bool) (x : Bool)
    (s : Bool × (Bool → Bool)) : PMF Bool :=
  (uniformOfFintype Bool).map fun e => P.verify x s.1 e (s.2 e)

-- With response `!e`, commitment `false` hits just `false`, while `true` hits neither challenge.
private theorem win_hit : winProb (trial toy false (false, Bool.not)) = 1 / 2 := by
  have h : (Finset.univ.filter fun e => toy.verify false false e (!e) = true).card = 1 := by decide
  rw [trial, winProb_map_uniform, h]
  norm_num

private theorem win_miss : winProb (trial toy false (true, Bool.not)) = 0 := by
  have h : (Finset.univ.filter fun e => toy.verify false true e (!e) = true).card = 0 := by decide
  rw [trial, winProb_map_uniform, h]
  norm_num

private noncomputable def mixture : PMF (Bool × (Bool → Bool)) :=
  twoPoint (false, Bool.not) (true, Bool.not)

private theorem win_mixture : winProb (mixture.bind (trial toy false)) = 1 / 4 := by
  rw [mixture, winProb_twoPoint_bind, win_hit, win_miss]
  norm_num

-- Check the exact same probabilities on the derived false statement, independently of the bound.
private theorem trial_derived (s : Bool × (Bool → Bool)) :
    trial derived true s = trial toy false s := by
  simp only [trial, SigmaProtocol.derive_verify, Bool.not_true]

example : winProb (trial derived true (false, Bool.not)) = 1 / 2 := by
  rw [trial_derived, win_hit]

example : winProb (trial derived true (true, Bool.not)) = 0 := by
  rw [trial_derived, win_miss]

example : winProb (mixture.bind (trial derived true)) = 1 / 4 := by
  rw [show trial derived true = trial toy false from funext trial_derived, win_mixture]

private theorem reflect (x : Bool) (h : ∃ w, toy.Rel (!x) w) : ∃ w, rel x w := by
  obtain ⟨w, hw⟩ := h
  cases x
  · exact ⟨true, rfl, rfl⟩
  · have hFalse : false = true := hw.1
    contradiction

-- Client: specialize both soundness conclusions to the mixed prover at the derived false statement.
example (ε : ℝ) (hε : ∀ μ : PMF (Bool × (Bool → Bool)),
    winProb (μ.bind (trial toy false)) ≤ ε)
    (ext : Bool → Bool → Bool → Bool → Bool → Bool → Bool) (hExt : toy.SpecialSound ext) :
    winProb (mixture.bind (trial derived true)) ≤ ε ∧
      winProb (mixture.bind (trial derived true)) ≤ 1 / 2 := by
  have source (x : Bool) (hx : ¬ ∃ w, toy.Rel x w) (μ : PMF (Bool × (Bool → Bool))) :
      winProb (μ.bind (trial toy x)) ≤ ε := by
    cases x
    · exact hε μ
    · exact (hx ⟨false, show true = true ∧ false = false from ⟨rfl, rfl⟩⟩).elim
  have hFalse : ¬ ∃ w, rel true w := by
    rintro ⟨w, hw⟩
    exact Bool.noConfusion hw.1
  obtain ⟨transfer, special⟩ := (toy.derive_language_properties rel Bool.not flipWitness).2 reflect
  refine ⟨transfer ε source true hFalse mixture, ?_⟩
  have h := special ext hExt true hFalse mixture
  change winProb (mixture.bind (trial derived true)) ≤ _ at h
  simpa only [Fintype.card_bool, Nat.cast_ofNat] using h

end Cslib.Crypto.Identification
