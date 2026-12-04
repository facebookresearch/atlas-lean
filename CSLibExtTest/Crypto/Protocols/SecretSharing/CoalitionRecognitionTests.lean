/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Protocols.SecretSharing.CoalitionRecognition
import Mathlib.Tactic.NormNum

/-!
# Coalition recognition tests

In a two-party XOR sharing, the full coalition recovers the secret on all four secret/coin
pairs. A singleton has a fair view for either secret; both the constant guess and the guess
returning the observed bit succeed on two pairs. The empty coalition is unauthorized, and a
singleton secret space illustrates why certain acceptance alone need not imply authorization.
-/

namespace Cslib.Crypto.Protocols.SecretSharing

open Cslib.Crypto.Framework (winProb winProb_map_uniform winProb_pure)
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_prod)

private def xorShare (r z p : Bool) : Bool := if p then Bool.xor r z else r

private def xorReconstruct (s : Finset Bool) (v : s → Bool) : Bool :=
  if h₀ : false ∈ s then
    if h₁ : true ∈ s then Bool.xor (v ⟨false, h₀⟩) (v ⟨true, h₁⟩) else false
  else false

private theorem xor_mask_uniform (z : Bool) :
    (uniformOfFintype Bool).map (fun r => Bool.xor r z) = uniformOfFintype Bool := by
  ext b
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  cases z <;> cases b <;> simp [Cslib.Probability.PMF.uniformOfFintype_apply]

private noncomputable def xorScheme : Scheme Bool Bool Bool Bool where
  gen := uniformOfFintype Bool
  share := xorShare
  reconstruct := xorReconstruct
  authorized s := s = Finset.univ
  authorized_mono := by
    intro s t hst hs
    apply Finset.eq_univ_of_forall
    intro b
    apply hst
    rw [hs]
    exact Finset.mem_univ b
  correct := by
    intro r z s hs
    subst s
    cases r <;> cases z <;> decide
  view_indist := by
    intro s hs z z'
    by_cases ht : true ∈ s
    · have hf : false ∉ s := by
        intro hf
        exact hs (Finset.eq_univ_of_forall fun b => by cases b <;> assumption)
      have hview (a : Bool) :
          viewDistOf (uniformOfFintype Bool) xorShare s a =
            (uniformOfFintype Bool).map (fun b (_ : s) => b) := by
        change (uniformOfFintype Bool).map (fun r (i : s) => xorShare r a i) = _
        calc
          _ = ((uniformOfFintype Bool).map (fun r => Bool.xor r a)).map (fun b (_ : s) => b) := by
            rw [PMF.map_comp]
            congr 1
            funext r i
            have hi : (i : Bool) = true := by
              cases hv : (i : Bool)
              · exact (hf (hv ▸ i.property)).elim
              · rfl
            simp [xorShare, hi]
          _ = _ := by rw [xor_mask_uniform]
      exact (hview z).trans (hview z').symm
    · unfold viewDistOf
      congr 1
      funext r i
      have hi : (i : Bool) = false := by
        cases hv : (i : Bool)
        · rfl
        · exact (ht (hv ▸ i.property)).elim
      simp [xorShare, hi]

private abbrev rightParty : Finset Bool := {true}

private def guessRight (v : rightParty → Bool) : Bool := v ⟨true, by decide⟩

-- The second party really sees a fair bit for either secret, not merely a constant view.
example (z : Bool) : (xorScheme.viewDist rightParty z).map guessRight = uniformOfFintype Bool := by
  change ((uniformOfFintype Bool).map (fun r (i : rightParty) => xorShare r z i)).map guessRight = _
  rw [PMF.map_comp]
  exact xor_mask_uniform z

open scoped Classical in
private noncomputable def acceptance {Z R P V : Type*} [Fintype Z] [Nonempty Z]
    (scheme : Scheme Z R P V) (s : Finset P) (guess : (s → V) → Z) : ℝ :=
  winProb ((uniformOfFintype Z).bind fun z => (scheme.viewDist s z).map fun v => decide (guess v = z))

private theorem xor_acceptance (s : Finset Bool) (guess : (s → Bool) → Bool) :
    acceptance xorScheme s guess =
      ((Finset.univ.filter fun p : Bool × Bool =>
        guess (fun i => xorShare p.2 p.1 i) = p.1).card : ℝ) / 4 := by
  -- Enumerate the independent uniform secret and coin as a single uniform sample of four pairs.
  let t := fun p : Bool × Bool =>
    @decide (guess (fun i => xorShare p.2 p.1 i) = p.1) (Classical.propDecidable _)
  have h := winProb_map_uniform t
  rw [← uniformOfFintype_prod, PMF.map_bind] at h
  simp only [PMF.map_comp, Function.comp_def, t, decide_eq_true_eq, Fintype.card_prod,
    Fintype.card_bool, Nat.reduceMul, Nat.cast_ofNat] at h
  simpa only [acceptance, Scheme.viewDist, viewDistOf, xorScheme, PMF.map_comp,
    Function.comp_def] using h

-- Four of four for the full coalition, including both nonzero and zero secrets.
example : acceptance xorScheme Finset.univ (xorScheme.reconstruct Finset.univ) = 1 := by
  rw [xor_acceptance]
  have h : (Finset.univ.filter fun p : Bool × Bool =>
      xorReconstruct Finset.univ (fun i => xorShare p.2 p.1 i) = p.1).card = 4 := by decide
  rw [show xorScheme.reconstruct Finset.univ = xorReconstruct Finset.univ from rfl, h]
  norm_num

-- Two of four for a view-dependent guess: the observed right share equals the secret iff r is false.
example : acceptance xorScheme rightParty guessRight = 1 / 2 := by
  rw [xor_acceptance]
  have h : (Finset.univ.filter fun p : Bool × Bool =>
      guessRight (fun i => xorShare p.2 p.1 i) = p.1).card = 2 := by decide
  rw [h]
  norm_num

-- Two of four for the reconstruction's constant fallback on a singleton and on the empty coalition.
example : acceptance xorScheme rightParty (xorScheme.reconstruct rightParty) = 1 / 2 := by
  rw [xor_acceptance]
  have h : (Finset.univ.filter fun p : Bool × Bool =>
      xorReconstruct rightParty (fun i => xorShare p.2 p.1 i) = p.1).card = 2 := by decide
  rw [show xorScheme.reconstruct rightParty = xorReconstruct rightParty from rfl, h]
  norm_num

example : acceptance xorScheme ∅ (xorScheme.reconstruct ∅) = 1 / 2 := by
  rw [xor_acceptance]
  have h : (Finset.univ.filter fun p : Bool × Bool =>
      xorReconstruct ∅ (fun i => xorShare p.2 p.1 i) = p.1).card = 2 := by decide
  rw [show xorScheme.reconstruct ∅ = xorReconstruct ∅ from rfl, h]
  norm_num

private noncomputable def singletonScheme : Scheme Unit Unit Unit Unit where
  gen := PMF.pure ()
  share _ _ _ := ()
  reconstruct _ _ := ()
  authorized _ := False
  authorized_mono := by intro _ _ _ hs; exact hs
  correct _ _ _ h := h.elim
  view_indist _ _ z z' := by rw [Subsingleton.elim z z']

-- The only secret is always guessed, even for an unauthorized empty coalition.
example : ¬ singletonScheme.authorized ∅ ∧
    acceptance singletonScheme ∅ (singletonScheme.reconstruct ∅) = 1 := by
  refine ⟨id, ?_⟩
  have hmap (z : Unit) :
      (singletonScheme.viewDist ∅ z).map
        (fun v => @decide (singletonScheme.reconstruct ∅ v = z) (Classical.propDecidable _)) =
          PMF.pure true := by
    have heq : (fun v =>
        @decide (singletonScheme.reconstruct ∅ v = z) (Classical.propDecidable _)) =
          Function.const _ true := by
      funext v
      exact @decide_eq_true _ (Classical.propDecidable _) (Subsingleton.elim _ _)
    rw [heq, PMF.map_const]
  rw [acceptance, congrArg (uniformOfFintype Unit).bind (funext hmap), PMF.bind_const]
  exact winProb_pure true

-- A client of both the arbitrary-guess and the probability-one clauses of the public theorem.
example : acceptance xorScheme rightParty guessRight = 1 / 2 ∧
    (acceptance xorScheme rightParty (xorScheme.reconstruct rightParty) = 1 ↔
      xorScheme.authorized rightParty) := by
  obtain ⟨_, hguess, hiff⟩ := xorScheme.coalition_recognition rightParty
  have hs : ¬ xorScheme.authorized rightParty := by
    change rightParty ≠ Finset.univ
    decide
  exact ⟨by simpa only [acceptance, Fintype.card_bool, Nat.cast_ofNat] using hguess hs guessRight,
    hiff (by decide)⟩

end Cslib.Crypto.Protocols.SecretSharing
