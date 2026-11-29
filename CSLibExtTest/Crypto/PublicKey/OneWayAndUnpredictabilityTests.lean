/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PublicKey.OneWayAndUnpredictability
import Mathlib.Tactic.NormNum

/-!
# Tests for one-way and unpredictable public-key encryption

On two equiprobable messages, a constant guess wins once out of two; an adversary that uses
both the public key and the ciphertext wins twice, and an adversary that abstains never wins.
For unpredictability, an honest key produces a fair bit. The strong tests compare schemes with
identical error-only behavior at the honest key: at the malformed key, one produces a fixed
non-error ciphertext and the other still returns only errors.
-/

namespace Cslib.Crypto.PublicKey.OneWayAndUnpredictabilityTests

open Framework (NegligibleAdv PKEScheme negligibleAdv_zero not_negligibleAdv_const winProb
  winProb_map_uniform)
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply)

private noncomputable def toy (enc : Bool → Bool → Bool) : PKEScheme Bool Bool Unit Bool :=
  ⟨PMF.pure (true, ()), fun pk m => PMF.pure (enc pk m), fun _ _ => none⟩

private theorem toy_isOneWay_iff (enc : Bool → Bool → Bool)
    (adm : (ℕ → Bool → Bool → PMF (Option Bool)) → Prop) :
    IsOneWay (fun _ => toy enc) adm ↔
      ∀ A, adm A → NegligibleAdv fun n => winProb <| (uniformOfFintype Bool).bind fun m =>
        (A n true (enc true m)).map fun g => decide (g = some m) := by
  simp only [toy, isOneWay_mk_iff, PMF.pure_bind]

private theorem toy_win (enc : Bool → Bool → Bool) (guess : Bool → Bool → Option Bool) :
    winProb ((uniformOfFintype Bool).bind fun m =>
      (PMF.pure (guess true (enc true m))).map fun g => decide (g = some m)) =
      ((Finset.univ.filter fun m => guess true (enc true m) = some m).card : ℝ) / 2 := by
  simp only [PMF.pure_map]
  change winProb ((uniformOfFintype Bool).bind
    (PMF.pure ∘ fun m => decide (guess true (enc true m) = some m))) = _
  rw [PMF.bind_pure_comp, winProb_map_uniform, Fintype.card_bool]
  simp

-- Only `false` is a winning message for the fixed guess, so its success stays at `1/2`.
example : ¬ IsOneWay (fun _ => toy fun _ _ => false) (fun _ => True) := by
  rw [toy_isOneWay_iff]
  intro h
  have hA := h (fun _ _ _ => PMF.pure (some false)) trivial
  simp only [toy_win (fun _ _ => false) (fun _ _ => some false)] at hA
  have hcount : (Finset.univ.filter fun m : Bool => some false = some m).card = 1 := by decide
  rw [hcount, Nat.cast_one] at hA
  exact not_negligibleAdv_const (by norm_num : (0 : ℝ) < 1 / 2) hA

private def mask (pk m : Bool) : Bool := if pk then !m else m

-- Undoing the mask with the supplied key wins on both messages; decryption is never consulted.
example : ¬ IsOneWay (fun _ => toy mask) (fun _ => True) := by
  rw [toy_isOneWay_iff]
  intro h
  have hA := h (fun _ pk c => PMF.pure (some (mask pk c))) trivial
  simp only [toy_win mask (fun pk c => some (mask pk c))] at hA
  have hcount : (Finset.univ.filter fun m : Bool => some (mask true (mask true m)) = some m).card =
      2 := by decide
  rw [hcount] at hA
  exact not_negligibleAdv_const (by norm_num : (0 : ℝ) < ((2 : ℕ) : ℝ) / 2) hA

-- The preceding successful adversary is excluded; the sole admitted adversary never guesses.
example : IsOneWay (fun _ => toy mask) (fun A => A = fun _ _ _ => PMF.pure none) := by
  rw [toy_isOneWay_iff]
  rintro _ rfl
  simp only [toy_win mask (fun _ _ => none)]
  have hcount : (Finset.univ.filter fun m : Bool => (none : Option Bool) = some m).card = 0 :=
    by decide
  simpa only [hcount, Nat.cast_zero, zero_div] using negligibleAdv_zero

private noncomputable def encBit (pk m : Bool) : PMF Bool :=
  if pk then uniformOfFintype Bool else PMF.pure m

private noncomputable def honestBit : PKEScheme Bool Bool Unit Bool :=
  ⟨PMF.pure (true, ()), encBit, fun _ _ => none⟩

private theorem half_mass (c : Bool) : (uniformOfFintype Bool c).toReal = 1 / 2 := by
  simp [uniformOfFintype_apply, Fintype.card_bool, one_div]

-- Both ciphertexts have exactly one of the two outcomes' worth of mass at the honest key.
example : IsUnpredictable honestBit (1 / 2) := by
  rw [honestBit, isUnpredictable_pure_key_iff]
  intro m c
  simp [encBit]

example : ¬ IsUnpredictable honestBit (1 / 4) := by
  rw [honestBit, isUnpredictable_pure_key_iff]
  intro h
  have h' := h false false
  norm_num [encBit, half_mass] at h'

private noncomputable def encWithErrors (pk m : Bool) : PMF (Option Bool) :=
  PMF.pure (if pk then none else some m)

private noncomputable def errorScheme (enc : Bool → Bool → PMF (Option Bool)) :
    PKEScheme Bool Bool Unit (Option Bool) :=
  ⟨PMF.pure (true, ()), enc, fun _ _ => none⟩

-- At the malformed key `false`, non-error probability 1 rules out a negligible bound.
example : ¬ IsStronglyUnpredictable (fun _ => errorScheme encWithErrors) := by
  rw [errorScheme, isStronglyUnpredictable_mk_iff]
  rintro ⟨ε, hε, h⟩
  have h₁ (n : ℕ) : (1 : ℝ) ≤ ε n := by
    simpa [encWithErrors] using h n false true true
  exact not_negligibleAdv_const zero_lt_one (hε.mono h₁)

-- Mass 1 on the encryption error itself is allowed at every key and every size.
example : IsStronglyUnpredictable (fun _ => errorScheme fun _ _ => PMF.pure none) := by
  rw [errorScheme, isStronglyUnpredictable_mk_iff]
  refine ⟨fun _ => 0, negligibleAdv_zero, fun _ _ _ _ => ?_⟩
  simp [PMF.pure_apply]

-- A second description of the honest-key threshold, by counting explicit coins.
private noncomputable def bitWithCoins : PKEWithCoins Bool Bool Unit Bool Bool :=
  ⟨PMF.pure (true, ()), fun pk m r => if pk then mask m r else m, fun _ _ => none⟩

example : IsUnpredictable bitWithCoins.toPKEScheme ((2 : ℝ) ^ (-(1 : ℝ))) := by
  rw [isUnpredictable_iff_gammaSpread, PKEWithCoins.gammaSpread_iff_coinCount,
    bitWithCoins, PKEWithCoins.mk_gen, PKEWithCoins.mk_enc]
  intro kp hkp m c
  rw [PMF.mem_support_pure_iff] at hkp
  subst kp
  have hcount : (Finset.univ.filter fun r : Bool => mask m r = c).card = 1 := by
    cases m <;> cases c <;> decide
  simp only [ite_true, hcount, Fintype.card_bool]
  norm_num [Real.rpow_neg_one, one_div]

end Cslib.Crypto.PublicKey.OneWayAndUnpredictabilityTests
