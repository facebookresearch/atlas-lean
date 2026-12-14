/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PPML.CiphertextSanitization
import Cslib.Probability.PMF
import Mathlib.Tactic.NormNum

/-!
# Tests for ciphertext sanitization

A toy scheme with ciphertexts `true` and `false`, both decrypting to the single message `()`:
* the map that ignores its input and returns a uniform ciphertext is a sanitization algorithm;
* the identity map is not, since `true` and `false` stay at total variation distance `1`.

A toy scheme whose decryption returns the ciphertext itself:
* the same uniform map is not message-preserving, since it sends `true` to `false`.
-/

namespace CSLibExtTest.Crypto.PPML.CiphertextSanitization

open Cslib.Crypto.Framework Cslib.Crypto.PPML.CiphertextSanitization
  MathlibExt.Probability.TotalVariationDistance

-- Both ciphertexts decrypt to the single message `()`.
private noncomputable def unitScheme (_ : ℕ) : PKEScheme Unit Unit Unit Bool :=
  ⟨PMF.pure ((), ()), fun _ _ => PMF.pure true, fun _ _ => some ()⟩

-- Decryption returns the ciphertext itself.
private noncomputable def boolScheme (_ : ℕ) : PKEScheme Bool Unit Unit Bool :=
  ⟨PMF.pure ((), ()), fun _ m => PMF.pure m, fun _ c => some c⟩

-- The map that returns a uniform ciphertext, whatever its input.
private noncomputable def uniformSanitize (_ : ℕ) (_ : Unit) (_ : Bool) : PMF Bool :=
  Cslib.Probability.PMF.uniformOfFintype Bool

-- A set of key pairs that holds every key pair has probability one.
private theorem toOuterMeasure_eq_one {s : Set (Unit × Unit)} (h : ∀ kp, kp ∈ s) :
    ((PMF.pure ((), ())).toOuterMeasure s).toReal = 1 := by
  rw [PMF.toOuterMeasure_pure_apply, ite_eq_left (h _), ENNReal.toReal_one]

-- A set of key pairs that holds no key pair has probability zero.
private theorem toOuterMeasure_eq_zero {s : Set (Unit × Unit)} (h : ∀ kp, kp ∉ s) :
    ((PMF.pure ((), ())).toOuterMeasure s).toReal = 0 := by
  rw [PMF.toOuterMeasure_pure_apply, ite_eq_right (h _), ENNReal.toReal_zero]

/-- The uniform map is a sanitization algorithm for the scheme whose ciphertexts all decrypt to
`()`. -/
theorem isSanitizer_uniformSanitize : IsSanitizer unitScheme uniformSanitize := by
  refine ⟨⟨fun _ => 0, negligibleAdv_zero, fun n => ?_⟩, fun n => ?_⟩
  · dsimp only [unitScheme]
    rw [toOuterMeasure_eq_one fun kp c m hc c' _ => hc]
    norm_num
  · dsimp only [unitScheme]
    rw [toOuterMeasure_eq_one fun kp c c' m _ _ =>
      (le_of_eq totalVariationDist_self).trans (by positivity)]
    have : (0 : ℝ) < 1 / 2 ^ n := by positivity
    linarith

/-- The identity map is not a sanitization algorithm for that scheme: at `n = 1`, the ciphertexts
`true` and `false` decrypt to the same message but stay at total variation distance `1 > 1/2`. -/
theorem not_isSanitizer_pure : ¬ IsSanitizer unitScheme fun _ _ c => PMF.pure c := by
  rintro ⟨-, h⟩
  have h1 := h 1
  dsimp only [unitScheme] at h1
  rw [toOuterMeasure_eq_zero fun kp hkp => ?_] at h1
  · norm_num at h1
  · have hd := hkp true false () rfl rfl
    have _ : @MeasurableSingletonClass Bool ⊤ := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
    simp only [PMF.toMeasure_pure, totalVariationDist_dirac] at hd
    norm_num at hd

/-- The uniform map is not message-preserving for the scheme whose decryption returns the
ciphertext: it sends `true` to `false`, so no key pair is good, and a negligible function cannot
stay at least `1`. -/
theorem not_isSanitizer_boolScheme : ¬ IsSanitizer boolScheme uniformSanitize := by
  rintro ⟨⟨ν, hν, h⟩, -⟩
  have h0 : ∀ n, 1 ≤ ν n := fun n => by
    have hn := h n
    dsimp only [boolScheme] at hn
    rw [toOuterMeasure_eq_zero fun kp hkp => ?_] at hn
    · linarith
    · have := hkp true true rfl false ((PMF.mem_support_iff _ _).mpr (by
        rw [uniformSanitize, Cslib.Probability.PMF.uniformOfFintype_apply]
        simp))
      simp at this
  obtain ⟨N, hN⟩ := hν.eventually_le 1
  have := (h0 (max N 2)).trans (hN (max N 2) (le_max_left _ _))
  have h2 : (2 : ℝ) ≤ (max N 2 : ℕ) := by exact_mod_cast le_max_right N 2
  rw [pow_one, le_div_iff₀ (by linarith)] at this
  linarith

end CSLibExtTest.Crypto.PPML.CiphertextSanitization
