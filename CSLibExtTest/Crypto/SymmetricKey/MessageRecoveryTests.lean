/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.SymmetricKey.MessageRecovery
import Cslib.Crypto.Protocols.PerfectSecrecy.OneTimePad
import Mathlib.Tactic.NormNum

/-!
# Tests for message recovery from semantic security

* A recovery adversary whose guess is a fixed message succeeds with probability `1/|M|` against
  every scheme.
* The one-time pad on `L`-bit strings: every recovery adversary succeeds with probability exactly
  `2^{-L}`, and the one-time view of the pad is semantically secure with error `0`, so the
  hypothesis of the semantic-security bound can hold.
* The identity cipher on `L`-bit strings: outputting the ciphertext recovers the message, and the
  reduction's advantage `1 - 2^{-L}` meets the bound with equality. On one-bit strings the
  identity cipher is not semantically secure with error `1/4`, so that hypothesis is not trivial.
* The identity cipher on `{0, 00}`: the reduction submits pairs of different lengths, which the
  semantic-security game does not admit, and its advantage is `1/2`.
-/

namespace Cslib.Crypto.SymmetricKeyTests.MessageRecovery

open Cslib.Crypto.Framework Cslib.Crypto.Protocols.PerfectSecrecy Cslib.Probability.PMF
open Cslib.Crypto.PublicKey.SemanticSecurity Cslib.Crypto.SymmetricKey.MessageRecovery

private theorem card_bitVec (L : ℕ) : (Fintype.card (BitVec L) : ℝ) = 2 ^ L := by
  rw [← FinEnum.card_eq_fintypeCard, FinEnum.card_bitVec]
  push_cast
  rfl

/-! ## Guessing a fixed message -/

example {M K C : Type*} [Fintype M] [Nonempty M] [DecidableEq M] (S : SymmEncScheme M K C)
    (m₀ : M) : winProb (mrExp S ⟨PMF.pure (), fun _ _ => m₀⟩) = (Fintype.card M : ℝ)⁻¹ := by
  have h : mrExp S ⟨PMF.pure (), fun _ _ => m₀⟩ =
      (uniformOfFintype M).bind fun m => (PMF.pure m₀).map fun x => decide (x = m) := by
    refine congrArg _ (funext fun m => ?_)
    change (S.gen.bind fun k => (S.enc k m).bind fun _ =>
      (PMF.pure ()).map fun _ => decide (m₀ = m)) = _
    simp only [PMF.pure_map, PMF.bind_const]
  rw [h, winProb_uniform_bind_map]

/-! ## The one-time pad -/

private noncomputable abbrev pad (L : ℕ) : SymmEncScheme (BitVec L) (BitVec L) (BitVec L) :=
  SymmEncScheme.ofEncScheme (otp L)

private theorem pad_law (L : ℕ) (m : BitVec L) :
    ((pad L).gen.bind fun k => (pad L).enc k m) = uniformOfFintype (BitVec L) := by
  rw [SymmEncScheme.ofEncScheme_ciphertextDist, otp_ciphertextDist_eq_uniform]

-- The reduction has advantage `0` against the pad, so every recovery adversary succeeds with
-- probability exactly `2^{-L}`.
example {R : Type*} (L : ℕ) (A : MRAdversary (BitVec L) (BitVec L) R) :
    winProb (mrExp (pad L) A) = ((2 : ℝ) ^ L)⁻¹ := by
  have h0 := cpaAdvantage_eq_zero_of_equal_admissible_ciphertext_laws_of_queryBounded_zero
    (pad L) A.toSSAdversary (fun _ _ => True) (toSSAdversary_queryBounded A)
    (fun _ _ _ _ => trivial) (fun m₀ m₁ _ => by rw [pad_law, pad_law])
  rw [cpaAdvantage_eq, div_eq_zero_iff, advantage, abs_eq_zero, sub_eq_zero] at h0
  have h := winProb_mrExp_sub_inv_card (pad L) A
  rw [card_bitVec] at h
  rcases h0 with h0 | h0
  · linarith
  · norm_num at h0

-- The one-time view of the pad encrypts every message to a uniform string, so it has
-- indistinguishable encryptions and is semantically secure with error `0`.
private theorem pad_semanticallySecure {R : Type*} (L : ℕ) (coins : PMF R) (H T : Type*)
    [DecidableEq T] : SemanticallySecure (oneTimePKE (pad L)) (fun _ => L) coins H T 0 :=
  semanticallySecure_of_indSecure _ le_rfl (fun _ => 0) (fun _ => rfl)
    (fun D m m' _ => by simp [indAdvantage, indExp, oneTimePKE, pad_law]) H T

-- The semantic-security bound then holds with error `0`.
example {R : Type*} (L : ℕ) (A : MRAdversary (BitVec L) (BitVec L) R) :
    winProb (mrExp (pad L) A) ≤ ((2 : ℝ) ^ L)⁻¹ := by
  simpa using winProb_mrExp_le_of_semanticSecurity.2.1 L (pad L) A 0
    (pad_semanticallySecure L A.coins Unit (BitVec L))

/-! ## The identity cipher -/

example (L : ℕ) : winProb (mrExp (identityCipher (BitVec L)) (echo (BitVec L))) = 1 := by
  rw [mrExp_identityCipher_echo, winProb_pure]
  rfl

-- The identity cipher on one-bit strings is not semantically secure with error `1/4`: the bound
-- `1/2 + 1/4` would apply to the adversary that outputs the ciphertext, which always succeeds.
example : ¬ SemanticallySecure (oneTimePKE (identityCipher (BitVec 1))) (fun _ => 1)
    (echo (BitVec 1)).coins Unit (BitVec 1) (1 / 4) := fun h => by
  have := winProb_mrExp_le_of_semanticSecurity.2.1 1 (identityCipher (BitVec 1)) (echo (BitVec 1))
    (1 / 4) h
  rw [mrExp_identityCipher_echo, winProb_pure] at this
  norm_num at this

-- The reduction's advantage is `1 - 2^{-L}`, so the bound `1 ≤ 2^{-L} + (1 - 2^{-L})` is tight.
example (L : ℕ) :
    advantage (cpaExp (identityCipher (BitVec L)) (echo (BitVec L)).toSSAdversary false)
      (cpaExp (identityCipher (BitVec L)) (echo (BitVec L)).toSSAdversary true) =
      1 - ((2 : ℝ) ^ L)⁻¹ := by
  rw [advantage, cpaExp_toSSAdversary_true, mrExp_identityCipher_echo,
    winProb_cpaExp_toSSAdversary_false, card_bitVec, winProb_pure]
  have h : ((2 : ℝ) ^ L)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  simp only [ite_true]
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]

/-! ## The identity cipher on `{0, 00}` -/

-- The reduction draws `m₀ = 0` and `m₁ = 00` with positive probability, a pair of different
-- lengths that the semantic-security game does not admit.
example : ∃ ω ∈ (echo zeroOrDoubleZero).toSSAdversary.coins.support,
    (ω.1 : List Bool).length ≠ (ω.2.1 : List Bool).length := by
  refine ⟨(⟨[false], by decide⟩, ⟨[false, false], by decide⟩, ()), ?_, by decide⟩
  simp [MRAdversary.toSSAdversary, echo]

-- Its advantage is `1/2`: `1 ≤ 1/2 + 1/2`, so the bound holds for it.
example :
    advantage (cpaExp (identityCipher zeroOrDoubleZero) (echo zeroOrDoubleZero).toSSAdversary false)
      (cpaExp (identityCipher zeroOrDoubleZero) (echo zeroOrDoubleZero).toSSAdversary true) =
      1 / 2 := by
  have h2 : Fintype.card zeroOrDoubleZero = 2 := rfl
  rw [advantage, cpaExp_toSSAdversary_true, mrExp_identityCipher_echo,
    winProb_cpaExp_toSSAdversary_false, winProb_pure, h2]
  norm_num

end Cslib.Crypto.SymmetricKeyTests.MessageRecovery
