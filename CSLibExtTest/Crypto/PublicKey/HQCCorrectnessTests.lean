/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PublicKey.HQCCorrectness

/-!
# Tests for decryption correctness of HQC

With all coins zero the decoder input is the codeword itself and decryption returns the message;
with only the encryption error nonzero the decoder input is the codeword plus the truncated
error; and when the decoding radius is at least the code length, decryption never fails.
-/

namespace Cslib.Crypto.HQCCorrectnessTests

open Cslib.Crypto.HQC CodingTheory

variable {F : Type*} [Field F] [Fintype F] {n n₁ n₂ k d : ℕ} {R : CyclicModel n}
  {P : Parameters n} {C : PublicCode F n₁ n₂ k d} {hln : n₁ * n₂ ≤ n}

-- Multiplying by the zero word gives zero in a cyclic model.
theorem zero_mul (a : Word n) : R.mul 0 a = 0 := by
  simp [CyclicModel.mul]

-- With `x = r₁ = r₂ = e = 0`, decryption returns the message for every `h` and `y`.
example (S : Specification R P C hln) (m : Word k) (h y : Word n) :
    S.scheme.dec y (encryptionCoins R hln (LinearCode.encode C.generator m)
      (h, 0 + R.mul h y) 0 0 0) = some m := by
  refine (S.decryption_correctness m).2.1 h 0 y 0 0 0 ?_
  have h0 : truncate hln (0 : Word n) = 0 := rfl
  simp [zero_mul, h0]

-- With `x = r₁ = r₂ = 0`, the decoder input is the codeword plus the truncated error `e`.
example (S : Specification R P C hln) (m : Word k) (h y e : Word n) :
    (encryptionCoins R hln (LinearCode.encode C.generator m) (h, 0 + R.mul h y) 0 0 e).2 -
        truncate hln (R.mul (encryptionCoins R hln (LinearCode.encode C.generator m)
          (h, 0 + R.mul h y) 0 0 e).1 y) =
      LinearCode.encode C.generator m + truncate hln e := by
  rw [(S.decryption_correctness m).1 h 0 y 0 0 e]
  simp [zero_mul]

-- When the decoding radius is at least the code length `n₁ n₂`, every truncated error is within
-- it, so the probability of a decryption failure is zero.
example (S : Specification R P C hln) (m : Word k) (hC : n₁ * n₂ ≤ C.radius) :
    (S.scheme.gen.bind fun kp => (S.scheme.enc kp.1 m).map (S.scheme.dec kp.2)).toOuterMeasure
      {o | o ≠ some m} = 0 := by
  refine le_antisymm (((S.decryption_correctness m).2.2).trans (le_of_eq ?_)) zero_le
  have hdec : ∀ x y r₁ r₂ e : Word n,
      C.decoder (LinearCode.encode C.generator m + truncate hln (R.mul x r₂ - R.mul r₁ y + e)) =
        some m := fun x y r₁ r₂ e =>
    C.decode_small_error m _ ((hammingNorm_le_card_fintype).trans (by simpa using hC))
  simp only [hdec, PMF.bind_const]
  rw [show (fun _ : Word n => some m) = Function.const (Word n) (some m) from rfl, PMF.map_const,
    PMF.toOuterMeasure_pure_apply]
  simp

end Cslib.Crypto.HQCCorrectnessTests
