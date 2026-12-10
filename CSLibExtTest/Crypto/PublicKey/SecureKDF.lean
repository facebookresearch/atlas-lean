/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PublicKey.SecureKDF

/-!
# Tests for secure key derivation

Group security unfolds to `IsSecureKDF` for the secret `(r, g^γ)` and the side information `r`,
and a definition with no admissible distinguisher is secure.
-/

namespace CSLibExtTest.Crypto.PublicKey.SecureKDF

open Cslib.Crypto.KDF

example {S Z : ℕ → Type*} (ℓ : ℕ → ℕ) (H : (n : ℕ) → S n → (Fin (ℓ n) → Bool))
    (source : (n : ℕ) → PMF (S n × Z n)) : IsSecureKDF ℓ H source (fun _ => False) :=
  fun _ h => h.elim

end CSLibExtTest.Crypto.PublicKey.SecureKDF
