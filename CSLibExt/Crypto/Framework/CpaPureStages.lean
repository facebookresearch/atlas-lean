/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Games
public import Cslib.Crypto.Protocols.PerfectSecrecy.Defs

/-!
# Ciphertext laws in the CPA experiment

If both adversary stages are pure once its coins are fixed, the challenge is the only use of
symmetric encryption in `cpaExp`. The adversary's guess is then a map of the ciphertext law
obtained by averaging over key generation. This law also agrees with CSLib's `ciphertextDist`
when the scheme is embedded via `SymmEncScheme.ofEncScheme`.
-/

public section

namespace Cslib.Crypto.Framework

variable {M K C R : Type*}

/-- **Ciphertext laws under the scheme embedding.** Sampling a key and then encrypting `m` in
`SymmEncScheme.ofEncScheme E` gives the ciphertext distribution of `m` in the original CSLib
scheme `E`. -/
theorem SymmEncScheme.ofEncScheme_ciphertextDist.{u} {M K C : Type u}
    (E : Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme M K C) (m : M) :
    ((ofEncScheme E).gen.bind fun k => (ofEncScheme E).enc k m) = E.ciphertextDist m := rfl

/-- **CPA experiment with pure stages.** If, after sampling coins `r`, the first stage returns the
pair `m r` and the continuation `c ↦ pure (guess r c)` without querying the oracle, `cpaExp`
samples `r`, encrypts the selected message under a fresh key, and applies `guess r` to the
ciphertext. Both the key distribution and the encryption PMFs are arbitrary. -/
theorem cpaExp_eq_bind_map_of_run_eq_pure (S : SymmEncScheme M K C) (A : CPAAdversary M C R)
    {m : R → M × M} {guess : R → C → Bool}
    (h : ∀ r, A.run r = pure (m r, fun c => pure (guess r c))) (b : Bool) :
    cpaExp S A b = A.coins.bind fun r =>
      (S.gen.bind fun k => S.enc k (pick (m r) b)).map (guess r) := by
  simp only [cpaExp, h, FreeM.evalPMF_pure, PMF.pure_bind]
  rw [PMF.bind_comm S.gen A.coins]
  simp only [PMF.map_bind]
  rfl

end Cslib.Crypto.Framework
