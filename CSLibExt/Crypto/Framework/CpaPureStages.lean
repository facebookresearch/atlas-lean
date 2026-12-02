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
when the scheme is embedded via `SymmEncScheme.ofEncScheme`. The experiment gives zero guessing
advantage against a zero-query adversary if the two messages it may select have identical
ciphertext laws, even when ciphertext laws differ for inadmissible pairs.

## References

* Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023),
  §2.2.2, Attack Game 2.1 (one-time semantic security). <https://toc.cryptobook.us/book.pdf>
* The zero-query decomposition follows `expRun_of_queryBounded_zero` in
  `CSLibExt/Crypto/SymmetricKey/PRG.lean`.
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

/-- **CPA experiment with pure stages.** If for every coin value `r` the first stage returns the
pair `m r` and the continuation `c ↦ OracleComp.done (guess r c)` without querying the oracle,
`cpaExp` samples `r`, encrypts the selected message under a fresh key, and applies `guess r` to the
ciphertext. Key generation, encryption, and the adversary's coins are modeled by arbitrary,
possibly nonuniform, probability mass functions. The carrier types need not be finite. -/
theorem cpaExp_eq_bind_map_of_run_eq_pure (S : SymmEncScheme M K C) (A : CPAAdversary M C R)
    {m : R → M × M} {guess : R → C → Bool}
    (h : ∀ r, A.run r = OracleComp.done (m r, fun c => OracleComp.done (guess r c))) (b : Bool) :
    cpaExp S A b = A.coins.bind fun r =>
      (S.gen.bind fun k => S.enc k (pick (m r) b)).map (guess r) := by
  simp only [cpaExp, h, OracleComp.done, FreeM.evalPMF_pure', PMF.pure_bind]
  rw [PMF.bind_comm S.gen A.coins]
  simp only [PMF.map_bind]
  rfl

/-- **Zero one-time advantage from equal admissible ciphertext laws.** If the adversary makes
zero encryption queries across both stages and only selects `Admissible` challenge pairs at
supported coin values, equality of the ciphertext laws for every `Admissible` pair suffices for
zero guessing advantage. The ciphertext laws average over key generation and encryption
randomness, and no equality is required for inadmissible pairs. Key generation, encryption,
and adversary randomness may be arbitrary, possibly nonuniform, probability mass functions.
The carrier types need not be finite. This generalizes the equal-length restriction of Boneh
and Shoup's one-time semantic-security game (§2.2.2, Attack Game 2.1). -/
theorem cpaAdvantage_eq_zero_of_equal_admissible_ciphertext_laws_of_queryBounded_zero
    (S : SymmEncScheme M K C) (A : CPAAdversary M C R) (Admissible : M → M → Prop)
    (hA : A.QueryBounded 0)
    (hPairs : ∀ r ∈ A.coins.support, ∀ out,
      A.run r = OracleComp.done out → Admissible out.1.1 out.1.2)
    (hLaw : ∀ m₀ m₁, Admissible m₀ m₁ →
      (S.gen.bind fun k => S.enc k m₀) = (S.gen.bind fun k => S.enc k m₁)) :
    cpaAdvantage S A = 0 := by
  choose out hout hcont using fun r => FreeM.eq_pure_of_isQueryBoundedWith_zero (hA r)
  choose guess hguess _ using fun r c => FreeM.eq_pure_of_isQueryBoundedWith_zero (hcont r c)
  have hpure (r : R) :
      A.run r = OracleComp.done ((out r).1, fun c => OracleComp.done (guess r c)) := by
    have hguess' : (out r).2 = (fun c => OracleComp.done (guess r c)) := funext (hguess r)
    rw [hout r, ← hguess']
  have hexp : cpaExp S A true = cpaExp S A false := by
    simp only [cpaExp_eq_bind_map_of_run_eq_pure S A hpure, pick_true, pick_false]
    simp only [← PMF.bindOnSupport_eq_bind A.coins]
    congr 1
    funext r hr
    rw [hLaw _ _ (hPairs r hr _ (hout r))]
  rw [cpaAdvantage_eq, hexp, advantage_self, zero_div]

end Cslib.Crypto.Framework
