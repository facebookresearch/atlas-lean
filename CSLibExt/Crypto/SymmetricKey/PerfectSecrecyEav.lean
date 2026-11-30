/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.CpaPureStages

/-!
# Perfect secrecy gives zero one-time semantic-security advantage

When a symmetric cipher has equal ciphertext laws on each admissible challenge pair, every
adversary that asks no encryption queries in either stage and selects only admissible pairs has
zero guessing advantage. The messages and the guessing rule may both depend on the adversary's
coins. In particular, global perfect secrecy works for any admissibility predicate. For a
length-revealing one-time pad, it suffices that the two selected messages have the same length;
that common length need not be fixed across runs.

## References

* Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023),
  Definition 2.1 and Theorem 2.1 (ciphertext laws), §2.2.2, Attack Game 2.1 (one-time semantic
  security), and Examples 2.1, 2.2 and 2.5 and Theorem 2.2 (one-time pads).
  <https://toc.cryptobook.us/book.pdf>
* C. E. Shannon, *Communication Theory of Secrecy Systems*, Bell System Technical Journal
  28(4), 656–715 (1949), §10, Theorem 6 (perfect secrecy).
* The zero-query decomposition follows `expRun_of_queryBounded_zero` in
  `CSLibExt/Crypto/SymmetricKey/PRG.lean`.
-/

public section

namespace Cslib.Crypto.Framework

/-- **Perfect secrecy implies zero one-time semantic-security advantage.** Suppose the two
challenge messages selected at each supported adversary coin value are `Admissible` and the
ciphertext laws of every `Admissible` pair coincide, averaging over key generation and any
randomness in encryption. If the adversary makes zero encryption queries across both stages,
its guessing advantage `|Pr[correct guess] - 1/2|` is zero. There is no restriction on
computation, key or coin distributions, type cardinalities, or decryption, and ciphertext
laws of nonadmissible pairs need not agree.

This uses the one-time game of Boneh and Shoup, §2.2.2, Attack Game 2.1, with an arbitrary
admissibility relation in place of equal length and the guessing normalization (half the
absolute difference in the probabilities of guessing `1` in the two worlds). -/
theorem cpaAdvantage_eq_zero_of_equal_admissible_ciphertext_laws {M K C R : Type*}
    (S : SymmEncScheme M K C) (A : CPAAdversary M C R) (Admissible : M → M → Prop)
    (hA : A.QueryBounded 0)
    (hPairs : ∀ r ∈ A.coins.support, ∀ out, A.run r = .pure out → Admissible out.1.1 out.1.2)
    (hLaw : ∀ m₀ m₁, Admissible m₀ m₁ →
      (S.gen.bind fun k => S.enc k m₀) = (S.gen.bind fun k => S.enc k m₁)) :
    cpaAdvantage S A = 0 := by
  choose out hout hcont using fun r => FreeM.eq_pure_of_isQueryBoundedWith_zero (hA r)
  choose guess hguess _ using fun r c => FreeM.eq_pure_of_isQueryBoundedWith_zero (hcont r c)
  have hpure (r : R) : A.run r = .pure ((out r).1, fun c => .pure (guess r c)) := by
    rw [hout r, ← show (out r).2 = (fun c => .pure (guess r c)) from funext (hguess r)]
  have hexp : cpaExp S A true = cpaExp S A false := by
    simp only [cpaExp_eq_bind_map_of_run_eq_pure S A hpure, pick_true, pick_false]
    simp only [← PMF.bindOnSupport_eq_bind A.coins]
    congr 1
    funext r hr
    rw [hLaw _ _ (hPairs r hr _ (hout r))]
  rw [cpaAdvantage_eq, hexp, advantage_self, zero_div]

end Cslib.Crypto.Framework
