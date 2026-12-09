/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.KeyRecovery

/-!
# Blind-guess baseline for key recovery

`Cslib.Crypto.KeyRecovery.keyRecoverySuccessRate_blindGuess` proves that the adversary
which outputs its uniformly sampled coin without querying the oracle recovers the uniform
secret key with probability exactly `1 / |K|`.

## Main results

* `Cslib.Crypto.KeyRecovery.keyRecoverySuccessRate_blindGuess`: the blind-guess success rate.

## References

* Bellare and Rogaway, *Introduction to Modern Cryptography*, §4.7, Definition 4.12,
  https://web.cs.ucdavis.edu/~rogaway/classes/227/spring05/book/main.pdf
* Boneh and Shoup, *A Graduate Course in Applied Cryptography*, v0.6, §4.1.1.3,
  https://toc.cryptobook.us/book.pdf
-/

@[expose] public section

namespace Cslib.Crypto.KeyRecovery

open Cslib.Crypto.Framework

open scoped Classical in
/-- **Blind-guess baseline for key recovery.** Let `K` and `X` be finite nonempty types and
`F : K → Equiv.Perm X`. The coin type is `K`, sampled uniformly and independently of the
uniform secret key. The adversary returns its coin `r` without making any oracle queries.
Its probability of recovering the sampled key is exactly `1 / |K|`.

Sources: Bellare and Rogaway, *Introduction to Modern Cryptography*, §4.7, Definition 4.12,
https://web.cs.ucdavis.edu/~rogaway/classes/227/spring05/book/main.pdf;
Boneh and Shoup, *A Graduate Course in Applied Cryptography*, v0.6, §4.1.1.3,
https://toc.cryptobook.us/book.pdf. -/
public theorem keyRecoverySuccessRate_blindGuess {K X : Type*} [Fintype K] [Nonempty K]
    [Fintype X] [Nonempty X] (F : K → Equiv.Perm X) :
    keyRecoverySuccessRate (fun r : K => OracleComp.done (X := X) (Y := X) r) F =
      1 / (Fintype.card K : ℝ) := by
  have hrun : ∀ (k r : K),
      OracleComp.run (fun x => F k x) (OracleComp.done (X := X) (Y := X) r) = r :=
    fun _ _ => rfl
  have hgame : keyRecoveryGame (fun r : K => OracleComp.done (X := X) (Y := X) r) F =
      (Cslib.Probability.PMF.uniformOfFintype (K × K)).map
        fun p : K × K => decide (p.2 = p.1) := by
    unfold keyRecoveryGame
    simp only [hrun]
    rw [← Cslib.Probability.PMF.uniformOfFintype_prod K K, PMF.map_bind]
    congr 1
    funext k
    rw [PMF.map_comp]
    rfl
  unfold keyRecoverySuccessRate
  rw [hgame, winProb_map_uniform]
  have hdiag : (Finset.univ.filter fun p : K × K => decide (p.2 = p.1) = true).card =
      Fintype.card K := by
    have h : Finset.univ.filter (fun p : K × K => decide (p.2 = p.1) = true) =
        Finset.univ.image (fun k : K => (k, k)) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · intro hdec
        have heq : p.2 = p.1 := of_decide_eq_true hdec
        exact ⟨p.1, Prod.ext rfl heq.symm⟩
      · rintro ⟨k, rfl⟩
        simp
    rw [h, Finset.card_image_of_injective _ (fun a b hab => by simpa using hab)]
    simp
  rw [hdiag, Fintype.card_prod]
  have hpos : (0 : ℝ) < Fintype.card K := by
    exact_mod_cast Fintype.card_pos
  push_cast
  field_simp

end Cslib.Crypto.KeyRecovery
