/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Negligible
public import CSLibExt.Crypto.PublicKey.PublicKeyCpaKeyTest

/-!
# Replacing the public-key distribution in chosen-message security

When encryption is the same in both worlds, the difference of normalized CPA advantages is at most
twice the distinguishing advantage of the test that runs CPA on the supplied key and reports
success. The result is pointwise, so a negligible distinguishing advantage gives a negligible CPA
gap. The model does not impose a running-time bound on the test.

## References

* Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, January
  2023, §3.11 (Attack Game 3.3 and Definition 3.4) and §11.3.2 (CPA advantage in Attack Game 11.2).
  These give the advantage conventions; the replacement bound is the reduction described on the
  ATLAS roadmap page *Replacing the public-key distribution in chosen-message security*.
-/

public section

namespace Cslib.Crypto.Framework

/-- **Replacing the public-key distribution in chosen-message security.** For each security
parameter `n`, use the same public-key encryption algorithm in both schemes and the same CPA
adversary `A n`. Write `P₀` and `P₁` for the two public-key marginals and `D` for the fixed-key
CPA game with this encryption and adversary. The absolute gap between the normalized CPA
advantages `2 * |Pr[win] - 1/2|` is at most `2 * advantage (P₀.bind D) (P₁.bind D)` at each `n`.
Consequently, if the key test's distinguishing advantage is negligible over `n`, so is the gap.
In particular, that premise holds for computationally indistinguishable marginals whenever the
fixed-key test family is in the class of distinguishers covered by the hypothesis. The key
and coin types need not be finite, the key supports need not agree, and neither scheme needs a
correctness hypothesis. The advantage conventions are those of Boneh and Shoup, Attack Games
3.3 and 11.2 (with the latter restricted to one challenge). -/
theorem pubCpaAdvantage_key_replacement {M PK SK₀ SK₁ C R : ℕ → Type*}
    (S₀ : ∀ n, PKEScheme (M n) (PK n) (SK₀ n) (C n))
    (S₁ : ∀ n, PKEScheme (M n) (PK n) (SK₁ n) (C n))
    (hEnc : ∀ n, (S₀ n).enc = (S₁ n).enc)
    (A : ∀ n, PubCPAAdversary (M n) (PK n) (C n) (R n)) :
    let gap n := |2 * pubCpaAdvantage (S₀ n) (A n) - 2 * pubCpaAdvantage (S₁ n) (A n)|
    let keyAdv n :=
      let D := pubCpaKeyTest (S₀ n).enc (A n)
      advantage (((S₀ n).gen.map Prod.fst).bind D) (((S₁ n).gen.map Prod.fst).bind D)
    (∀ n, gap n ≤ 2 * keyAdv n) ∧ (NegligibleAdv keyAdv → NegligibleAdv gap) := by
  intro gap keyAdv
  have bound (n : ℕ) :
      |2 * pubCpaAdvantage (S₀ n) (A n) - 2 * pubCpaAdvantage (S₁ n) (A n)| ≤
        2 * advantage (pubCpaGame (S₀ n) (A n)) (pubCpaGame (S₁ n) (A n)) := by
    let G₀ := pubCpaGame (S₀ n) (A n)
    let G₁ := pubCpaGame (S₁ n) (A n)
    change |2 * guessAdvantage G₀ - 2 * guessAdvantage G₁| ≤ 2 * advantage G₀ G₁
    rw [guessAdvantage_eq_advantage_fairCoin, guessAdvantage_eq_advantage_fairCoin, abs_le]
    have h₀ := advantage_triangle G₀ G₁ fairCoin
    have h₁ := advantage_triangle G₁ G₀ fairCoin
    rw [advantage_comm G₁ G₀] at h₁
    constructor <;> linarith
  have h (n : ℕ) : gap n ≤ 2 * keyAdv n := by
    dsimp only [gap, keyAdv]
    simpa only [pubCpaGame_eq_bind_publicKey, ← hEnc n] using bound n
  exact ⟨h, fun hn => (hn.const_mul (a := 2) zero_le_two).mono h⟩

end Cslib.Crypto.Framework
