/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.KEMDEMPublicKey

/-!
# Tests for the public key in the KEM experiment of hybrid encryption

All tests use `G2 = Multiplicative (ZMod 2)`.

* `pkKeyKEM G2` is correct: decapsulating the empty encapsulation returns the secret key.
* An adversary whose guess depends only on the candidate key ignores the public key and has KEM
  advantage `0` against `pkKeyKEM G2`.
* The adversary that compares the candidate key with the public key does not ignore the public
  key. The real key always equals the public key, and a uniform key does with probability `1/2`,
  so its KEM advantage is `1/4`: `pkKeyKEM G2` is not secure against adversaries that see the
  public key, as the first item of `hybrid_cpa_needs_public_key` requires.
* The hybrid of `pkKeyKEM G2` and the one-time pad encrypts `m` under the public key `pk` as
  `((), pk * m)`, and the adversary that decrypts under the public key has CPA advantage `1/2`.
* The constant family `G2` with the class consisting of one family of decrypting adversaries
  satisfies the hypotheses of the last item of `hybrid_cpa_needs_public_key`, so the hybrid
  schemes are not `PubCPASecure` against that class.
-/

@[expose] public section

namespace Cslib.Crypto.KEMDEMPublicKeyTests

open Cslib.Crypto.PublicKey.KEM Cslib.Crypto.Framework Finset
open Cslib.Probability.PMF (uniformOfFintype)

/-- The group `ZMod 2`, written multiplicatively. -/
abbrev G2 := Multiplicative (ZMod 2)

/-! ### The KEM whose key is its public key -/

example : (pkKeyKEM G2).Correct := pkKeyKEM_correct

example : (pkKeyKEM G2).decaps (Multiplicative.ofAdd 1) () = some (Multiplicative.ofAdd 1) := rfl

example : (pkKeyKEM G2).encaps 1 = PMF.pure (1, ()) := rfl

/-! ### An adversary that ignores the public key -/

/-- A KEM adversary that guesses "uniform key" exactly when the candidate key is `1`. -/
noncomputable def keyTest : KEMAdversary G2 Unit G2 Unit where
  coins := PMF.pure ()
  guess _ _ k _ := decide (k = 1)

example : keyTest.IgnoresPK := fun _ _ => rfl

example : kemAdvantage (pkKeyKEM G2) keyTest = 0 :=
  kemAdvantage_pkKeyKEM_of_ignoresPK fun _ _ => rfl

/-! ### An adversary that sees the public key -/

/-- A KEM adversary that guesses "uniform key" exactly when the candidate key differs from the
public key. -/
noncomputable def pkTest : KEMAdversary G2 Unit G2 Unit where
  coins := PMF.pure ()
  guess pk _ k _ := !decide (k = pk)

example : ¬ pkTest.IgnoresPK := fun h => by
  have := congrFun (congrFun (congrFun (h 1 (Multiplicative.ofAdd 1)) ()) 1) ()
  revert this
  decide

theorem kemExp_pkKeyKEM_pkTest_false : kemExp (pkKeyKEM G2) pkTest false = PMF.pure false := by
  simp [kemExp, pkKeyKEM, challengeKey, pkTest, PMF.pure_map]

theorem kemExp_pkKeyKEM_pkTest_true :
    kemExp (pkKeyKEM G2) pkTest true =
      (uniformOfFintype (G2 × G2)).map fun p => !decide (p.2 = p.1) := by
  rw [← Cslib.Probability.PMF.uniformOfFintype_prod]
  simp [kemExp, pkKeyKEM, challengeKey, pkTest, PMF.map_bind, PMF.map_comp, Function.comp_def,
    PMF.bind_map]

/-- **KEM advantage `1/4`**: the real key is always the public key, a uniform key is the public
key with probability `1/2`. -/
example : kemAdvantage (pkKeyKEM G2) pkTest = 1 / 4 := by
  have h : winProb (kemExp (pkKeyKEM G2) pkTest true) = 1 / 2 := by
    rw [kemExp_pkKeyKEM_pkTest_true, winProb_map_uniform]
    have hc : (univ.filter fun p : G2 × G2 => (!decide (p.2 = p.1)) = true).card = 2 := by
      decide
    rw [hc]
    simp [Fintype.card_prod]
    norm_num
  rw [kemAdvantage_eq, advantage, h, kemExp_pkKeyKEM_pkTest_false]
  norm_num

/-! ### Hybrid encryption under a key contained in the public key -/

/-- The public key `pk = ofAdd 1` encrypts `m = ofAdd 1` as `((), pk * m) = ((), 1)`. -/
example : (hybrid (pkKeyKEM G2) (otpDEM G2)).enc (Multiplicative.ofAdd 1)
    (Multiplicative.ofAdd 1) = PMF.pure ((), 1) := by
  have h : (otpDEM G2).enc (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) = PMF.pure 1 := rfl
  simp only [hybrid, pkKeyKEM, PMF.pure_bind, h, PMF.pure_map]

/-- **CPA advantage `1/2`**: decrypting under the public key always recovers the challenge
message. -/
example : pubCpaAdvantage (hybrid (pkKeyKEM G2) (otpDEM G2))
    (pkDecryptAdversary (otpDEM G2) 1 (Multiplicative.ofAdd 1) (PMF.pure ())) = 1 / 2 :=
  pubCpaAdvantage_hybrid_pkKeyKEM_pkDecryptAdversary rfl (otpDEM_correct G2) (by decide) _

/-- The last item of `hybrid_cpa_needs_public_key` for the constant family `G2`: the class that
consists of one family of decrypting adversaries satisfies its hypotheses. -/
example : ¬ PubCPASecure (fun _ => hybrid (pkKeyKEM G2) (otpDEM G2)) (fun _ => Unit)
    (· = fun _ => pkDecryptAdversary (otpDEM G2) 1 (Multiplicative.ofAdd 1) (PMF.pure ())) :=
  (hybrid_cpa_needs_public_key.2.2.2 fun _ => G2).2.2.2.2 (fun _ => Unit) _ (fun _ => 1)
    (fun _ => Multiplicative.ofAdd 1) (fun _ => PMF.pure ()) (fun _ => by decide) rfl

end Cslib.Crypto.KEMDEMPublicKeyTests
