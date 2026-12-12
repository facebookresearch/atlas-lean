/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.PublicKey.GoldwasserMicali

@[expose] public noncomputable section

namespace Cslib.Crypto.PublicKey.GoldwasserMicali

open Cslib.Crypto.Framework
open Cslib.Probability.PMF (uniformOfFintype)

/-- The one-query chosen-ciphertext adversary for Goldwasser–Micali encryption. It challenges with
`false` and `true`, multiplies the challenge by the public non-residue, decrypts the result, and
negates the returned bit. -/
def mulAdversary (N : ℕ) :
    PubCCAAdversary Bool (ZMod N)ˣ (ZMod N)ˣ Unit where
  coins := PMF.pure ()
  run y _ := .pure ((false, true), fun c =>
    .liftBind (y * c) fun m => .pure (!(m.getD false)))

/-- **Goldwasser–Micali encryption is malleable and not CCA secure.** Fix a nonzero modulus `N` and
any key distribution supported on valid Goldwasser–Micali keys. Multiplying an encryption by the
square of an independent uniform unit has exactly the law of a fresh encryption of the same bit.
Multiplying by the public non-residue `y` instead flips the bit: the displayed equality gives the
new encryption randomness explicitly. For every supported key this transformed ciphertext differs
from the challenge.

Consequently `mulAdversary` makes one decryption query, guesses the challenge bit with probability
one in both worlds of the public-key CCA experiment, and has guessing advantage exactly `1 / 2`.
These conclusions need no Jacobi-symbol or uniformity condition on key generation beyond validity.
The separate theorem `pubCpaAdvantage_eq_qrAdvantage` gives the exact one-bit passive-security
reduction to the repository's quadratic-residuosity experiment.

Sources: S. Goldwasser and S. Micali, “Probabilistic Encryption”, *Journal of Computer and System
Sciences* 28(2), 1984, §4.4, pp. 281–282 and §6.4, p. 297, for the encryption form and
rerandomization; J. Katz and Y. Lindell, *Introduction to Modern Cryptography*, 2nd edition, CRC
Press, 2014, Definition 11.8, for the CCA game. These sources do not prove the bit-flip identity or
the CCA attack. -/
theorem_wanted malleable_and_not_ccaSecure {N : ℕ} [NeZero N]
    (kgen : PMF ((ZMod N)ˣ × ℕ × ℕ))
    (hkgen : ∀ k ∈ kgen.support, IsKey N k) :
    (∀ (y : (ZMod N)ˣ) (b : Bool) (x : (ZMod N)ˣ),
      (uniformOfFintype (ZMod N)ˣ).map
          (fun s => encryptBit y b x * s ^ 2) =
        (scheme N kgen).enc y b) ∧
    (∀ (y : (ZMod N)ˣ) (b : Bool) (x : (ZMod N)ˣ),
      y * encryptBit y b x =
        encryptBit y (!b) (if b then y * x else x)) ∧
    (∀ k ∈ kgen.support, ∀ (b : Bool) (x : (ZMod N)ˣ),
      k.1 * encryptBit k.1 b x ≠ encryptBit k.1 b x) ∧
    (mulAdversary N).QueryBounded 1 ∧
    (∀ b : Bool, pubCcaExp (scheme N kgen) (mulAdversary N) b = PMF.pure b) ∧
    pubCcaAdvantage (scheme N kgen) (mulAdversary N) = 1 / 2

end Cslib.Crypto.PublicKey.GoldwasserMicali
