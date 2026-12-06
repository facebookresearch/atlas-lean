/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.Asymptotic
public import CSLibExt.Crypto.PublicKey.Assumptions
public import CSLibExt.Crypto.PublicKey.GoldwasserMicali

/-!
# Decisional composite residuosity

The DCR experiment and the specification of its parameterized hardness assumption.
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.CompositeResiduosity

open Cslib.Crypto.Framework
open Cslib.Probability.PMF (uniformOfFintype)

/-- A unit modulo `N²` is an N-th residue when it is the N-th power of a unit. -/
def IsNthResidue (N : ℕ) (z : (ZMod (N ^ 2))ˣ) : Prop :=
  ∃ r : (ZMod (N ^ 2))ˣ, r ^ N = z

/-- The uniform distribution on the N-th residues modulo `N²`. -/
noncomputable def uniformNthResidue (N : ℕ) [NeZero N] : PMF (ZMod (N ^ 2))ˣ := by
  classical
  letI : Nonempty {z : (ZMod (N ^ 2))ˣ // IsNthResidue N z} :=
    ⟨⟨1, 1, one_pow N⟩⟩
  exact (uniformOfFintype {z : (ZMod (N ^ 2))ˣ // IsNthResidue N z}).map Subtype.val

/-- The DCR experiment: `false` supplies a uniform N-th residue and `true` a uniform unit.
The modulus is drawn as in `Assumptions.factorGame`; the distinguisher receives only the
modulus and challenge. Coins are independent, as in `GoldwasserMicali.qrExp`. -/
noncomputable def dcrExp {R : Type*} (gen : PMF RSA.Key) (coins : PMF R)
    (D : (N : ℕ) → (ZMod (N ^ 2))ˣ → R → Bool) (b : Bool) : PMF Bool :=
  gen.bind fun key => coins.bind fun r =>
    (if b then uniformOfFintype (ZMod (key.n ^ 2))ˣ else uniformNthResidue key.n).map
      fun z => D key.n z r

/-- The absolute difference between the DCR distinguisher's acceptance probabilities. -/
noncomputable def dcrAdvantage {R : Type*} (gen : PMF RSA.Key) (coins : PMF R)
    (D : (N : ℕ) → (ZMod (N ^ 2))ˣ → R → Bool) : ℝ :=
  advantage (dcrExp gen coins D false) (dcrExp gen coins D true)

/-- **Decisional composite residuosity (DCR) assumption.** Relative to the parameters
`gen`, `coins`, and `Efficient`, this specifies the proposition that every efficient
distinguisher family given `N` has negligible advantage in distinguishing a uniform N-th
residue modulo `N²` from a uniform unit modulo `N²`.

`RSA.Key` supplies distinct prime factors and `N = p*q`. The support condition `hgen`
requires odd factors of equal bit length, and prime bit length at least the security
parameter `n`. For positive primes the bit length is `Nat.log2 p + 1`. The lower bound
requires the modulus size to grow with the security parameter; it supplements the page's
fixed-modulus description for the asymptotic formulation. `factorGame` itself imposes
no bit-length growth condition. Factors and RSA exponents are hidden from the distinguisher.

`Efficient` is the supplied class of distinguisher families, intended to encode probabilistic
polynomial time with the independent coins `coins n`; the framework leaves its machine
encoding unspecified. The wanted datum is a proposition `P` together with its defining
equivalence, not a proof of `P` or a claim of hardness for arbitrary parameter choices.

Sources: P. Paillier, "Public-Key Cryptosystems Based on Composite Degree Residuosity Classes",
EUROCRYPT 1999, LNCS 1592, 1999; J. Katz and Y. Lindell, *Introduction to Modern Cryptography*,
3rd edition, CRC Press, 2020. -/
def_wanted dcrAssumption (gen : ℕ → PMF RSA.Key)
    (hgen : ∀ n, ∀ key ∈ (gen n).support,
      Odd key.p ∧ Odd key.q ∧ Nat.log2 key.p = Nat.log2 key.q ∧ n ≤ Nat.log2 key.p + 1)
    (R : ℕ → Type*) (coins : (n : ℕ) → PMF (R n))
    (Efficient : ((n : ℕ) → (N : ℕ) → (ZMod (N ^ 2))ˣ → R n → Bool) → Prop) :
    {P : Prop // P ↔
      AsymptoticallySecure (fun n D => dcrAdvantage (gen n) (coins n) D) Efficient}

end Cslib.Crypto.PublicKey.CompositeResiduosity
