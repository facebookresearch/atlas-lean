/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.SymmetricKey.RandomIVStream

@[expose] public section

namespace Cslib.Crypto.Modes.Wanted

open Cslib.Crypto.Framework MetaMathlibExt.ComplexityTheory

/-- **Malleability of random-IV stream encryption.** For any key distribution and any
length-dependent keystream, `randomIVStream` encrypts `m` as
`iv ++ List.zipWith xor (ks k iv m.length).toList m`, drawing `iv` uniformly.
For every mask at least as long as `m`, keeping the IV and XORing the truncated mask into
the body produces a possible encryption of `List.zipWith xor m Δ` under the same key and
IV, and decrypts to that message. The transformation `maskBody n` takes only the ciphertext
and mask, independently of the key and keystream, and is polynomial-time computable under
the canonical bitstring encodings.

For two distinct messages of equal length, the explicit bit-flip adversary makes at most
one query, wins `ccaGame` with probability one, and has guessing advantage `1 / 2`.
Equal challenge lengths are required by Katz and Yung's Definition 1. Consequently,
families restricted to a positive fixed message length at each security parameter fail
`PolyQueryCCASecure`; nonempty adversary coin types rule out vacuous security. This is the
framework's polynomial-query formulation: it does not model adversaries' running time.

Source: J. Katz and M. Yung, *Unforgeable Encryption and Chosen Ciphertext Secure Modes of
Operation*, Fast Software Encryption (FSE 2000), LNCS 1978, Springer, 2001, pp. 284–299,
Sections 2 and 3.3. -/
theorem_wanted randomIVStreamMalleable :
    (∀ {K : Type} (n : ℕ) (gen : PMF K)
      (ks : K → List.Vector Bool n → (ℓ : ℕ) → List.Vector Bool ℓ),
      (∀ (k : K) (iv : List.Vector Bool n) (m Δ : List Bool), m.length ≤ Δ.length →
        maskBody n (ivStreamEnc ks k iv m, Δ) = ivStreamEnc ks k iv (List.zipWith xor m Δ) ∧
        maskBody n (ivStreamEnc ks k iv m, Δ) ∈
          ((randomIVStream n gen ks).enc k (List.zipWith xor m Δ)).support ∧
        (randomIVStream n gen ks).dec k (maskBody n (ivStreamEnc ks k iv m, Δ)) =
          some (List.zipWith xor m Δ)) ∧
      IsPolyTime (maskBody n) ∧
      ∀ m₀ m₁ : List Bool, m₀.length = m₁.length → m₀ ≠ m₁ →
        (bitFlipAdversary n m₀ m₁ (PMF.pure ())).QueryBounded 1 ∧
        ccaGame (randomIVStream n gen ks) (bitFlipAdversary n m₀ m₁ (PMF.pure ())) =
          PMF.pure true ∧
        ccaAdvantage (randomIVStream n gen ks) (bitFlipAdversary n m₀ m₁ (PMF.pure ())) =
          1 / 2) ∧
    ∀ {K : ℕ → Type} (ℓ L : ℕ → ℕ), (∀ s, 0 < L s) →
      ∀ (gen : (s : ℕ) → PMF (K s))
        (ks : (s : ℕ) → K s → List.Vector Bool (ℓ s) → (j : ℕ) → List.Vector Bool j)
        (R : ℕ → Type) [∀ s, Nonempty (R s)],
        ¬ PolyQueryCCASecure (fun s => randomIVStreamFixed (ℓ s) (L s) (gen s) (ks s)) R

end Cslib.Crypto.Modes.Wanted
