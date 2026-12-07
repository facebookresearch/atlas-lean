/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.HashFunction

@[expose] public section

namespace Cslib.Crypto.SecondPreimage

open Cslib.Crypto.Framework
open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

/-- The restriction of an unkeyed hash to messages of length `n`, with a singleton key. -/
noncomputable def hashFamily (H : List Bool → List Bool) (n : ℕ) :
    HashFamily Unit (Fin n → Bool) (List Bool) where
  gen := PMF.pure ()
  hash _ m := H (List.ofFn m)

/-- A uniform tape of `k` independent random bits, represented as a list. -/
noncomputable def uniformCoins (k : ℕ) : PMF (List Bool) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin k → Bool)).map List.ofFn

/-- Uniform polynomial-time collision finders use a polynomial-length uniform random tape
and a single polynomial-time evaluator receiving the unary security parameter and that tape.
Output lists are truncated or padded with zeroes to obtain messages of length `n`. -/
def PPTCollisionFinder
    (C : (n : ℕ) → CollisionFinder Unit (Fin n → Bool) (List Bool)) : Prop :=
  ∃ q : Polynomial ℕ, ∃ B : List Bool × List Bool → List Bool × List Bool,
    IsPolyTime B ∧ ∀ n,
      (C n).coins = uniformCoins (q.eval n) ∧
      ∀ r, (C n).find () r =
        (fun i => (B (List.replicate n true, r)).1.getD i.val false,
         fun i => (B (List.replicate n true, r)).2.getD i.val false)

/-- The second-preimage experiment: independently uniform `n`-bit messages and `k` coin bits;
the adversary receives `(1ⁿ, m, r)` and succeeds exactly when its output is a distinct
`n`-bit message with the same digest. -/
noncomputable def secondPreimageSucc (H : List Bool → List Bool)
    (A : List Bool × List Bool × List Bool → List Bool) (n k : ℕ) : ℚ :=
  (Set.ncard {mr : (Fin n → Bool) × (Fin k → Bool) |
    let m := List.ofFn mr.1
    let m' := A (List.replicate n true, m, List.ofFn mr.2)
    m'.length = n ∧ IsCollision H (m, m')} : ℚ) / 2 ^ (n + k)

/-- Second-preimage resistance against every uniform polynomial-time adversary using
polynomially many independent fair random bits and receiving the unary security parameter
and a uniformly sampled message. -/
def SecondPreimageResistant (H : List Bool → List Bool) : Prop :=
  ∀ q : Polynomial ℕ, ∀ A : List Bool × List Bool × List Bool → List Bool,
    IsPolyTime A → Negligible (fun n => secondPreimageSucc H A n (q.eval n))

/-- **Collision resistance implies second-preimage resistance.** A polynomial-time hash
mapping `n`-bit messages to `out(n)`-bit digests is second-preimage resistant if it is
collision resistant against uniform probabilistic polynomial-time collision finders.
Here second-preimage resistance means that every polynomial-time adversary, given `1ⁿ`
and an independent uniform `n`-bit message `m`, finds a distinct `n`-bit message `m'` with
`H(m') = H(m)` with negligible probability.

Probabilistic polynomial time is represented by a uniform polynomial-time deterministic
evaluator and a polynomial-length tape of independent fair bits. The unkeyed hash is
instantiated in the keyed collision framework with a singleton key. Both experiments use
the fixed-length message domain; malformed second-preimage outputs fail.

Sources: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6,
2023; J. Katz and Y. Lindell, *Introduction to Modern Cryptography*, 3rd edition,
CRC Press, 2020. -/
theorem_wanted collisionResistant_implies_secondPreimageResistant
    (out : ℕ → ℕ) (H : List Bool → List Bool) (hH : IsPolyTime H)
    (hLength : ∀ m : List Bool, (H m).length = out m.length)
    (hCollision : CollisionResistant (hashFamily H) (fun _ => List Bool)
      PPTCollisionFinder) :
    SecondPreimageResistant H

end Cslib.Crypto.SecondPreimage

end
