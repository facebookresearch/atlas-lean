/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Hash.BruteForceCollision

@[expose] public section

namespace Cslib.Crypto.BruteForceCollision

open Cslib.Crypto.Framework

/-- **Brute-force collision search.** For a list `ms` of `s = ms.length` distinct messages,
`search ms` evaluates the oracle at every message, in order, using exactly `s` evaluations.
Every non-failing output is two distinct messages with equal digests. If `f : M → T` takes
values in a finite set `D` with `D.card < s`, the search does not fail and its collision finder
wins with probability `1`. For `ℓ`-bit digests, `2 ^ ℓ + 1` distinct messages suffice.

Decidable equality lets the search compare messages and digests. Only oracle evaluations
are counted; local comparisons are free. Probability is measured by `collAdvantage` for the
singleton-key, singleton-coin finder, whose fallback `(m₀, m₀)` is a non-collision.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6,
2023, Section 8.3. The search and its proved specification are `search` and `search_spec`. -/
theorem_wanted bruteForceCollisionSearch {M T : Type*} [DecidableEq M] [DecidableEq T]
    (ms : List M) (hms : ms.Nodup) :
    (∀ f : M → T, (search ms).queries f = ms) ∧
    (∀ (f : M → T) (p : M × M), (search ms).run f = some p → IsCollision f p) ∧
    (∀ (D : Finset T) (f : M → T), (∀ m, f m ∈ D) → D.card < ms.length →
      ((search ms).run f).isSome ∧
        ∀ m₀ : M, collAdvantage ⟨PMF.pure (), fun _ => f⟩ (finder f ms m₀) = 1) ∧
    (∀ (ℓ : ℕ) (f : M → BitVec ℓ), ms.length = 2 ^ ℓ + 1 →
      ((search ms).run f).isSome ∧
        ∀ m₀ : M, collAdvantage ⟨PMF.pure (), fun _ => f⟩ (finder f ms m₀) = 1)

end Cslib.Crypto.BruteForceCollision
