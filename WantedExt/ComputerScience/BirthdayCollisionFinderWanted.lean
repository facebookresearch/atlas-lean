/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.HashFunction
public import CSLibExt.Crypto.Hash.Birthday
public import CSLibExt.Crypto.Hash.BruteForceCollision
public import Cslib.Probability.PMF
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace Cslib.Crypto.BirthdayCollisionFinder

open Cslib.Crypto.BruteForceCollision
open Cslib.Crypto.Framework

/-- **The birthday collision-finder experiment.** Sample `s` messages uniformly and
independently from `M` and run the brute-force collision search `search` against `f` on the
sampled messages; the experiment outputs whether the search finds two distinct messages with
equal digests. -/
noncomputable def birthdayCollisionGame {M D : Type*} [Fintype M] [Nonempty M]
    [DecidableEq M] [DecidableEq D] (f : M → D) (s : ℕ) : PMF Bool :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin s → M)).map fun msgs =>
    ((search (List.ofFn msgs)).run f).isSome

/-- **The birthday collision finder.** Let `f : M → D` with `M, D` finite. Sampling `s`
independent uniform messages and searching their digests for a collision with distinct messages
makes `s` evaluations of `f`, never outputs a non-collision, and succeeds with probability at
least `1 - e ^ (-s * (s - 1) / (2 * |D|)) - C(s, 2) / |M|`. When `|M| ≥ 100 * |D|` and
`s = Nat.ceil (2 * Real.sqrt |D|) + 1`, the success probability is at least `1 / 2`. The bound
holds for every `f`, not only for regular functions: the digest-collision probability is
minimized when `f` is regular, where it is at least the birthday bound, minus the probability
that two of the sampled messages coincide.

`M` and `D` are required to be nonempty finite types with decidable equality: the source's
finite message and digest sets, where nonemptiness carries the uniform distributions and
decidable equality is needed by the search.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6,
2023, Lemma 8.2 (whose proof uses the birthday bound, Corollary B.2). -/
public theorem_wanted birthdayCollisionFinder {M D : Type*} [Fintype M] [Nonempty M]
    [DecidableEq M] [Fintype D] [Nonempty D] [DecidableEq D] (f : M → D) (s : ℕ) :
    (∀ msgs : Fin s → M, ((search (List.ofFn msgs)).queries f).length = s) ∧
    (∀ (msgs : Fin s → M) (p : M × M),
      (search (List.ofFn msgs)).run f = some p → IsCollision f p) ∧
    1 - Real.exp (-((s : ℝ) * ((s : ℝ) - 1) / (2 * (Fintype.card D : ℝ)))) -
        (s.choose 2 : ℝ) / (Fintype.card M : ℝ) ≤
      (birthdayCollisionGame f s true).toReal ∧
    ((100 * Fintype.card D ≤ Fintype.card M) →
      s = Nat.ceil (2 * Real.sqrt (Fintype.card D : ℝ)) + 1 →
      1 / 2 ≤ (birthdayCollisionGame f s true).toReal)

end Cslib.Crypto.BirthdayCollisionFinder
