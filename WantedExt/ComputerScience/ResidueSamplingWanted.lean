/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
public import MathlibExt.Probability.TotalVariationDistance
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Log

@[expose] public section

namespace MathlibExt.Probability.TotalVariationDistance

/-- **Sampling residues by reducing uniform bit strings.** For a positive natural modulus `m`
and any natural bit length `k`, reduce a uniform integer in `Fin (2 ^ k)` modulo `m`.
This integer is the encoding of `k` independent fair bits. With `Fin m` as residue
representatives and its discrete measurable space, the resulting law has total variation
distance at most `m / 2^k` from uniform, and every residue has probability at least
`⌊2^k / m⌋ / 2^k`. Here natural division implements the floor.

For each natural `n`, taking `k = Nat.clog 2 m + n`, where `Nat.clog 2 m` is
`⌈log₂ m⌉`, gives distance at most `2 / 2^n`, and in fact at most `1 / 2^n`.
The latter bound with `m = q` samples exponents modulo a positive group order `q`
within distance `2^(-n)` of uniform. Zero bits and `2^k < m` are included.

Sources: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, draft
textbook, version 0.6 (2023), §3.11, Example 3.2 and Remark 23.5; D. E. Knuth,
*The Art of Computer Programming, Volume 2: Seminumerical Algorithms*, third edition,
Addison-Wesley (1997). -/
theorem_wanted uniformResidueBounds (m : ℕ) [NeZero m] :
    let p (k : ℕ) := (PMF.uniformFintype (Fin (2 ^ k))).map (fun x => Fin.ofNat m x.val)
    let u := PMF.uniformFintype (Fin m)
    (∀ k : ℕ,
      totalVariationDist (p k).toMeasure u.toMeasure ≤ (m : ℝ) / (2 : ℝ) ^ k ∧
      ∀ j : Fin m,
        ((2 ^ k / m : ℕ) : ℝ) / (2 : ℝ) ^ k ≤ ((p k) j).toReal) ∧
    ∀ n : ℕ,
      totalVariationDist (p (Nat.clog 2 m + n)).toMeasure u.toMeasure ≤ 2 / (2 : ℝ) ^ n ∧
      totalVariationDist (p (Nat.clog 2 m + n)).toMeasure u.toMeasure ≤ 1 / (2 : ℝ) ^ n

end MathlibExt.Probability.TotalVariationDistance

end
