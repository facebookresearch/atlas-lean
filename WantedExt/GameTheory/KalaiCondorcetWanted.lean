/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Fourier.BooleanCubeNoiseStability
public import Mathlib.Data.Fintype.Perm

@[expose] public section

namespace BooleanCube

open scoped BigOperators

/-- **Kalai's formula for the probability of a Condorcet winner.** In a three-candidate
election with `n` voters and a Boolean rule `f`, independently uniform strict rankings give
probability `3 / 4 - (3 / 4) * boolNoiseStab (-1 / 3) (cubeVal ∘ f)` of a Condorcet winner.

Candidates `a`, `b`, `c` are `0`, `1`, `2` in `Fin 3`. A ranking is a permutation assigning
each candidate its position, with smaller positions preferred. The rule is applied to the
fixed oriented pairs `(a, b)`, `(b, c)`, `(c, a)`, with `true` meaning the first candidate
wins and `false` the second. Reverse-pair outcomes are the opposites of these outcomes.
A winner wins both of its pairwise elections. The finite expectation is uniform over all
profiles of the six strict rankings, so it is the probability that any such winner exists.
Boolean values represent signs via `cubeVal`; no additional condition on `f` is imposed.

Sources: R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014,
Theorem 2.56 and its proof, Section 2.5 (corrected electronic edition,
https://arxiv.org/abs/2105.10386); G. Kalai, "A Fourier-theoretic perspective on the Condorcet
paradox and Arrow's theorem", *Advances in Applied Mathematics* 29 (2002), 412–426,
https://doi.org/10.1016/S0196-8858(02)00023-4. -/
theorem_wanted probability_condorcet_winner_eq_noiseStab (n : ℕ) (f : BoolCube n → Bool) :
    (𝔼 profile : Fin n → Equiv.Perm (Fin 3),
      let ab := f (fun i => decide (profile i 0 < profile i 1))
      let bc := f (fun i => decide (profile i 1 < profile i 2))
      let ca := f (fun i => decide (profile i 2 < profile i 0))
      if (ab = true ∧ ca = false) ∨ (bc = true ∧ ab = false) ∨
          (ca = true ∧ bc = false) then (1 : ℝ) else 0) =
      3 / 4 - (3 / 4) * boolNoiseStab (-1 / 3) (cubeVal ∘ f)

end BooleanCube
