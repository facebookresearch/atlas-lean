/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Fourier.BooleanCubeAffinity

@[expose] public section

namespace BooleanCube

open scoped BigOperators

/-- **Affinity testing and its Fourier formula.** For a Boolean function in the sign encoding,
the four-query identity holds for every triple exactly when the function is a signed Fourier
character. The test samples independent uniform `x, y, z`; its acceptance probability is
`1 / 2 + 1 / 2 * ∑ S, boolFourierCoeff n F S ^ 4`. Signed characters are accepted with probability
one, and acceptance probability at least `1 - ε` implies relative Hamming distance at most `ε`
from a signed character.

The hypothesis `hF` expresses Boolean outputs as `±1`. The cube operation `cubeMul` encodes XOR,
and the sign `s = 1 ∨ s = -1` encodes the constant bit of an affine function. Dimension zero is
allowed, and the soundness implication quantifies over every real `ε`.

Sources: R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014,
Exercise 1.29(a–c); M. Blum, M. Luby and R. Rubinfeld, "Self-Testing/Correcting with Applications
to Numerical Problems", Journal of Computer and System Sciences 47(3), 1993. -/
theorem_wanted affinity_testing_wanted {n : ℕ} (F : BoolCube n → ℝ)
    (hF : ∀ x, F x = 1 ∨ F x = -1) :
    ((∀ x y z, F x * F y * F z = F (cubeMul (cubeMul x y) z)) ↔
      ∃ (S : Finset (Fin n)) (s : ℝ), (s = 1 ∨ s = -1) ∧ F = fun x => s * cubeChi n S x) ∧
    (affinityAcceptProb F = 1 / 2 + 1 / 2 * ∑ S, boolFourierCoeff n F S ^ 4) ∧
    ((∃ (S : Finset (Fin n)) (s : ℝ), (s = 1 ∨ s = -1) ∧ F = fun x => s * cubeChi n S x) →
      affinityAcceptProb F = 1) ∧
    (∀ ε : ℝ, 1 - ε ≤ affinityAcceptProb F → ∃ (S : Finset (Fin n)) (s : ℝ),
      (s = 1 ∨ s = -1) ∧ boolDist F (fun x => s * cubeChi n S x) ≤ ε)

end BooleanCube

end
