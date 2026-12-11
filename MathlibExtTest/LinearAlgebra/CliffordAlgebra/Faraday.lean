/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.CliffordAlgebra.Faraday
import Mathlib.Tactic.NormNum

/-! # Tests for the electromagnetic bivector -/

open CliffordAlgebra CliffordAlgebra.Faraday Matrix

private abbrev Q := QuadraticMap.weightedSumSquares ℝ (![1, -1, -1, -1] : Fin 4 → ℝ)
private abbrev γ (i : Fin 4) := ι Q (Pi.single i 1)

-- Crossed unit fields give a nonzero bivector with square zero. A nontrivial covariant
-- component rules out the zero field rather than merely checking its scalar square.
example : let F := electromagneticBivector ![1, 0, 0] ![0, 1, 0]
    F ≠ 0 ∧ F ^ 2 = 0 := by
  let : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  obtain ⟨_, hc, _, _, hs, _⟩ := electromagneticBivector_spec ![1, 0, 0] ![0, 1, 0]
  constructor
  · intro h
    have h01 := hc 0 1
    rw [h] at h01
    norm_num at h01
  · simpa [dotProduct, Fin.sum_univ_three] using hs

-- Parallel fields have no scalar contribution but a positive pseudoscalar contribution;
-- flipping the orientation of the pseudoscalar in the definition would fail this check.
example : (electromagneticBivector ![1, 0, 0] ![1, 0, 0]) ^ 2 =
    (2 : ℝ) • (γ 0 * γ 1 * γ 2 * γ 3) := by
  obtain ⟨_, _, _, _, hs, _⟩ := electromagneticBivector_spec ![1, 0, 0] ![1, 0, 0]
  simpa [dotProduct, Fin.sum_univ_three, γ] using hs

-- Even after an arbitrary rotor, electric and magnetic coordinates exist in the original
-- frame, and an initially crossed pair remains orthogonal.
example (R : spinGroup Q) :
    ∃ E' B', (R : CliffordAlgebra Q) * electromagneticBivector ![1, 0, 0] ![0, 1, 0] *
      reverse (R : CliffordAlgebra Q) = electromagneticBivector E' B' ∧ E' ⬝ᵥ B' = 0 := by
  obtain ⟨_, _, _, _, _, hR⟩ := electromagneticBivector_spec ![1, 0, 0] ![0, 1, 0]
  obtain ⟨_, _, ⟨E', B', he⟩, hinv⟩ := hR R
  exact ⟨E', B', he, by simpa [dotProduct, Fin.sum_univ_three] using (hinv E' B' he).2⟩
