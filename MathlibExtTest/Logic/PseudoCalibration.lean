/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Logic.PseudoCalibration

/-! # Tests for the pseudo-calibration construction -/

namespace MathlibExt.Logic.PseudoCalibration

-- The empty monomial is `1` at every vertex set.
example (n : ℕ) (K : Finset (Fin n)) : monomialValue n ∅ K = 1 := by
  simp [monomialValue]

-- A monomial is `0` at a vertex set that misses one of its vertices.
example : monomialValue 2 {0} {1} = 0 := by
  simp [monomialValue]

-- The empty edge set touches no vertex.
example (n : ℕ) : vertices n ∅ = ∅ := by
  simp [vertices]

-- A coefficient whose vertex support exceeds the cutoff is dropped, whatever `ω`.
example (n τ : ℕ) (ω : ℝ) (S : Finset (Fin n)) (T : Finset (Fin (edgeCount n)))
    (h : τ < (vertices n T ∪ S).card) : truncatedCoefficient n ω τ S T = 0 := by
  simp [truncatedCoefficient, Nat.not_le.mpr h]

-- Within the cutoff the coefficient is the planted mixed moment `(ω / n) ^ |V(T) ∪ S|`.
example (n : ℕ) (ω : ℝ) (S : Finset (Fin n)) :
    truncatedCoefficient n ω S.card S ∅ = (ω / n) ^ S.card := by
  simp [truncatedCoefficient, vertices]

end MathlibExt.Logic.PseudoCalibration
