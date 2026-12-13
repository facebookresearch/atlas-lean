/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.QuantumPigeonhole
import Mathlib.Tactic.NormNum

noncomputable section

open Pigeonhole Matrix Complex Finset

namespace PigeonholeExamples

-- Five particles, three boxes, and a nonadjacent pair: the binary experiment is defined and
-- reports a collision with probability zero even though every basis configuration has one.
example : let x := productState 5 3 false
    let y := productState 5 3 true
    let P := fiberProjector (sameBox (m := 3) (0 : Fin 5) 4)
    ∃ h : 0 < totalWeight x y P,
      (conditionalLaw x y P h true : ℝ) = 0 ∧ (conditionalLaw x y P h false : ℝ) = 1 := by
  exact ((binary_exclusion (n := 5) (m := 3) (by decide) (by decide)).2 0 4 (by decide)).2

-- Aggregating the two equal-pair fibers gives amplitude zero, not a sum of probabilities.
example : let x := productState 3 2 false
    let y := productState 3 2 true
    let P := fiberProjector parityPattern
    transition x y (P 0) + transition x y (P 1) = 0 ∧
    Complex.normSq (transition x y (P 0)) + Complex.normSq (transition x y (P 1)) = 1 / 16 := by
  dsimp only; rw [joint_amplitude, joint_amplitude]
  norm_num [Complex.normSq_apply, Complex.div_re, Complex.div_im]; ring

-- The actual diagonal entries of the joint effect group each configuration with its complement.
example : let P := fiberProjector parityPattern 1
    P ![0, 0, 1] ![0, 0, 1] = 1 ∧ P ![1, 1, 0] ![1, 1, 0] = 1 ∧ P ![0, 1, 0] ![0, 1, 0] = 0 ∧
    P ![0, 0, 1] ![1, 1, 0] = 0 := by
  have h : (![0, 0, 1] : Fin 3 → Fin 2) ≠ ![1, 1, 0] := by decide
  simp [fiberProjector, h, parityPattern, Matrix.cons_val]

-- A mismatched pre- and postselection with a basis-resolving measurement has zero denominator:
-- in particular it cannot be passed to the conditional rule.
example : totalWeight (Ket.basis (0 : Fin 2)) (Ket.basis (1 : Fin 2))
    (fiberProjector (id : Fin 2 → Fin 2)) = 0 := by
  norm_num [totalWeight, transition, fiberProjector, Ket.basis, dotProduct, Matrix.mulVec_diagonal,
    Fin.sum_univ_two]

end PigeonholeExamples
