/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Logic.PseudoCalibrationPseudoCalibration
import Mathlib.Tactic.NormNum

/-!
# Pseudo-calibration tests

A three-vertex graph, a nonempty monomial, a genuine edge character, and inclusion probability
one half exercise retained coefficients, discarded coefficients, planted mixed moments, null
averages, and exact fooling with a nonzero coefficient array.
-/

namespace MathlibExtTest.Logic.PseudoCalibrationPseudoCalibration

open scoped BigOperators
open MathlibExt.Logic.PseudoCalibration
open MathlibExt.Logic.PseudoCalibrationWanted

private noncomputable def edgeIndex : Fin (edgeCount 3) :=
  (edgeAt 3).symm ⟨s((0 : Fin 3), (1 : Fin 3)), by decide⟩

private noncomputable def edgeTerm : Finset (Fin (edgeCount 3)) := {edgeIndex}

private def monomial : Monomial 3 1 := ⟨{0}, by simp⟩

private theorem union_card : (vertices 3 edgeTerm ∪ monomial.val).card = 2 := by
  simp [vertices, edgeTerm, edgeIndex, monomial, Sym2.toFinset_mk_eq]

example :
    BooleanCube.boolFourierCoeff (edgeCount 3)
      (fun b => moment 3 (3 / 2) 2 monomial.val (graphOfCube 3 b)) edgeTerm = 1 / 4 ∧
    plantedMean 3 (3 / 2)
      (fun G K => character 3 edgeTerm G * monomialValue 3 monomial.val K) = 1 / 4 ∧
    nullMean 3 (fun G => moment 3 (3 / 2) 2 monomial.val G * character 3 edgeTerm G) =
      1 / 4 := by
  have h := (pseudoCalibration 3 1 2 (3 / 2) (by norm_num) (by norm_num) (by norm_num)).1
    monomial edgeTerm
  norm_num [truncatedCoefficient, union_card] at h
  exact ⟨h.1.trans h.2.1, h.2⟩

example :
    BooleanCube.boolFourierCoeff (edgeCount 3)
      (fun b => moment 3 (3 / 2) 1 monomial.val (graphOfCube 3 b)) edgeTerm = 0 ∧
    plantedMean 3 (3 / 2)
      (fun G K => character 3 edgeTerm G * monomialValue 3 monomial.val K) = 1 / 4 ∧
    nullMean 3 (fun G => moment 3 (3 / 2) 1 monomial.val G * character 3 edgeTerm G) = 0 := by
  have h := (pseudoCalibration 3 1 1 (3 / 2) (by norm_num) (by norm_num) (by norm_num)).1
    monomial edgeTerm
  norm_num [truncatedCoefficient, union_card] at h
  exact h

private noncomputable def coefficients (S : Monomial 3 1)
    (T : Finset (Fin (edgeCount 3))) : ℝ :=
  if S = monomial ∧ T = edgeTerm then 2 else 0

example :
    nullMean 3 (fun G => pseudoExpectation 3 1 (3 / 2) 2 G
      (fun S => ∑ T, coefficients S T * character 3 T G)) =
    plantedMean 3 (3 / 2) (fun G K => polynomialValue 3 1
      (fun S => ∑ T, coefficients S T * character 3 T G) K) := by
  apply (pseudoCalibration 3 1 2 (3 / 2) (by norm_num) (by norm_num) (by norm_num)).2
  intro S T h
  have hterm : S = monomial ∧ T = edgeTerm := by
    by_contra hterm
    simp [coefficients, hterm] at h
  rcases hterm with ⟨rfl, rfl⟩
  exact le_of_eq union_card

end MathlibExtTest.Logic.PseudoCalibrationPseudoCalibration
