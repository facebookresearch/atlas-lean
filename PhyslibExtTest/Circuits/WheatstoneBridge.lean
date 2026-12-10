/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Circuits.WheatstoneBridge
import Mathlib.Tactic.NormNum

open PhyslibExt.Circuits.LinearMNAStamping
open PhyslibExt.Physics

namespace PhyslibExtTest.Circuits.WheatstoneBridge

/-- Node potentials of the unbalanced test bridge: ground `0`, top rail `6`,
midpoints `4` and `9 / 2`. -/
private noncomputable def testV : Fin 4 → ℝ := ![0, 6, 4, 9 / 2]

/-- Branch voltages of the unbalanced test bridge. -/
private noncomputable def testVb : Fin 5 → ℝ := ![2, 4, 3 / 2, 9 / 2, 6]

/-- Branch currents of the unbalanced test bridge: leg currents `2` and
`3 / 2`, source current `-7 / 2`. -/
private noncomputable def testI : Fin 5 → ℝ := ![2, 2, 3 / 2, 3 / 2, -7 / 2]

/-- The unbalanced test data satisfies the bridge equations for `E = 6` and
arms `1, 2, 1, 3`. -/
private theorem testHbridge : satisfiesBranchEquations
    (physicalIncidence ![1, 2, 1, 3, 1] ![2, 0, 3, 0, 0])
    {0, 1, 2, 3} ∅ ∅ {4} ![1, 2, 1, 3, 0] 0 0 ![0, 0, 0, 0, 6]
    0 0 (fun _ => testV) (fun _ => testVb) (fun _ => testI) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    norm_num [testV]
  · intro t
    ext e
    fin_cases e <;> norm_num [testV, testVb, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Fin.sum_univ_four, physicalIncidence,
      MathlibExt.Combinatorics.Graph.ArcNetwork.incidenceMatrix]
  · intro t
    ext n
    fin_cases n <;> norm_num [testI, Matrix.mulVec, dotProduct,
      Fin.sum_univ_five, physicalIncidence,
      MathlibExt.Combinatorics.Graph.ArcNetwork.incidenceMatrix]
  · intro t e he
    fin_cases e <;> simp_all [testVb, testI] <;> norm_num
  · intro t e he
    simp at he
  · intro t e he
    simp at he
  · intro t e he
    fin_cases e <;> simp_all [testVb]

/-- The unbalanced test bridge puts the top rail at the source voltage. -/
example : testV 1 = 6 := by
  have main := wheatstoneBridge_outputVoltage 6 1 2 1 3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) testV testVb testI testHbridge
  obtain ⟨hv1, _, _, _, _, _, _, _⟩ := main
  exact hv1

/-- The unbalanced test bridge has leg currents `2` and `3 / 2`. -/
example : testI 0 = 2 ∧ testI 1 = 2 ∧ testI 2 = 3 / 2 ∧ testI 3 = 3 / 2 := by
  have main := wheatstoneBridge_outputVoltage 6 1 2 1 3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) testV testVb testI testHbridge
  obtain ⟨_, ⟨hi0, hi1⟩, ⟨hi2, hi3⟩, _, _, _, _, _⟩ := main
  norm_num at hi0 hi1 hi2 hi3
  exact ⟨hi0, hi1, hi2, hi3⟩

/-- The midpoint potentials are the drops across the bottom arms. -/
example : testV 2 = 2 * testI 1 ∧ testV 3 = 3 * testI 3 := by
  have main := wheatstoneBridge_outputVoltage 6 1 2 1 3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) testV testVb testI testHbridge
  obtain ⟨_, _, _, ⟨hd2, hd3⟩, _, _, _, _⟩ := main
  exact ⟨hd2, hd3⟩

/-- The midpoint potentials evaluate to `4` and `9 / 2`. -/
example : testV 2 = 4 ∧ testV 3 = 9 / 2 := by
  have main := wheatstoneBridge_outputVoltage 6 1 2 1 3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) testV testVb testI testHbridge
  obtain ⟨_, _, _, _, ⟨hp2, hp3⟩, _, _, _⟩ := main
  norm_num at hp2 hp3
  exact ⟨hp2, hp3⟩

/-- The ordered output reading is the nonzero value `-1 / 2`. -/
example : testV 2 - testV 3 = -1 / 2 := by
  have main := wheatstoneBridge_outputVoltage 6 1 2 1 3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) testV testVb testI testHbridge
  obtain ⟨_, _, _, _, _, hVout, _, _⟩ := main
  have hVout' : testV 2 - testV 3 = 6 * (2 / (1 + 2) - 3 / (1 + 3)) := hVout
  norm_num [hVout']

/-- Exchanging the detector terminals negates the reading. -/
example : testV 3 - testV 2 = -(testV 2 - testV 3) := by
  have main := wheatstoneBridge_outputVoltage 6 1 2 1 3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) testV testVb testI testHbridge
  obtain ⟨_, _, _, _, _, _, hSymm, _⟩ := main
  exact hSymm

/-- Node potentials of the balanced test bridge: ground `0`, top rail `10`,
both midpoints `5`. -/
private def testVeq : Fin 4 → ℝ := ![0, 10, 5, 5]

/-- Branch voltages of the balanced test bridge. -/
private def testVbeq : Fin 5 → ℝ := ![5, 5, 5, 5, 10]

/-- Branch currents of the balanced test bridge: leg currents `5 / 2`,
source current `-5`. -/
private noncomputable def testIeq : Fin 5 → ℝ := ![5 / 2, 5 / 2, 5 / 2, 5 / 2, -5]

/-- The balanced test data satisfies the bridge equations for `E = 10` and
four equal arms of `2`. -/
private theorem testHbridgeEq : satisfiesBranchEquations
    (physicalIncidence ![1, 2, 1, 3, 1] ![2, 0, 3, 0, 0])
    {0, 1, 2, 3} ∅ ∅ {4} ![2, 2, 2, 2, 0] 0 0 ![0, 0, 0, 0, 10]
    0 0 (fun _ => testVeq) (fun _ => testVbeq) (fun _ => testIeq) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    norm_num [testVeq]
  · intro t
    ext e
    fin_cases e <;> norm_num [testVeq, testVbeq, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Fin.sum_univ_four, physicalIncidence,
      MathlibExt.Combinatorics.Graph.ArcNetwork.incidenceMatrix]
  · intro t
    ext n
    fin_cases n <;> norm_num [testIeq, Matrix.mulVec, dotProduct,
      Fin.sum_univ_five, physicalIncidence,
      MathlibExt.Combinatorics.Graph.ArcNetwork.incidenceMatrix]
  · intro t e he
    fin_cases e <;> simp_all [testVbeq, testIeq] <;> norm_num
  · intro t e he
    simp at he
  · intro t e he
    simp at he
  · intro t e he
    fin_cases e <;> simp_all [testVbeq]

/-- Four equal arms give midpoint potentials `E / 2` and zero output, with
the source on. -/
example : testVeq 2 = 10 / 2 ∧ testVeq 3 = 10 / 2 ∧ testVeq 2 - testVeq 3 = 0 := by
  have main := wheatstoneBridge_outputVoltage 10 2 2 2 2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) testVeq testVbeq testIeq testHbridgeEq
  obtain ⟨_, _, _, _, _, _, _, heq⟩ := main
  have h := heq ⟨rfl, rfl, rfl⟩
  obtain ⟨h2, h3, h0⟩ := h
  exact ⟨h2, h3, h0⟩

end PhyslibExtTest.Circuits.WheatstoneBridge
