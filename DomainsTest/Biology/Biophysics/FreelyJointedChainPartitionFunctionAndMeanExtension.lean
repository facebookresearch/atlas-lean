/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.FreelyJointedChainPartitionFunctionAndMeanExtension
import Mathlib.Tactic.NormNum

/-!
# Freely jointed chain force–extension tests

The examples apply
`WantedExt.Biology.Biophysics.FreelyJointedChainWanted.partitionFunction_and_meanExtension`
to a two-segment chain with positive physical parameters and a concrete unit direction,
at positive, negative, and zero force. A further example checks the empty chain.
-/

namespace DomainsTest.Biology.Biophysics.FreelyJointedChainPartitionFunctionAndMeanExtension

open WantedExt.Biology.Biophysics.FreelyJointedChainWanted

private noncomputable def direction : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1

private lemma direction_unit : ‖direction‖ = 1 := by
  simp [direction]

example :
    partitionFunction 2 2 3 5 direction 3 = (4 * Real.pi * sinhc (5 / 2)) ^ 2 ∧
      HasDerivAt (fun g => Real.log (partitionFunction 2 2 3 5 direction g))
        (meanExtension 2 2 3 5 direction 3 / 6) 3 ∧
      meanExtension 2 2 3 5 direction 3 = 10 * langevin (5 / 2) := by
  convert partitionFunction_and_meanExtension 2 2 3 5 (by norm_num) (by norm_num)
    (by norm_num) direction direction_unit 3 using 1 <;> norm_num

example :
    partitionFunction 2 2 3 5 direction (-3) = (4 * Real.pi * sinhc (-5 / 2)) ^ 2 ∧
      HasDerivAt (fun g => Real.log (partitionFunction 2 2 3 5 direction g))
        (meanExtension 2 2 3 5 direction (-3) / 6) (-3) ∧
      meanExtension 2 2 3 5 direction (-3) = 10 * langevin (-5 / 2) := by
  convert partitionFunction_and_meanExtension 2 2 3 5 (by norm_num) (by norm_num)
    (by norm_num) direction direction_unit (-3) using 1 <;> norm_num

example :
    partitionFunction 2 2 3 5 direction 0 = (4 * Real.pi) ^ 2 ∧
      HasDerivAt (fun g => Real.log (partitionFunction 2 2 3 5 direction g)) 0 0 ∧
      meanExtension 2 2 3 5 direction 0 = 0 := by
  have h := partitionFunction_and_meanExtension 2 2 3 5 (by norm_num) (by norm_num)
    (by norm_num) direction direction_unit 0
  have hm : meanExtension 2 2 3 5 direction 0 = 0 := by simpa [langevin] using h.2.2
  simpa [sinhc, langevin, hm] using h

example :
    partitionFunction 0 2 3 5 direction 3 = 1 ∧
      HasDerivAt (fun g => Real.log (partitionFunction 0 2 3 5 direction g)) 0 3 ∧
      meanExtension 0 2 3 5 direction 3 = 0 := by
  have h := partitionFunction_and_meanExtension 0 2 3 5 (by norm_num) (by norm_num)
    (by norm_num) direction direction_unit 3
  have hm : meanExtension 0 2 3 5 direction 3 = 0 := by simpa using h.2.2
  simpa [hm] using h

end DomainsTest.Biology.Biophysics.FreelyJointedChainPartitionFunctionAndMeanExtension
