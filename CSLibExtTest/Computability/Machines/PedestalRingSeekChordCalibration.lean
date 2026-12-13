/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.PedestalRingSeekChordCalibration
public meta import CSLibExt.Computability.Machines.PedestalRingSeekChordCalibration

import Mathlib.Tactic
open SeekChord Finset
private def toll (i : Fin 4) : ℚ := if i=0 then 12 else 1
example : neighbor toll 0 = 3 ∧ chord 2 toll {0,1} = 4 := by
  norm_num [neighbor,chord,toll,Fin.sum_univ_four,Finset.sum_sdiff_eq_sub (Finset.subset_univ _)]
example : (∑ i ∈ ({0,1} : Finset (Fin 4)), (2+neighbor toll i)) = 8 ∧
    (∑ i ∈ ({2,3} : Finset (Fin 4)), (2+neighbor toll i)) = 6 := by
  norm_num [neighbor,toll,Fin.sum_univ_four]
