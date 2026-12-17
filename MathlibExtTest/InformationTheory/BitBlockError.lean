/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.BitBlockError

-- When both bits always fail together, the bit error rate equals the block error rate.
example : let w : (Fin 2 → Bool) × (Fin 2 → Bool) := (fun _ => false, fun _ => true)
    let p := PMF.pure w
    ((∑ i : Fin 2, ∑ v, if v.1 i ≠ v.2 i then (p v).toReal else 0) / 2 : ℝ) = 1 := by
  classical
  let w : (Fin 2 → Bool) × (Fin 2 → Bool) := (fun _ => false, fun _ => true)
  have h (i : Fin 2) : (∑ v, if v.1 i ≠ v.2 i then (PMF.pure w v).toReal else 0) = 1 := by
    rw [Finset.sum_eq_single w]
    · simp [w]
    · intro b _ hb
      simp [PMF.pure_apply, hb]
    · simp
  dsimp only
  change (∑ i : Fin 2, ∑ v, if v.1 i ≠ v.2 i then (PMF.pure w v).toReal else 0) / 2 = 1
  rw [Fin.sum_univ_two, h 0, h 1]
  norm_num

#check InformationTheory.bitErrorRate_le_blockErrorRate
