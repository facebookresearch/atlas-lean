/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.HybridExecutionGluing
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for hybrid execution gluing

The intervals `[0, 1]`, `[1, 1]`, `[1, 2]` have slopes `v`, `0`, and `2 • v`, respectively,
for a unit coordinate vector `v`. The switch chooses the third slot, while the derivative
from the left still comes from the first slot.
-/

open Set ControlTheory.Hybrid
open MathlibExt.Analysis.HybridExecutionGluingWanted

namespace MathlibExtTest.Analysis.HybridExecutionGluing

private abbrev State := EuclideanSpace ℝ (Fin 1)

private noncomputable def v : State := EuclideanSpace.single 0 1

private noncomputable def start (i : Fin 3) : ℝ := if i = 0 then 0 else 1

private noncomputable def stop (i : Fin 3) : ℝ := if i = 2 then 2 else 1

private noncomputable def rate (i : Fin 3) : State :=
  (if i = 0 then 1 else if i = 1 then 0 else 2 : ℝ) • v

private noncomputable def curve (i : Fin 3) (t : ℝ) : State :=
  (t - start i) • rate i + start i • v

private def toFin (i : {i : ℕ // (i : WithTop ℕ) ≤ 2}) : Fin 3 :=
  ⟨i.val, Nat.lt_succ_iff.mpr (WithTop.coe_le_coe.mp i.property)⟩

private theorem ordered (i : Fin 3) : start i ≤ stop i := by
  fin_cases i <;> norm_num [start, stop]

private theorem adjacent (i : Fin 2) : stop i.castSucc = start i.succ := by
  fin_cases i <;> norm_num [start, stop, Fin.castSucc, Fin.succ]

private noncomputable def trajectory : Trajectory Unit 1 2 where
  time :=
    { interval := fun i =>
        ⟨start (toFin i), stop (toFin i), True, WithTop.coe_le_coe.mpr (ordered _), by simp⟩
      joins := fun i hi => by
        have h : i.val + 1 ≤ 2 := WithTop.coe_le_coe.mp hi
        let k : Fin 2 := ⟨i.val, by omega⟩
        exact ⟨trivial, congrArg (fun t : ℝ => (t : WithTop ℝ)) (adjacent k)⟩ }
  mode := fun _ _ => ()
  state := fun i => curve (toFin i)

private theorem smooth (i : Fin 3) : ContDiff ℝ 1 (curve i) := by
  exact ((contDiff_id.sub contDiff_const).smul contDiff_const).add contDiff_const

private theorem derivative (i : Fin 3) (t : ℝ) : HasDerivAt (curve i) (rate i) t := by
  have hsub : HasDerivAt (fun s : ℝ => s - start i) 1 t :=
    (hasDerivAt_id' t).sub_const (start i)
  have h := (hsub.smul_const (rate i)).add_const (start i • v)
  rw [one_smul] at h
  exact h

private theorem matching (i : Fin 2) :
    curve i.succ (start i.succ) = curve i.castSucc (stop i.castSucc) := by
  fin_cases i <;> norm_num [curve, start, stop, rate, Fin.castSucc, Fin.succ]

private theorem last_of_pos (i : Fin 3) (hi : 0 < i) (hpos : start i < stop i) : i = 2 := by
  fin_cases i
  · norm_num at hi
  · norm_num [start, stop] at hpos
  · rfl

example : ∃ z : ℝ → State, ∃ σ : ℝ → Fin 3,
    z 1 = v ∧ σ 1 = 2 ∧
    HasDerivWithinAt z v (Iic 1) 1 ∧ HasDerivWithinAt z ((2 : ℝ) • v) (Ici 1) 1 := by
  have hclosed (i : Fin 3) : True ∧ ((stop i : ℝ) : WithTop ℝ) = stop i := ⟨trivial, rfl⟩
  have hp0 : start 0 < stop 0 := by norm_num [start, stop]
  have hp2 : start 2 < stop 2 := by norm_num [start, stop]
  obtain ⟨_, _, _, z, σ, hagree, hσ, _, _, _, _, hswitch⟩ :=
    hybrid_execution_gluing trajectory (fun i _ => rate i) stop hclosed ⟨0, hp0⟩
      (fun _ => continuous_const) (fun i => (smooth i).contDiffOn)
      (fun i t _ => (derivative i t).hasDerivWithinAt) matching
  have htotal : (1 : ℝ) ∈ Icc (start 0) (stop (Fin.last 2)) := by
    norm_num [start, stop, show Fin.last 2 = 2 from rfl]
  have hm2 : (1 : ℝ) ∈ Icc (start 2) (stop 2) := by norm_num [start, stop]
  have hσ1 : σ 1 = 2 := le_antisymm (Fin.le_last _) ((hσ 1 htotal).2.2 2 hp2 hm2)
  have hnotlast : stop 0 < stop (Fin.last 2) := by
    norm_num [stop, show Fin.last 2 = 2 from rfl]
  obtain ⟨j, hj, hjpos, _, hleft, hright⟩ := hswitch 0 hp0 hnotlast
  have hj2 := last_of_pos j hj hjpos
  subst j
  refine ⟨z, σ, ?_, hσ1, ?_, ?_⟩
  · have h : z 1 = curve 2 1 := hagree 2 hp2 1 hm2
    exact h.trans (by norm_num [curve, start])
  · simpa [stop, rate] using hleft
  · simpa [stop, rate] using hright

end MathlibExtTest.Analysis.HybridExecutionGluing
