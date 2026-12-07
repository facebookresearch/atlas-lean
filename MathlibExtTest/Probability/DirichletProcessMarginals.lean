/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.DirichletProcessMarginals
import Mathlib.Tactic.FinCases

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

-- The one-cell partition works for an arbitrary measurable space.
example {X : Type*} [MeasurableSpace X] (α : ℝ) (hα : 0 < α) (H : Measure X)
    [IsProbabilityMeasure H] :
    (dirichletProcess α hα H).map (fun ν (_ : Fin 1) ↦ (ν univ).toReal) =
      dirichletMeasure (fun _ : Fin 1 ↦ α) := by
  simpa only [probReal_univ, mul_one] using
    map_dirichletProcess_partition α hα H (m := 0) (fun _ ↦ univ) (fun _ ↦ MeasurableSet.univ)
      (by
        intro i j hij
        have hi := i.isLt
        have hj := j.isLt
        exact (hij (Fin.ext (by omega))).elim)
      (by
        ext x
        exact ⟨fun _ ↦ mem_univ x, fun _ ↦ mem_iUnion.2 ⟨0, mem_univ x⟩⟩)
      (fun _ ↦ by simp)

local instance : MeasurableSpace (Fin 2) := ⊤

private noncomputable def twoCellBase : Measure (Fin 2) :=
  ENNReal.ofReal (1 / 3) • Measure.dirac 0 + ENNReal.ofReal (2 / 3) • Measure.dirac 1

private instance : IsProbabilityMeasure twoCellBase := by
  constructor
  simp only [twoCellBase, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private theorem twoCellBase_singleton (i : Fin 2) :
    twoCellBase {i} = ENNReal.ofReal (if i = 0 then 1 / 3 else 2 / 3) := by
  have h (j : Fin 2) : MeasurableSet ({j} : Set (Fin 2)) := trivial
  fin_cases i <;> simp [twoCellBase, Measure.dirac_apply' _ (h _), Fin.isValue]

-- An atomic two-cell partition gives unequal parameters (1, 2).
example :
    (dirichletProcess 3 (by norm_num) twoCellBase).map (fun ν i ↦ (ν {i}).toReal) =
      dirichletMeasure (fun i : Fin 2 ↦ if i = 0 then 1 else 2) := by
  have h := map_dirichletProcess_partition 3 (by norm_num) twoCellBase (m := 1) (fun i ↦ {i})
    (fun _ ↦ trivial) (fun _ _ hij ↦ disjoint_singleton.mpr hij)
    (by
      ext x
      exact ⟨fun _ ↦ mem_univ x, fun _ ↦ mem_iUnion.2 ⟨x, by simp⟩⟩)
    (fun i ↦ by rw [twoCellBase_singleton]; split_ifs <;> norm_num)
  rw [h]
  congr 1
  funext i
  rw [measureReal_def, twoCellBase_singleton]
  split_ifs <;> norm_num
