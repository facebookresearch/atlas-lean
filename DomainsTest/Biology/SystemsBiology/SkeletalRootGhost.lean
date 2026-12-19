/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.SkeletalRootGhost
import MathlibExt.MeasureTheory.OptimalTransport.InfiniteSlabEnergy

open Set RootSystemMeasure
open scoped NNReal

-- An inactive limb imposes no Lipschitz cost in the bound.
example {g : Fin 2 → ℝ → ℝ} (D : Fin 2 → Set ℝ) (K : Fin 2 → ℝ≥0)
    (hg : ∀ i, LipschitzOnWith (K i) (g i) (D i)) :
    LipschitzOnWith (K 0) (g 0) (⋂ i, D i) := by
  simpa [Fin.sum_univ_two] using lipschitzOnWith_ghostCurve (fun i : Fin 2 ↦ if i = 0 then 1 else 0)
    K D g hg

open MeasureTheory QuadraticTransport

-- A nonconstant stem with a uniform depth law is an actual weak skeletal root.
example : IsWeakSkeletalRoot ((unitSlab 0).map (fun y : ℝ ↦ (y, y))) := by
  let g : ℝ → ℝ × ℝ := fun y ↦ (y, y)
  have hg : Measurable g := measurable_id.prodMk measurable_id
  apply isWeakSkeletalRoot_of_singleLimb _ 1 (by norm_num) id 1 (LipschitzWith.id.lipschitzOnWith)
  · change ((unitSlab 0 : Measure ℝ).map g).fst ≪ volume
    have hf : ((unitSlab 0 : Measure ℝ).map g).fst = (unitSlab 0 : Measure ℝ).map id :=
      Measure.fst_map_prodMk measurable_id measurable_id
    rw [hf, Measure.map_id]
    exact Measure.restrict_le_self.absolutelyContinuous
  · change ∀ᵐ z ∂(unitSlab 0 : Measure ℝ).map g, z.1 ∈ Icc 0 1 ∧ z.2 = z.1
    apply (ae_map_iff hg.aemeasurable ((measurable_fst measurableSet_Icc).inter
      (measurableSet_eq_fun measurable_snd measurable_fst))).2
    change ∀ᵐ y ∂volume.restrict (Icc (0 : ℝ) (0 + 1)), y ∈ Icc 0 1 ∧ y = y
    simpa using (ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Icc 0 1) measurableSet_Icc)
