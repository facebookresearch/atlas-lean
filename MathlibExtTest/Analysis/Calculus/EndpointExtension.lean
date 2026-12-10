/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.EndpointExtension

open RealAnalysis Set Filter Topology

-- A total representative may already have the wrong value at the endpoint.
example (f : ℝ → ℝ) (h : EqOn f (fun _ => 0) (Ioo 0 1)) : UniformContinuousOn f (Ioo 0 1) := by
  apply (uniformContinuousOn_Ioo_iff_exists_extension zero_lt_one f).mpr
  refine ⟨fun _ => 0, continuousOn_const, h.symm, ?_, ?_⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with x hx using (h hx).symm
  · apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with x hx using (h hx).symm

example : ∃ g : ℝ → ℝ, ContinuousOn g (Ico 0 1) ∧ EqOn g id (Ioo 0 1) ∧
    HasDerivWithinAt g 1 (Ici 0) 0 := by
  apply exists_extension_hasDerivWithinAt_of_tendsto_deriv differentiableOn_id
  simp
