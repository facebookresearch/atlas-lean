/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Function.CountableConvergenceInMeasure

open Set Filter MeasureTheory
open scoped ENNReal Topology

-- An atom of infinite mass still forces convergence of the full sequence at that atom.
example (f : ℕ → Bool → ℝ) (g : Bool → ℝ)
    (h : TendstoInMeasure ((∞ : ℝ≥0∞) • Measure.dirac true) f atTop g) :
    Tendsto (fun n ↦ f n true) atTop (𝓝 (g true)) :=
  h.tendsto_at_pos_singleton (by simp)

-- For counting measure, the null exception in the countable-domain theorem must be empty.
example (f : ℕ → ℕ → ℝ) (g : ℕ → ℝ)
    (h : ∀ a : ℝ, 0 < a → Tendsto (fun n ↦ Measure.count {x | a < |f n x - g x|}) atTop (𝓝 0)) :
    ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)) := by
  obtain ⟨N, _, hN, hf⟩ := exists_null_exception_of_countable_convergence_in_measure
    (fun _ ↦ Measurable.of_discrete) Measurable.of_discrete h
  obtain rfl := Measure.count_eq_zero_iff.mp hN
  exact fun x ↦ hf x (notMem_empty x)

-- Moving unit spikes cannot converge in counting measure: their diagonal values stay one.
example : ¬TendstoInMeasure Measure.count
    (fun n x : ℕ ↦ if n = x then (1 : ℝ) else 0) atTop (fun _ ↦ (0 : ℝ)) := by
  intro h
  have hu := tendstoInMeasure_count_iff_uniform.mp h
  obtain ⟨n, hn⟩ := ((Metric.tendstoUniformly_iff.mp hu) 1 one_pos).exists
  simpa using hn n

-- Conversely, uniform convergence suffices even on an uncountable counting space.
example {f : ℕ → ℝ → ℝ} (hu : TendstoUniformly f (fun _ ↦ 0) atTop) :
    TendstoInMeasure (Measure.count : Measure ℝ) f atTop (fun _ ↦ 0) :=
  tendstoInMeasure_count_iff_uniform.mpr hu
