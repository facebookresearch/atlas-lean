/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Independence.SumTail
import Mathlib.Probability.Independence.Basic

open MeasureTheory ProbabilityTheory

namespace MathlibExtTest.Probability.Independence.SumTail

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

-- Real-valued random variables.
example {X Y : Ω → ℝ} (h : IndepFun X Y μ) :
    μ {ω | 1 ≤ X ω} * μ {ω | -2 ≤ Y ω} ≤ μ {ω | 1 + -2 ≤ X ω + Y ω} :=
  h.measure_ge_mul_measure_ge_le_measure_add_ge 1 (-2)

-- Counts, with the real-valued measure of a probability measure.
example [IsProbabilityMeasure μ] {X Y : Ω → ℕ} (h : IndepFun X Y μ) :
    μ.real {ω | 2 ≤ X ω} * μ.real {ω | 3 ≤ Y ω} ≤ μ.real {ω | 2 + 3 ≤ X ω + Y ω} :=
  h.measureReal_ge_mul_measureReal_ge_le_measureReal_add_ge 2 3

-- A finite family of counts.
example {X : Fin 3 → Ω → ℕ} (h : iIndepFun X μ) (k : Fin 3 → ℕ) :
    ∏ i, μ {ω | k i ≤ X i ω} ≤ μ {ω | ∑ i, k i ≤ ∑ i, X i ω} :=
  h.prod_measure_ge_le_measure_sum_ge Finset.univ k

-- A finite subfamily of real-valued random variables, with the real-valued measure.
example [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ} (h : iIndepFun X μ) (k : ℕ → ℝ) :
    ∏ i ∈ Finset.range 4, μ.real {ω | k i ≤ X i ω} ≤
      μ.real {ω | ∑ i ∈ Finset.range 4, k i ≤ ∑ i ∈ Finset.range 4, X i ω} :=
  h.prod_measureReal_ge_le_measureReal_sum_ge (Finset.range 4) k

end MathlibExtTest.Probability.Independence.SumTail
