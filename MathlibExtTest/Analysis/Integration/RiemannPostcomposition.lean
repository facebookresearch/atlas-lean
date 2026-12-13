/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.RiemannPostcomposition

open BoxIntegral RiemannPostcomposition Set Filter MeasureTheory Metric
open scoped Topology

-- Jiří Lebl, Basic Analysis II, v6.3, §10.4, Exercise 10.4.7, p. 122, https://www.jirka.org/ra/.
-- This is the tagged-box case with strictly positive side lengths. The book also allows a
-- degenerate side, in which case every cell has zero volume and the two Darboux sums vanish.
example {ι : Type*} [Fintype ι] (I : Box ι) {f : (ι → ℝ) → ℝ}
    (hf : Integrable I IntegrationParams.Riemann f BoxAdditiveMap.volume) :
    Integrable I IntegrationParams.Riemann (fun x => |f x|) BoxAdditiveMap.volume :=
  integrable_riemann_abs hf

-- Changing a continuous outer function at a single scalar value can destroy preservation,
-- even when the inner function agrees almost everywhere with a constant.
private noncomputable def jump (y : ℝ) : ℝ := if y = 0 then 1 else 0

private theorem jump_at_zero : ¬ ContinuousAt jump 0 := by
  intro h; obtain ⟨δ, hδ, hsmall⟩ := Metric.continuousAt_iff.mp h 1 zero_lt_one
  have hpos : 0 < δ / 2 := by positivity
  have hd : dist (δ / 2) 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos hpos]; linarith
  have he := hsmall hd
  simp [jump, hpos.ne'] at he

example : ∃ f : (Fin 1 → ℝ) → ℝ, f =ᵐ[volume] 0 ∧ (jump ∘ f) =ᵐ[volume] 1 ∧
    ∀ I : Box (Fin 1), Integrable I IntegrationParams.Riemann f BoxAdditiveMap.volume ∧
      ¬ Integrable I IntegrationParams.Riemann (jump ∘ f) BoxAdditiveMap.volume := by
  obtain ⟨f, -, hc, hI⟩ := countable_witness (ι := Fin 1) jump_at_zero
  have h0 : f =ᵐ[volume] 0 := by
    filter_upwards [hc.ae_notMem volume] with x hx
    exact not_not.mp hx
  refine ⟨f, h0, ?_, hI⟩
  filter_upwards [h0] with x hx
  have he : f x = 0 := hx
  simp [Function.comp_apply, he, jump]

-- The same criterion detects a nonlinear continuous outer function even without a global
-- bound on it: Riemann integrability bounds the inner range on each test box.
example {ι : Type*} [Fintype ι] [Nonempty ι] (I : Box ι) {f : (ι → ℝ) → ℝ}
    (hf : Integrable I IntegrationParams.Riemann f BoxAdditiveMap.volume) :
    Integrable I IntegrationParams.Riemann (fun x => (f x)^2 + |f x|) BoxAdditiveMap.volume :=
  (preserves_iff I (fun t => t^2 + |t|)).mp (by fun_prop) f hf
