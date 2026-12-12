/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.RiemannNullChanges

open BoxIntegral MeasureTheory Set Filter

private abbrev Line := Fin 1 → ℝ
private noncomputable def spike (p : Line) := ({p} : Set Line).indicator (fun _ => (1 : ℝ))

private lemma spike_integrable (I : Box (Fin 1)) (p : Line) :
    BoxIntegral.Integrable I IntegrationParams.Riemann (spike p) BoxAdditiveMap.volume := by
  apply integrable_of_bounded_and_ae_continuous
  · refine ⟨1, fun x _ => ?_⟩
    by_cases h : x = p <;> simp [spike, Set.indicator, h]
  · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton p : volume {p} = 0)] with x hx
    apply continuousOn_const.continuousAt_indicator (s := {p})
    exact fun h => hx (isClosed_singleton.frontier_subset h)

private lemma spike_ae_zero (p : Line) : spike p =ᵐ[volume] 0 := by
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton p : volume {p} = 0)] with x hx
  exact indicator_of_notMem hx _

-- The unit spike can exceed zero at its support point, but its Riemann integral cannot.
example (I : Box (Fin 1)) : integral I IntegrationParams.Riemann (spike 0) BoxAdditiveMap.volume ≤
    integral I IntegrationParams.Riemann (fun _ => 0) BoxAdditiveMap.volume :=
  riemann_integral_mono_of_ae_le (spike_integrable I 0) integrable_zero
    (ae_restrict_of_ae (spike_ae_zero 0).le)

-- The spikes at two different points are not pointwise equal, yet have the same integral.
example (I : Box (Fin 1)) : integral I IntegrationParams.Riemann (spike 0) BoxAdditiveMap.volume =
    integral I IntegrationParams.Riemann (spike 1) BoxAdditiveMap.volume := by
  have h := (spike_ae_zero 0).trans (spike_ae_zero 1).symm
  simpa only [indicator_univ] using riemann_integral_indicator_congr_ae (s := univ)
    (f := spike 0) (g := spike 1) (by simpa only [indicator_univ] using spike_integrable I 0)
    (by simpa only [indicator_univ] using spike_integrable I 1) (h.mono fun _ hx _ => hx)

example (I : Box (Fin 1)) :
    integral I IntegrationParams.Riemann (spike 0) BoxAdditiveMap.volume = 0 := by
  apply riemann_integral_indicator_eq_zero_of_ae (s := {0}) (f := fun _ => 1) (spike_integrable I 0)
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Line) : volume ({0} : Set Line) = 0)] with x h
  exact fun hx => (h hx).elim

-- Add the two nonempty, disjoint singleton pieces.
example (I : Box (Fin 1)) : HasIntegral I IntegrationParams.Riemann
    (({0} ∪ {1} : Set Line).indicator fun _ => (1 : ℝ)) BoxAdditiveMap.volume
    (integral I IntegrationParams.Riemann (spike 0) BoxAdditiveMap.volume +
      integral I IntegrationParams.Riemann (spike 1) BoxAdditiveMap.volume) :=
  hasIntegral_riemann_indicator_union_of_disjoint (by simp) (spike_integrable I 0)
    (spike_integrable I 1)
