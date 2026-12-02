/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Ward continuity along a filter

A real function is ward continuous on a set along a filter on ℕ if it preserves convergence to zero
of forward differences of sequences in the set. For an ideal on ℕ, taking the filter of sets whose
complements belong to the ideal recovers ideal ward continuity.

The uniform-limit proof is adapted from this repository's formalization of Huseyin Cakalli and
Bipan Hazarika's paper *Ideal quasi-Cauchy sequences*, Journal of Inequalities and Applications
2012:234 (doi:10.1186/1029-242X-2012-234), Theorem 12, in
`FormalizedPapers/Analysis/CakalliHazarika2012/IdealWardContinuity/Main.lean`.
-/

public section

open Filter Set
open scoped Topology

/-- A real function is ward continuous on `s` along `l` if for every sequence in `s` whose
forward differences tend to zero along `l`, its image sequence has the same property. -/
@[expose] def WardContinuousAlong (l : Filter ℕ) (s : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ u : ℕ → ℝ, (∀ n, u n ∈ s) → Tendsto (fun n ↦ u (n + 1) - u n) l (𝓝 0) →
    Tendsto (fun n ↦ f (u (n + 1)) - f (u n)) l (𝓝 0)

namespace WardContinuousAlong

/-- Ward continuity restricts to a subset of the domain. -/
theorem mono_set {l : Filter ℕ} {s t : Set ℝ} {f : ℝ → ℝ}
    (hf : WardContinuousAlong l s f) (hts : t ⊆ s) :
    WardContinuousAlong l t f :=
  fun u hu hq ↦ hf u (fun n ↦ hts (hu n)) hq

/-- Ward continuous functions compose when the inner function maps into the outer domain. -/
theorem comp {l : Filter ℕ} {s t : Set ℝ} {f g : ℝ → ℝ}
    (hg : WardContinuousAlong l t g) (hf : WardContinuousAlong l s f)
    (hmap : MapsTo f s t) : WardContinuousAlong l s (g ∘ f) :=
  fun u hu hq ↦ hg (f ∘ u) (fun n ↦ hmap (hu n)) (hf u hu hq)

/-- The identity is ward continuous along every filter and on every set. -/
theorem id {l : Filter ℕ} {s : Set ℝ} : WardContinuousAlong l s id :=
  fun _ _ hq ↦ hq

/-- The pointwise sum of two ward continuous functions is ward continuous. -/
theorem add {l : Filter ℕ} {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : WardContinuousAlong l s f) (hg : WardContinuousAlong l s g) :
    WardContinuousAlong l s (f + g) := by
  intro u hu hq
  have hsum := (hf u hu hq).add (hg u hu hq)
  rw [add_zero] at hsum
  exact hsum.congr fun _ ↦ (add_sub_add_comm _ _ _ _).symm

/-- Uniform continuity on the domain implies ward continuity along every filter. -/
theorem of_uniformContinuousOn {l : Filter ℕ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : UniformContinuousOn f s) :
    WardContinuousAlong l s f := by
  intro u hu hq
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp hf ε hε
  filter_upwards [Metric.tendsto_nhds.mp hq δ hδ] with n hn
  rw [Real.dist_0_eq_abs] at hn ⊢
  have hstep : dist (u (n + 1)) (u n) < δ := by rwa [Real.dist_eq]
  simpa only [Real.dist_eq] using hdist (u (n + 1)) (hu (n + 1)) (u n) (hu n) hstep

/-- A uniform limit on the domain of a sequence of ward continuous functions is ward continuous
along the same filter. Taking that filter to be the one associated to an admissible ideal gives
the ideal ward-continuity theorem. -/
theorem of_tendstoUniformlyOn {l : Filter ℕ} {s : Set ℝ} {f : ℝ → ℝ} {F : ℕ → ℝ → ℝ}
    (hF : ∀ n, WardContinuousAlong l s (F n))
    (hlim : TendstoUniformlyOn F f atTop s) : WardContinuousAlong l s f := by
  intro u hu hq
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hthird : 0 < ε / 3 := by linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hlim _ hthird)
  filter_upwards [Metric.tendsto_nhds.mp (hF N u hu hq) _ hthird] with n hmiddle
  have hnext := hN N le_rfl (u (n + 1)) (hu (n + 1))
  have hcurrent := hN N le_rfl (u n) (hu n)
  rw [Real.dist_0_eq_abs, abs_lt] at hmiddle ⊢
  rw [Real.dist_eq, abs_lt] at hnext hcurrent
  constructor <;> linarith [hmiddle.1, hmiddle.2, hnext.1, hnext.2, hcurrent.1, hcurrent.2]

/-- Ward continuity along the bottom filter is vacuous, since every sequence converges along it. -/
theorem bot (s : Set ℝ) (f : ℝ → ℝ) : WardContinuousAlong ⊥ s f :=
  fun _ _ _ ↦ tendsto_bot

end WardContinuousAlong
