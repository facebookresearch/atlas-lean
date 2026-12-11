/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Detecting convergence at points of positive mass

A bad set containing a fixed point has at least the outer measure of its singleton. On a
countable space this lower bound suffices to control the whole sequence almost everywhere.
For counting measure the bound is uniform over all points.
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace MeasureTheory

variable {X Y ι : Type*} [MeasurableSpace X] [PseudoEMetricSpace Y] {μ : Measure X}

/-- **Convergence in measure gives convergence at each point of positive singleton mass.**
Suppose $f_i:X\to Y$ converges in measure to $g$ along a filter on the index set, where $Y$
carries an extended pseudometric. At every $x$ whose singleton has positive outer measure,
$f_i(x)$ converges to $g(x)$ along that filter. Neither countability of $X$ nor finiteness
of the measure is assumed.

Source: derived here. The countable-domain question for a sequence of measurable real
functions is posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*,
version 5.0, §10.2, Exercise 10.9, p. 88, https://bass.math.uconn.edu/. -/
theorem TendstoInMeasure.tendsto_at_pos_singleton {f : ι → X → Y} {g : X → Y} {l : Filter ι}
    (h : TendstoInMeasure μ f l g) {x : X} (hx : μ {x} ≠ 0) :
    Tendsto (fun i ↦ f i x) l (𝓝 (g x)) := by
  apply EMetric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(h ε hε).eventually_lt_const (pos_iff_ne_zero.mpr hx)] with i hi
  exact lt_of_not_ge fun he ↦ hi.not_ge (measure_mono (singleton_subset_iff.mpr he))

/-- **A sequence converging in measure on a countable space converges almost everywhere.**
On a countable measure space $(X,\mathcal A,\mu)$, let $f_n$ and $g$ be measurable real
functions. Suppose that for every $a>0$ the measures of the sets where $|f_n-g|>a$ tend to
zero. Then there is a measurable null set outside which $f_n(x)\to g(x)$ for the full
sequence. There is no bound on the total mass of $X$.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*,
version 5.0, §10.2, Exercise 10.9, p. 88; see also §10.1, Definition 10.1, p. 83,
https://bass.math.uconn.edu/. -/
theorem exists_null_exception_of_countable_convergence_in_measure [Countable X]
    {f : ℕ → X → ℝ} {g : X → ℝ} (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (h : ∀ a : ℝ, 0 < a → Tendsto (fun n ↦ μ {x | a < |f n x - g x|}) atTop (𝓝 0)) :
    ∃ N : Set X, MeasurableSet N ∧ μ N = 0 ∧
      ∀ x ∉ N, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)) := by
  have hi : TendstoInMeasure μ f atTop g := by
    apply tendstoInMeasure_iff_dist.mpr
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h (ε / 2) (half_pos hε)) (fun _ ↦ zero_le) (fun n ↦ measure_mono ?_)
    intro x hx
    exact (half_lt_self hε).trans_le (by simpa only [mem_ofPred_eq, Real.dist_eq] using hx)
  have ha := ae_iff_of_countable.mpr (fun x hx ↦ hi.tendsto_at_pos_singleton (x := x) hx)
  let A := {x | Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))}
  have hm : MeasurableSet A := measurableSet_tendsto_fun hf hg
  exact ⟨Aᶜ, hm.compl, ae_iff.mp ha, fun x hx ↦ not_not.mp hx⟩

/-- **Convergence in counting measure is uniform convergence.**
Give $X$ counting measure and assume that every singleton is measurable. For maps from $X$
to an extended pseudometric space, convergence in counting measure along a filter is
equivalent to uniform convergence on $X$ along the same filter. The domain can be uncountable.

Source: derived here for counting measure. The almost-everywhere conclusion on countable
measure spaces is posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*,
version 5.0, §10.2, Exercise 10.9, p. 88, https://bass.math.uconn.edu/. -/
theorem tendstoInMeasure_count_iff_uniform [MeasurableSingletonClass X] {f : ι → X → Y}
    {g : X → Y} {l : Filter ι} : TendstoInMeasure Measure.count f l g ↔ TendstoUniformly f g l := by
  rw [EMetric.tendstoUniformly_iff]
  constructor
  · intro h ε hε
    filter_upwards [(h ε hε).eventually_lt_const one_pos] with i hi x
    rw [edist_comm]
    refine lt_of_not_ge fun he ↦ hi.not_ge ?_
    simpa only [Measure.count_singleton] using
      (measure_mono (μ := Measure.count) (singleton_subset_iff.mpr he :
        {x} ⊆ {y | ε ≤ edist (f i y) (g y)}))
  · intro h ε hε
    apply tendsto_const_nhds.congr'
    filter_upwards [h ε hε] with i hi
    have he : {x | ε ≤ edist (f i x) (g x)} = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ (hi x).not_ge ((edist_comm (f i x) (g x)) ▸ hx)
    simp [he]

end MeasureTheory
