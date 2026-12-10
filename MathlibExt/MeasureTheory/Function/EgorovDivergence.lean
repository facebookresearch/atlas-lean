/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.Egorov
public import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Egorov convergence to an infinite limit and failure for counting measure

Turning a divergent sequence into a vanishing exponential reduces uniform divergence on a
large measurable set to the usual finite-valued version of Egorov's theorem.
-/

public section

open Set Filter Metric
open scoped ENNReal Topology

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

private lemma egorov_good_set {f : ℕ → X → ℝ} {g : X → ℝ}
    (hm : ∀ n, Measurable (f n)) (h : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)))
    {ε : ℝ} (hε : 0 < ε) : ∃ E : Set X, MeasurableSet E ∧ μ Eᶜ < ENNReal.ofReal ε ∧
      TendstoUniformlyOn f g atTop E := by
  obtain ⟨t, hmt, hμt, hu⟩ := tendstoUniformlyOn_of_ae_tendsto' (μ := μ)
    (fun n ↦ (hm n).aestronglyMeasurable) (ae_of_all μ h)
    (ENNReal.ofReal_pos.mpr (half_pos hε))
  have hμ : μ t < ENNReal.ofReal ε :=
    hμt.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))
  exact ⟨tᶜ, hmt.compl, by simpa using hμ, hu⟩

/-- **Almost uniform divergence to positive infinity.** On a finite measure space, let $f_n$
be measurable real functions such that $f_n(x)\to+\infty$ at every $x$. For every real
$\varepsilon>0$ there is a measurable $E$ whose complement has measure less than $\varepsilon$
and such that, for each real $t>0$, some $N$ satisfies $f_n(x)>t$ for all $n\ge N$ and
$x\in E$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §2E, Exercise 6,
p. 71, https://measure.axler.net/. -/
theorem exists_uniformly_gt_on_of_tendsto_atTop {f : ℕ → X → ℝ} (hm : ∀ n, Measurable (f n))
    (h : ∀ x, Tendsto (fun n ↦ f n x) atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set X, MeasurableSet E ∧ μ Eᶜ < ENNReal.ofReal ε ∧
      ∀ t : ℝ, 0 < t → ∀ᶠ n in atTop, ∀ x ∈ E, t < f n x := by
  let g (n : ℕ) (x : X) := Real.exp (-f n x)
  have hm' (n : ℕ) : Measurable (g n) := Real.continuous_exp.measurable.comp (hm n).neg
  have h' (x : X) : Tendsto (fun n ↦ g n x) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (h x)
  obtain ⟨E, hE, hμE, hu⟩ := egorov_good_set (μ := μ) hm' h' hε
  refine ⟨E, hE, hμE, fun t _ ↦ ?_⟩
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hu) _ (Real.exp_pos (-t))] with n hn
  intro x hx
  have hlt : Real.exp (-f n x) < Real.exp (-t) := by
    simpa [g, Real.dist_eq, abs_of_pos (Real.exp_pos _)] using hn x hx
  exact neg_lt_neg_iff.mp (Real.exp_lt_exp.mp hlt)

/-- **Almost uniform divergence to negative infinity.** For measurable real functions $f_n$
on a finite measure space with $f_n(x)\to-\infty$ for every $x$, and any real
$\varepsilon>0$, there is a measurable $E$ with $\mu(X\setminus E)<\varepsilon$ such that
for every negative real $t$ all sufficiently late $f_n$ are strictly below $t$ everywhere
on $E$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §2E, Exercise 6,
p. 71, https://measure.axler.net/; the source asks for the positive-infinity case and the
negative-infinity form is derived here. -/
theorem exists_uniformly_lt_on_of_tendsto_atBot {f : ℕ → X → ℝ} (hm : ∀ n, Measurable (f n))
    (h : ∀ x, Tendsto (fun n ↦ f n x) atTop atBot) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set X, MeasurableSet E ∧ μ Eᶜ < ENNReal.ofReal ε ∧
      ∀ t : ℝ, t < 0 → ∀ᶠ n in atTop, ∀ x ∈ E, f n x < t := by
  obtain ⟨E, hE, hμE, hu⟩ := exists_uniformly_gt_on_of_tendsto_atTop (μ := μ)
    (fun n ↦ (hm n).neg) (fun x ↦ tendsto_neg_atBot_atTop.comp (h x)) hε
  refine ⟨E, hE, hμE, fun t ht ↦ ?_⟩
  filter_upwards [hu (-t) (neg_pos.mpr ht)] with n hn
  exact fun x hx ↦ neg_lt_neg_iff.mp (hn x hx)

/-- **Moving singleton indicators obstruct almost uniform convergence for counting measure.**
On the natural numbers with counting measure, the functions $f_n(k)=\mathbf 1_{\{n\}}(k)$
converge pointwise to zero. On no set whose complement has counting measure less than one
does this convergence hold uniformly.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §2E, Exercise 5,
p. 71, https://measure.axler.net/; the source asks for a counterexample when total measure
is not finite, and this counting-measure example is derived here. -/
theorem counting_measure_not_almost_uniform :
    (∀ x : ℕ, Tendsto (fun n : ℕ ↦ ({n} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) x) atTop (𝓝 0)) ∧
      ∀ E : Set ℕ, Measure.count Eᶜ < 1 → ¬ TendstoUniformlyOn
        (fun n : ℕ ↦ ({n} : Set ℕ).indicator (fun _ ↦ (1 : ℝ))) (fun _ ↦ 0) atTop E := by
  constructor
  · intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop x] with n hn
    simp [hn.ne']
  · intro E hμ hu
    have hfull : E = univ := eq_univ_of_forall fun x ↦ by
      by_contra hn
      have hle := measure_mono (μ := Measure.count) (singleton_subset_iff.mpr hn : {x} ⊆ Eᶜ)
      simp only [Measure.count_singleton] at hle
      exact (not_le_of_gt hμ) hle
    obtain ⟨n, hn⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hu) 1 one_pos)
    simpa [hfull] using hn n le_rfl n (hfull ▸ mem_univ n)

end MeasureTheory
