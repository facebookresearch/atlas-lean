/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Which weights make anchored derivative convergence uniform on the line?

A bound on a derivative controls the error at $x$ by the error at zero plus a multiple of
$|x|$. On the whole real line a weight can absorb this linear growth. Constant and linear
functions test the two necessary bounds on the weight.
-/

public section

open Set Filter MeasureTheory
open scoped Topology

namespace Real

private theorem weighted_zero_on_of_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℝ} (hs : Convex ℝ s) {c : ℝ} (hc : c ∈ s) {w : ℝ → ℝ} {K : ℝ}
    (hw : ∀ x ∈ s, |w x| * (1 + |x - c|) ≤ K) {f f' : ℕ → ℝ → E}
    (hd : ∀ n x, x ∈ s → HasDerivWithinAt (f n) (f' n x) s x)
    (h0 : Tendsto (fun n ↦ f n c) atTop (𝓝 0))
    (hu : TendstoUniformlyOn f' (fun _ ↦ 0) atTop s) :
    TendstoUniformlyOn (fun n x ↦ w x • f n x) (fun _ ↦ 0) atTop s := by
  have hK : 0 ≤ K := (abs_nonneg (w c)).trans (by simpa using hw c hc)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
  let δ := ε / (K + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  filter_upwards [(Metric.tendsto_nhds.mp h0) δ hδ, (Metric.tendstoUniformlyOn_iff.mp hu) δ hδ]
    with n hn hder
  intro x hx
  have h₀ : ‖f n c‖ < δ := by simpa using hn
  have hb (y : ℝ) (hy : y ∈ s) : ‖f' n y‖ ≤ δ := by simpa using (hder y hy).le
  have H := hs.norm_image_sub_le_of_norm_hasDerivWithin_le (hd n) hb hc hx
  rw [Real.norm_eq_abs] at H
  have hnorm : ‖f n x‖ ≤ δ * (1 + |x - c|) := by linarith [norm_le_norm_sub_add (f n x) (f n c)]
  have hscale : δ * (K + 1) = ε := div_mul_cancel₀ _ (by linarith)
  simp only [dist_zero_left, norm_smul, Real.norm_eq_abs]
  calc |w x| * ‖f n x‖ ≤ |w x| * (δ * (1 + |x - c|)) :=
         mul_le_mul_of_nonneg_left hnorm (abs_nonneg _)
       _ = δ * (|w x| * (1 + |x - c|)) := by ring
       _ ≤ δ * K := mul_le_mul_of_nonneg_left (hw x hx) hδ.le
       _ < ε := by linarith

/-- **Which weights make vanishing derivatives and one vanishing value give uniform decay?**
For a real weight $w$ on the line, $|w(x)|(1+|x|)$ is bounded if and only if the following
holds for every sequence of differentiable real functions: whenever the values at zero tend
to zero and the derivatives tend uniformly to zero, the products $wf_n$ tend uniformly to
zero on the entire line. The weight need not be measurable or continuous.

Source: derived here. The bounded-interval derivative convergence result is posed as an
exercise in Jiří Lebl, *Basic Analysis II*, v6.3, §11.2, Exercise 11.2.6, p. 152
(Theorem 11.2.14, p. 149), https://www.jirka.org/ra/. This characterization concerns weights
on the unbounded line rather than the bounded-interval assertion. -/
theorem weighted_uniform_zero_of_deriv_iff (w : ℝ → ℝ) :
    (∃ K : ℝ, ∀ x, |w x| * (1 + |x|) ≤ K) ↔
      ∀ f : ℕ → ℝ → ℝ, (∀ n, Differentiable ℝ (f n)) →
        Tendsto (fun n ↦ f n 0) atTop (𝓝 0) →
        TendstoUniformly (fun n x ↦ deriv (f n) x) (fun _ ↦ 0) atTop →
        TendstoUniformly (fun n x ↦ w x * f n x) (fun _ ↦ 0) atTop := by
  constructor
  · rintro ⟨K, hK⟩ f hd h0 hu
    apply tendstoUniformlyOn_univ.mp
    exact weighted_zero_on_of_deriv convex_univ (mem_univ (0 : ℝ)) (by simpa using hK)
      (fun n x _ ↦ (hd n x).hasDerivAt.hasDerivWithinAt) h0 hu.tendstoUniformlyOn
  · intro h
    let d (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
    have hlim : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hpos (n : ℕ) : 0 < d n := by dsimp [d]; positivity
    have probe (g : ℝ → ℝ) (c : ℝ) (hg : ∀ x, HasDerivAt g c x) :
        ∃ B : ℝ, ∀ x, |w x| * |g x| ≤ B := by
      let f (n : ℕ) (x : ℝ) := d n * g x
      have hf (n x) : HasDerivAt (f n) (d n * c) x := (hg x).const_mul _
      have h0 : Tendsto (fun n ↦ f n 0) atTop (𝓝 0) := by simpa [f] using hlim.mul_const (g 0)
      have hu : TendstoUniformly (fun n x ↦ deriv (f n) x) (fun _ ↦ 0) atTop := by
        refine Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_
        have H : Tendsto (fun n ↦ d n * c) atTop (𝓝 0) := by simpa using hlim.mul_const c
        filter_upwards [(Metric.tendsto_nhds.mp H) ε hε] with n hn
        intro x; simpa only [(hf n x).deriv, dist_comm] using hn
      have H := h f (fun n x ↦ (hf n x).differentiableAt) h0 hu
      obtain ⟨n, hn⟩ := ((Metric.tendstoUniformly_iff.mp H) 1 zero_lt_one).exists
      refine ⟨1 / d n, fun x ↦ (le_div_iff₀ (hpos n)).mpr ?_⟩
      have Hx := hn x
      simp only [dist_zero_left, Real.norm_eq_abs, f, abs_mul, abs_of_pos (hpos n)] at Hx
      linarith only [Hx]
    obtain ⟨B, hB⟩ := probe (fun _ ↦ 1) 0 (fun x ↦ hasDerivAt_const x _)
    obtain ⟨C, hC⟩ := probe id 1 hasDerivAt_id
    refine ⟨B + C, fun x ↦ ?_⟩
    have H : |w x| ≤ B := by simpa using hB x
    simpa only [mul_add, mul_one, id_eq] using add_le_add H (hC x)

/-- **Converging derivatives and one value determine a primitive with uniform weighted errors.**
On a real interval $s$ let $c\in s$ and let the Banach-space-valued functions $f_n$ have
continuous derivatives within $s$ converging uniformly there to $g$. If $f_n(c)\to v$, then
$F(x)=v+\int_c^x g(t)\,dt$ has derivative $g(x)$ within $s$. For any real weight $w$ with
$|w(x)|(1+|x-c|)$ bounded on $s$, the errors $w(x)(f_n(x)-F(x))$ vanish uniformly there.

Source: the unweighted complex case for a bounded interval is posed as an exercise in Jiří
Lebl, *Basic Analysis II*, v6.3, §11.2, Exercise 11.2.6, p. 152 (Theorem 11.2.14, p. 149),
https://www.jirka.org/ra/. Taking $w=1$ recovers that case. The weighted assertion on possibly
unbounded intervals with Banach-space values is proved here. -/
theorem weighted_uniform_limit_of_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {s : Set ℝ} (hs : Convex ℝ s) {c : ℝ} (hc : c ∈ s) {f f' : ℕ → ℝ → E}
    {g : ℝ → E} {v : E} {w : ℝ → ℝ} (hw : ∃ K : ℝ, ∀ x ∈ s, |w x| * (1 + |x - c|) ≤ K)
    (hd : ∀ n x, x ∈ s → HasDerivWithinAt (f n) (f' n x) s x) (hcont : ∀ n, ContinuousOn (f' n) s)
    (hlim : TendstoUniformlyOn f' g atTop s) (h0 : Tendsto (fun n ↦ f n c) atTop (𝓝 v)) :
    let F (x : ℝ) := v + ∫ t in c..x, g t
    ContinuousOn g s ∧ (∀ x ∈ s, HasDerivWithinAt F (g x) s x) ∧
      TendstoUniformlyOn (fun n x ↦ w x • (f n x - F x)) (fun _ ↦ 0) atTop s := by
  let F (x : ℝ) := v + ∫ t in c..x, g t
  have hg := hlim.continuousOn (Frequently.of_forall hcont)
  have Hs := hs.ordConnected
  have hF (x : ℝ) (hx : x ∈ s) : HasDerivWithinAt F (g x) s x := by
    let : TendstoIxxClass Ioc (𝓟 s) (𝓟 s) := tendstoIxxClass_principal.mpr
      (fun _ hu _ hv ↦ Ioc_subset_Icc_self.trans (Hs.out hu hv))
    let : (𝓝[s] x).IsMeasurablyGenerated := Hs.measurableSet.nhdsWithin_isMeasurablyGenerated _
    let : intervalIntegral.FTCFilter x (𝓝[s] x) (𝓝[s] x) :=
      { pure_le := pure_le_nhdsWithin hx, le_nhds := inf_le_left }
    exact (intervalIntegral.integral_hasDerivWithinAt_right
      ((hg.mono (Hs.uIcc_subset hc hx)).intervalIntegrable)
      (hg.stronglyMeasurableAtFilter_nhdsWithin Hs.measurableSet x) (hg x hx)).const_add v
  obtain ⟨K, hK⟩ := hw
  refine ⟨hg, hF, weighted_zero_on_of_deriv hs hc hK (f := fun n x ↦ f n x - F x)
    (f' := fun n x ↦ f' n x - g x) (fun n x hx ↦ (hd n x hx).sub (hF x hx)) ?_ ?_⟩
  · simpa [F] using h0.sub (tendsto_const_nhds (x := v))
  · refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hlim) ε hε] with n hn
    intro x hx
    rw [dist_zero_left, ← dist_eq_norm, dist_comm]; exact hn x hx

end Real
