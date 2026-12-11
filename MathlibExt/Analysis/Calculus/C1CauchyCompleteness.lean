/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Completeness of continuously differentiable functions in the C¹ norm

A sequence that is Cauchy for the sum of the uniform norms of the function and of its derivative
converges uniformly, and so do the derivatives. The limit of the derivatives is continuous, the
fundamental theorem of calculus passes to the limit, and the limit function is continuously
differentiable with derivative the limit of the derivatives.
-/

public section

open Filter Set Topology MeasureTheory intervalIntegral

namespace Real

private theorem hasDerivAt_of_contDiffOn {f : ℝ → ℝ} {a b t : ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (ht : t ∈ Ioo a b) :
    HasDerivAt f (derivWithin f (Icc a b) t) t :=
  ((hf.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).hasDerivWithinAt).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

/-- **Cauchy sequences in the C¹ norm converge to a continuously differentiable function.** Let
$a<b$ and let $f_n:[a,b]\to\mathbb R$ be continuously differentiable, with one-sided derivatives
at the endpoints. Suppose that for every $\varepsilon>0$ there is $M$ such that
$|f_n(x)-f_k(x)|<\varepsilon$ and $|f_n'(x)-f_k'(x)|<\varepsilon$ for all $n,k\ge M$ and all
$x\in[a,b]$. Then there is a continuously differentiable $f:[a,b]\to\mathbb R$ such that
$f_n\to f$ and $f_n'\to f'$ uniformly on $[a,b]$.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, Exercise 6.2.7, p. 243, https://www.jirka.org/ra/.
The book states the Cauchy condition with the norm $\|g\|_{[a,b]}+\|g'\|_{[a,b]}$ and asks only
for uniform convergence of $f_n$; the equivalent pointwise form of the condition and the uniform
convergence of the derivatives are derived here. -/
theorem exists_contDiffOn_tendstoUniformlyOn_of_cauchy {a b : ℝ} (hab : a < b)
    {f : ℕ → ℝ → ℝ} (hf : ∀ n, ContDiffOn ℝ 1 (f n) (Icc a b))
    (hc : ∀ ε > 0, ∃ M : ℕ, ∀ n ≥ M, ∀ k ≥ M, ∀ x ∈ Icc a b, |f n x - f k x| < ε ∧
      |derivWithin (f n) (Icc a b) x - derivWithin (f k) (Icc a b) x| < ε) :
    ∃ F : ℝ → ℝ, ContDiffOn ℝ 1 F (Icc a b) ∧ TendstoUniformlyOn f F atTop (Icc a b) ∧
      TendstoUniformlyOn (fun n ↦ derivWithin (f n) (Icc a b)) (derivWithin F (Icc a b)) atTop
        (Icc a b) := by
  set s := Icc a b with hs
  set g : ℕ → ℝ → ℝ := fun n ↦ derivWithin (f n) s
  have hu : UniqueDiffOn ℝ s := uniqueDiffOn_Icc hab
  have hgc : ∀ n, ContinuousOn (g n) s := fun n ↦ (hf n).continuousOn_derivWithin hu le_rfl
  have hfc : ∀ n, ContinuousOn (f n) s := fun n ↦ (hf n).continuousOn
  -- uniform Cauchy properties
  have hcf : UniformCauchySeqOn f atTop s := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨M, hM⟩ := hc ε hε
    exact ⟨M, fun n hn k hk x hx ↦ by rw [Real.dist_eq]; exact (hM n hn k hk x hx).1⟩
  have hcg : UniformCauchySeqOn g atTop s := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨M, hM⟩ := hc ε hε
    exact ⟨M, fun n hn k hk x hx ↦ by rw [Real.dist_eq]; exact (hM n hn k hk x hx).2⟩
  -- pointwise limits
  choose! F₀ hF₀ using fun x (hx : x ∈ s) ↦ cauchySeq_tendsto_of_complete (hcf.cauchySeq hx)
  choose! G hG using fun x (hx : x ∈ s) ↦ cauchySeq_tendsto_of_complete (hcg.cauchySeq hx)
  have hFu : TendstoUniformlyOn f F₀ atTop s := hcf.tendstoUniformlyOn_of_tendsto hF₀
  have hGu : TendstoUniformlyOn g G atTop s := hcg.tendstoUniformlyOn_of_tendsto hG
  have hGc : ContinuousOn G s :=
    hGu.continuousOn (Frequently.of_forall hgc)
  have ha : a ∈ s := left_mem_Icc.mpr hab.le
  -- the fundamental theorem of calculus for each `f n`
  have hftc : ∀ n, ∀ x ∈ s, f n x = f n a + ∫ t in a..x, g n t := by
    intro n x hx
    have hsub : Icc a x ⊆ s := Icc_subset_Icc le_rfl hx.2
    rw [integral_eq_sub_of_hasDerivAt_of_le hx.1 ((hfc n).mono hsub)
      (fun t ht ↦ hasDerivAt_of_contDiffOn (hf n) ⟨ht.1, ht.2.trans_le hx.2⟩)
      (((hgc n).mono hsub).intervalIntegrable_of_Icc hx.1)]
    ring
  -- passing to the limit in the integrals
  have hint : ∀ x ∈ s, Tendsto (fun n ↦ ∫ t in a..x, g n t) atTop (𝓝 (∫ t in a..x, G t)) := by
    intro x hx
    have hsub : uIcc a x ⊆ s := by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hδ : 0 < ε / (|x - a| + 1) := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hGu _ hδ)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, ← intervalIntegral.integral_sub
      (((hgc n).mono hsub).intervalIntegrable) ((hGc.mono hsub).intervalIntegrable)]
    have hb : ‖∫ t in a..x, (g n t - G t)‖ ≤ ε / (|x - a| + 1) * |x - a| := by
      refine norm_integral_le_of_norm_le_const fun t ht ↦ ?_
      have := hN n hn t (hsub (uIoc_subset_uIcc ht))
      rw [Real.dist_eq, abs_sub_comm] at this
      exact this.le
    rw [Real.norm_eq_abs] at hb
    calc |∫ t in a..x, (g n t - G t)| ≤ ε / (|x - a| + 1) * |x - a| := hb
      _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg (x - a)]
  have hFeq : ∀ x ∈ s, F₀ x = F₀ a + ∫ t in a..x, G t := by
    intro x hx
    have h1 : Tendsto (fun n ↦ f n a + ∫ t in a..x, g n t) atTop
        (𝓝 (F₀ a + ∫ t in a..x, G t)) := (hF₀ a ha).add (hint x hx)
    exact tendsto_nhds_unique (hF₀ x hx) (h1.congr fun n ↦ (hftc n x hx).symm)
  -- the derivative of the limit
  have hder : ∀ x ∈ s, HasDerivWithinAt F₀ (G x) s x := by
    intro x hx
    have : Fact (x ∈ Icc a b) := ⟨hx⟩
    have hsub : uIcc a x ⊆ s := by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2
    have h := integral_hasDerivWithinAt_right (a := a) (b := x) (s := s) (t := s)
      ((hGc.mono hsub).intervalIntegrable)
      (hGc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hGc x hx)
    exact (h.const_add (F₀ a)).congr (fun y hy ↦ hFeq y hy) (hFeq x hx)
  have hdw : ∀ x ∈ s, derivWithin F₀ s x = G x := fun x hx ↦ (hder x hx).derivWithin (hu x hx)
  refine ⟨F₀, ?_, hFu, ?_⟩
  · rw [contDiffOn_one_iff_derivWithin hu]
    exact ⟨fun x hx ↦ (hder x hx).differentiableWithinAt, hGc.congr hdw⟩
  · exact hGu.congr_right fun x hx ↦ (hdw x hx).symm

end Real
