/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Process.Stopping
import MathlibExt.Probability.WaldEquation
import MathlibExt.Probability.WaldSecondEquation
import Mathlib.Probability.StrongLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Reward and dispersion of a stopped sequence of cycles -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace ProbabilityTheory.StoppedCycle

/-- For a natural-valued cycle count `K` and a real observable `X` of successive cycles,
`total K X` is the sum over indices strictly below `K`, including the last observed cycle.

Sources:
- Klobusicky, Fricks and Kramer, [§5.1, (64)](https://arxiv.org/abs/2007.02169). -/
noncomputable def total {Ω : Type*} (K : Ω → ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (K ω), X i ω

/-- For a constant speed `v` and square-integrable time `T` and reward `M` under a finite measure,
the variance of `M - v T` is `v² Var(T) + Var(M) - 2 v Cov(T,M)`.

Sources:
- Klobusicky, Fricks and Kramer, [§5.2, (77), (79)](https://arxiv.org/abs/2007.02169). -/
theorem variance_residual {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {T M : Ω → ℝ} (hT : MemLp T 2 μ) (hM : MemLp M 2 μ) (v : ℝ) :
    Var[fun ω ↦ M ω - v * T ω; μ] =
      v ^ 2 * Var[T; μ] + Var[M; μ] - 2 * v * cov[T, M; μ] := by
  rw [variance_fun_sub hM (hT.const_mul v), variance_const_mul, covariance_const_mul_right,
    covariance_comm M T]
  ring

private theorem indep_observable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {μ : Measure Ω} {X : Ω → A} {m : MeasurableSpace Ω}
    (h : Indep (MeasurableSpace.comap X inferInstance) m μ) {g : A → ℝ} (hg : Measurable g) :
    Indep (MeasurableSpace.comap (g ∘ X) inferInstance) m μ :=
  indep_of_indep_of_le_left h (MeasurableSpace.comap_le_comap_of_eq_comp g hg rfl)

/-- Let `C i = (duration, reward)` be identically distributed on a probability space, independent
of the filtration before cycle `i` and measurable just after it. Let `K` be a stopping time with
positive finite mean. Suppose each first-cycle coordinate is square-integrable and its mean
for the duration is positive. With `v = E[reward]/E[duration]`, the two stopped means equal
`E[K]` times their one-cycle means, their ratio is `v`, and the stopped mean square residual per
twice the stopped mean duration equals the one-cycle variance quadratic per twice its mean
duration. No independence of `K` from the cycle sequence is required.

Sources:
- Klobusicky, Fricks and Kramer, [§5, (64)–(66), (76)–(77)](https://arxiv.org/abs/2007.02169).
  The centered second-moment identity follows directly from Wald's second equation. -/
theorem stopped_transport {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (C : ℕ → Ω → ℝ × ℝ) (K : Ω → ℕ) {ℱ : Filtration ℕ m}
    (hid : ∀ i j, IdentDistrib (C i) (C j) μ μ)
    (hf : ∀ i, Indep (MeasurableSpace.comap (C i) inferInstance) (ℱ i) μ)
    (ha : ∀ i, Measurable[ℱ (i + 1)] (C i))
    (hs : IsStoppingTime ℱ (fun ω ↦ (K ω : WithTop ℕ)))
    (hi : Integrable (fun ω ↦ (K ω : ℝ)) μ) (hk : 0 < ∫ ω, (K ω : ℝ) ∂μ)
    (ht : MemLp (fun ω ↦ (C 0 ω).1) 2 μ) (hm : MemLp (fun ω ↦ (C 0 ω).2) 2 μ)
    (hp : 0 < ∫ ω, (C 0 ω).1 ∂μ) :
    let T := fun i ω ↦ (C i ω).1
    let M := fun i ω ↦ (C i ω).2
    let v := μ[M 0] / μ[T 0]
    μ[total K T] = (∫ ω, (K ω : ℝ) ∂μ) * μ[T 0] ∧
      μ[total K M] = (∫ ω, (K ω : ℝ) ∂μ) * μ[M 0] ∧
      μ[total K M] / μ[total K T] = v ∧
      (∫ ω, (total K M ω - v * total K T ω) ^ 2 ∂μ) / (2 * μ[total K T]) =
        (v ^ 2 * Var[T 0; μ] + Var[M 0; μ] - 2 * v * cov[T 0, M 0; μ]) / (2 * μ[T 0]) := by
  let T := fun i ω ↦ (C i ω).1
  let M := fun i ω ↦ (C i ω).2
  let v := μ[M 0] / μ[T 0]
  let g := fun x : ℝ × ℝ ↦ x.2 - v * x.1
  have hg : Measurable g := measurable_snd.sub (measurable_const.mul measurable_fst)
  have it : Integrable (T 0) μ := ht.integrable (by norm_num)
  have im : Integrable (M 0) μ := hm.integrable (by norm_num)
  have ht' : μ[total K T] = μ[T 0] * (∫ ω, (K ω : ℝ) ∂μ) :=
    wald_equation (fun i j ↦ (hid i j).comp measurable_fst) it hs
      (fun i ↦ indep_observable (hf i) measurable_fst) hi
  have hm' : μ[total K M] = μ[M 0] * (∫ ω, (K ω : ℝ) ∂μ) :=
    wald_equation (fun i j ↦ (hid i j).comp measurable_snd) im hs
      (fun i ↦ indep_observable (hf i) measurable_snd) hi
  have hg₂ : MemLp (g ∘ C 0) 2 μ := hm.sub (ht.const_mul v)
  have hzero : μ[g ∘ C 0] = 0 := by
    change (∫ ω, M 0 ω - v * T 0 ω ∂μ) = 0
    rw [integral_sub im (it.const_mul v), integral_const_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hp.ne').symm
  have hw := wald_second_equation (X := fun i ↦ g ∘ C i)
    (fun i j ↦ (hid i j).comp hg) (hg₂.integrable (by norm_num)) hzero hg₂.integrable_sq hs
    (fun i ↦ indep_observable (hf i) hg) (fun i ↦ hg.comp (ha i)) hi
  have hsum (ω : Ω) : (∑ i ∈ Finset.range (K ω), (g ∘ C i) ω) =
      total K M ω - v * total K T ω := by
    simp only [g, Function.comp_apply, total, M, T, Finset.sum_sub_distrib, Finset.mul_sum]
  simp only [hsum] at hw
  have hvar := variance_of_integral_eq_zero hg₂.aestronglyMeasurable.aemeasurable hzero
  rw [← hvar] at hw
  change _ = Var[fun ω ↦ M 0 ω - v * T 0 ω; μ] * _ at hw
  rw [variance_residual ht hm] at hw
  refine ⟨ht'.trans (mul_comm ..), hm'.trans (mul_comm ..), ?_, ?_⟩
  · change μ[total K M] / μ[total K T] = μ[M 0] / μ[T 0]
    rw [hm', ht', mul_div_mul_right _ _ hk.ne']
  · change (∫ ω, (total K M ω - v * total K T ω) ^ 2 ∂μ) / (2 * μ[total K T]) = _
    rw [hw, ht', ← mul_assoc, mul_div_mul_right _ _ hk.ne']

/-- For identically distributed pairwise independent observations `X i` in a measurable
space, let `f` and `g` be measurable, integrable on the first observation, with nonzero mean
of `g`. Almost surely the ratio of the two sample sums tends to the ratio of their means.
Zero denominators at finite sample sizes use real division in Lean.

Sources:
- Klobusicky, Fricks and Kramer, [§5.2, (72)–(75)](https://arxiv.org/abs/2007.02169), applied
  there to duration, displacement, and squared centered displacement of independent runs. -/
theorem ae_tendsto_sum_ratio {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X : ℕ → Ω → A)
    (hI : ∀ i j, i ≠ j → IndepFun (X i) (X j) μ) (hD : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    {f g : A → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hi : Integrable (f ∘ X 0) μ) (hj : Integrable (g ∘ X 0) μ) (hne : μ[g ∘ X 0] ≠ 0) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, f (X i ω)) /
      ∑ i ∈ Finset.range n, g (X i ω)) atTop (𝓝 (μ[f ∘ X 0] / μ[g ∘ X 0])) := by
  have H {u : A → ℝ} (hu : Measurable u) (hint : Integrable (u ∘ X 0) μ) :=
    strong_law_ae_real (fun i ↦ u ∘ X i) hint (fun i j h ↦ (hI i j h).comp hu hu)
      (fun i ↦ (hD i).comp hu)
  filter_upwards [H hf hi, H hg hj] with ω h₁ h₂
  refine (h₁.div h₂ hne).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact div_div_div_cancel_right₀ (by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0) _ _

/-- Let identically distributed pairwise independent runs `X i` have common law `Q`.
The completed-cycle count `N` and scalar observations `f,g` are measurable, and `f,g` are
integrable under `Q`. Suppose the integral of `g` over `{N > k}` is nonzero for every `k`.
Almost surely, simultaneously for all thresholds `k`, the ratio of sample sums with both
observations zeroed out when `N ≤ k` tends to the ratio of the two integrals over `{N > k}`.

Sources:
- Klobusicky, Fricks and Kramer, [§5.2, (74)–(75)](https://arxiv.org/abs/2007.02169),
  the inner (number-of-runs) limit. -/
theorem ae_censored_sample_ratios {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure A} (X : ℕ → Ω → A)
    (hI : ∀ i j, i ≠ j → IndepFun (X i) (X j) P) (hX : ∀ i, HasLaw (X i) Q P)
    {N : A → ℕ} (hN : Measurable N) {f g : A → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hi : Integrable f Q) (hj : Integrable g Q)
    (hn : ∀ k, (∫ x in {x | k < N x}, g x ∂Q) ≠ 0) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, Tendsto (fun n : ℕ ↦
      (∑ i ∈ Finset.range n, if k < N (X i ω) then f (X i ω) else 0) /
        ∑ i ∈ Finset.range n, if k < N (X i ω) then g (X i ω) else 0) atTop
      (𝓝 ((∫ x in {x | k < N x}, f x ∂Q) / ∫ x in {x | k < N x}, g x ∂Q)) := by
  rw [ae_all_iff]
  intro k
  let s := {x | k < N x}
  have hs : MeasurableSet s := hN measurableSet_Ioi
  have calcInt (u : A → ℝ) (hu : Integrable u Q) :
      P[(s.indicator u) ∘ X 0] = ∫ x in s, u x ∂Q :=
    ((hX 0).integral_comp (hu.indicator hs).aestronglyMeasurable).trans (integral_indicator hs)
  have h := ae_tendsto_sum_ratio X hI (fun i ↦ (hX i).identDistrib (hX 0))
    (hf.indicator hs) (hg.indicator hs) ((hX 0).integrable_comp (hi.indicator hs))
    ((hX 0).integrable_comp (hj.indicator hs)) (by rw [calcInt g hj]; exact hn k)
  rw [calcInt f hi, calcInt g hj] at h
  simpa only [s, Set.indicator_apply, Set.mem_ofPred_eq] using h

/-- For identically distributed pairwise independent sampled runs `X i = (duration, displacement)`
on a probability space, assume both coordinates have finite second moments and the mean duration
is positive. Almost surely the pooled displacement/time ratio converges to the ratio `v` of
the means. The pooled squared residuals about this same `v`, divided by twice the total time,
converge to `(v² Var(T) + Var(M) - 2v Cov(T,M))/(2 E[T])`, with moments of a single run.

Sources:
- Klobusicky, Fricks and Kramer, [§5.2, (72)–(73), (76)–(77)](https://arxiv.org/abs/2007.02169). -/
theorem ae_pooled_transport {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ × ℝ) (hI : ∀ i j, i ≠ j → IndepFun (X i) (X j) μ)
    (hD : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (ht : MemLp (fun ω ↦ (X 0 ω).1) 2 μ) (hm : MemLp (fun ω ↦ (X 0 ω).2) 2 μ)
    (hp : 0 < ∫ ω, (X 0 ω).1 ∂μ) :
    let T := fun i ω ↦ (X i ω).1
    let M := fun i ω ↦ (X i ω).2
    let v := μ[M 0] / μ[T 0]
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, M i ω) /
        ∑ i ∈ Finset.range n, T i ω) atTop (𝓝 v) ∧
      Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, (M i ω - v * T i ω) ^ 2) /
        (2 * ∑ i ∈ Finset.range n, T i ω)) atTop
        (𝓝 ((v ^ 2 * Var[T 0; μ] + Var[M 0; μ] - 2 * v * cov[T 0, M 0; μ]) / (2 * μ[T 0]))) := by
  intro T M v
  let R := fun z : ℝ × ℝ ↦ z.2 - v * z.1
  have it : Integrable (T 0) μ := ht.integrable (by norm_num)
  have im : Integrable (M 0) μ := hm.integrable (by norm_num)
  have hr : MemLp (R ∘ X 0) 2 μ := hm.sub (ht.const_mul v)
  have hzero : μ[R ∘ X 0] = 0 := by
    change (∫ ω, M 0 ω - v * T 0 ω ∂μ) = 0
    rw [integral_sub im (it.const_mul v), integral_const_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hp.ne').symm
  have hexp : (∫ ω, R (X 0 ω) ^ 2 ∂μ) =
      v ^ 2 * Var[T 0; μ] + Var[M 0; μ] - 2 * v * cov[T 0, M 0; μ] :=
    (variance_of_integral_eq_zero hr.aemeasurable hzero).symm.trans (variance_residual ht hm v)
  have hv := ae_tendsto_sum_ratio X hI hD measurable_snd measurable_fst im it hp.ne'
  have hsq : Measurable (fun z ↦ R z ^ 2) := (measurable_snd.sub
    (measurable_const.mul measurable_fst)).pow_const 2
  have hd := ae_tendsto_sum_ratio X hI hD hsq measurable_fst hr.integrable_sq it hp.ne'
  filter_upwards [hv, hd] with ω h₁ h₂
  refine ⟨h₁, ?_⟩
  have H := h₂.div_const 2
  change Tendsto (fun n : ℕ ↦ ((∑ i ∈ Finset.range n, R (X i ω) ^ 2) /
    (∑ i ∈ Finset.range n, T i ω)) / 2) atTop (𝓝 (((∫ ω, R (X 0 ω) ^ 2 ∂μ) / μ[T 0]) / 2)) at H
  simpa only [hexp, div_div, mul_comm (μ[T 0]) 2, mul_comm _ (2 : ℝ)] using H

end ProbabilityTheory.StoppedCycle
