/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import MathlibExt.Probability.Distributions.Semicircle
public import MathlibExt.Probability.WignerSemicircle.Walk

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Moments.Variance
import MathlibExt.Probability.WignerSemicircle.ExpectedMoments
import MathlibExt.Probability.WignerSemicircle.MomentVariance

/-!
# Almost sure convergence of the moments for bounded entries

For an array `X i j` (`i, j ∈ ℕ`) of measurable random variables bounded by a constant, whose
entries `X i j`, `i ≤ j`, are independent, identically distributed, centred and of variance `1`,
almost surely every moment `n⁻¹ tr (W_n / √n)^k` (`k ≥ 1`) of the
empirical spectral measure converges to the corresponding moment of the semicircle law: the
expected moments converge, and their variances are summable, so Chebyshev's inequality and the
Borel–Cantelli lemma apply (Anderson, Guionnet and Zeitouni, *An Introduction to Random Matrices*,
§2.1.3).
-/

@[expose] public section

namespace MathlibExt.Probability.WignerSemicircle

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace BoundedEntries

/-- `traceMoment X n k` is measurable when every entry is. -/
private lemma measurable_traceMoment {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → ℕ → Ω → ℝ}
    (hmeas : ∀ i j, Measurable (X i j)) (n k : ℕ) : Measurable (traceMoment X n k) := by
  unfold traceMoment
  exact (Finset.measurable_sum _ fun w _ =>
    Finset.measurable_prod _ fun t _ => hmeas _ _).const_mul _

/-- `traceMoment X n k` is square integrable when the entries are measurable and bounded. -/
private lemma memLp_traceMoment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : ℕ → ℕ → Ω → ℝ} (hmeas : ∀ i j, Measurable (X i j)) {B : ℝ}
    (hbdd : ∀ i j ω, |X i j ω| ≤ B) (n k : ℕ) : MemLp (traceMoment X n k) 2 μ := by
  refine MemLp.of_bound (measurable_traceMoment hmeas n k).aestronglyMeasurable
    (|((n : ℝ) * Real.sqrt n ^ k)⁻¹| * ∑ _w : Fin k → Fin n, B ^ k) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, traceMoment, abs_mul]
  gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  rw [Finset.abs_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun t _ => hbdd _ _ _).trans_eq (by simp)

/-- Chebyshev's inequality and the Borel–Cantelli lemma: if `Var (T n) ≤ C / n²`, then almost
surely `|T (n + 1) - 𝔼 T (n + 1)| < ε` for all large `n`. -/
private lemma ae_eventually_abs_sub_integral_lt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ℕ → Ω → ℝ} (hT : ∀ n, MemLp (T n) 2 μ) {C : ℝ}
    (hC : ∀ n : ℕ, 0 < n → variance (T n) μ ≤ C / (n : ℝ) ^ 2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, |T (n + 1) ω - ∫ ω', T (n + 1) ω' ∂μ| < ε := by
  have hsumm : Summable fun n : ℕ => max C 0 / ε ^ 2 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
    ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left _
  have hnonneg : ∀ n : ℕ, 0 ≤ max C 0 / ε ^ 2 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := fun n =>
    mul_nonneg (div_nonneg (le_max_right _ _) (sq_nonneg _)) (by positivity)
  have hsum : ∑' n, μ {ω | ε ≤ |T (n + 1) ω - ∫ ω', T (n + 1) ω' ∂μ|} ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top
      (r := ∑' n : ℕ, max C 0 / ε ^ 2 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2))) ?_
    rw [ENNReal.ofReal_tsum_of_nonneg hnonneg hsumm]
    refine tsum_le_tsum fun n => (meas_ge_le_variance_div_sq (hT (n + 1)) hε).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := hC (n + 1) n.succ_pos
    have h2 : C / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ max C 0 / ((n + 1 : ℕ) : ℝ) ^ 2 := by
      gcongr
      exact le_max_left _ _
    calc variance (T (n + 1)) μ / ε ^ 2 ≤ max C 0 / ((n + 1 : ℕ) : ℝ) ^ 2 / ε ^ 2 := by
          gcongr
          exact h1.trans h2
      _ = max C 0 / ε ^ 2 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by ring
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω] with n hn
  simpa using hn

end BoundedEntries

open BoundedEntries

/-- **The moments of a Wigner matrix with bounded entries converge almost surely.** Let `X i j`
(`i, j ∈ ℕ`) be measurable random variables bounded by `B`, with the entries `X i j`, `i ≤ j`,
independent, identically distributed, of mean `0` and of variance `1`. Then almost surely, for
every `k ≥ 1`, `traceMoment X n k → ∫ xᵏ dσ` as `n → ∞`, where `σ` is the semicircle
distribution. The proof does not use that the entries are identically distributed: it needs only
their measurability, independence, bound, means and variances. -/
theorem ae_tendsto_traceMoment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℕ → ℕ → Ω → ℝ) (hmeas : ∀ i j, Measurable (X i j))
    (hindep : iIndepFun (fun ij : {p : ℕ × ℕ // p.1 ≤ p.2} => X ij.val.1 ij.val.2) μ)
    (_hident : ∀ i j i' j', i ≤ j → i' ≤ j' → IdentDistrib (X i j) (X i' j') μ μ)
    {B : ℝ} (hbdd : ∀ i j ω, |X i j ω| ≤ B)
    (hmean : ∀ i j, i ≤ j → ∫ ω, X i j ω ∂μ = 0)
    (hvar : ∀ i j, i ≤ j → ∫ ω, X i j ω ^ 2 ∂μ = 1) :
    ∀ᵐ ω ∂μ, ∀ k : ℕ, 0 < k →
      Tendsto (fun n : ℕ => traceMoment X n k ω) atTop (𝓝 (∫ x, x ^ k ∂semicircleReal)) := by
  have hdev : ∀ k : ℕ, ∀ᵐ ω ∂μ, ∀ j : ℕ, ∀ᶠ n in atTop,
      |traceMoment X (n + 1) k ω - ∫ ω', traceMoment X (n + 1) k ω' ∂μ| < 1 / ((j : ℝ) + 1) := by
    intro k
    obtain ⟨C, hC⟩ := exists_variance_traceMoment_le μ X hmeas hindep hbdd hmean k
    exact ae_all_iff.2 fun j =>
      ae_eventually_abs_sub_integral_lt (fun n => memLp_traceMoment hmeas hbdd n k) hC
        (by positivity)
  filter_upwards [ae_all_iff.2 hdev] with ω hω k hk
  have hE := (tendsto_add_atTop_iff_nat 1).2
    (tendsto_integral_traceMoment μ X hmeas hindep _hident hbdd hmean hvar hk)
  have hD : Tendsto (fun n : ℕ =>
      traceMoment X (n + 1) k ω - ∫ ω', traceMoment X (n + 1) k ω' ∂μ) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    filter_upwards [hω k j] with n hn
    rw [Real.dist_eq, sub_zero]
    exact hn.trans hj
  refine (tendsto_add_atTop_iff_nat 1).1 ?_
  simpa using hD.add hE

end MathlibExt.Probability.WignerSemicircle
