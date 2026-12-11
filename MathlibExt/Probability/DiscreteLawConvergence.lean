/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import MathlibExt.Probability.TotalVariationDistance
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.TFAE
import MathlibExt.InformationTheory.MeasurePinsker
import MathlibExt.MeasureTheory.Function.ScheffeLemma
import MathlibExt.Probability.TotalVariationDistancePMF

/-!
# Convergence of laws on the nonnegative integers

For probability mass functions `p n` and `q` on `ℕ`, with distribution functions
`F n k = ∑ j ≤ k, p n j` and `G k = ∑ j ≤ k, q j`, three criteria of convergence of `p n` to `q`
are equivalent: `F n k → G k` for each `k`, `p n k → q k` for each `k`, and
`totalVariationDist (p n).toMeasure q.toMeasure → 0`. When they hold, both convergences are
uniform in `k`. The total variation distance of two such laws is half the `ℓ¹` distance
`∑' k, |p n k - q k|` of their masses.

## Main results

* `tendsto_cdf_mass_totalVariationDist_tfae`: the `ℓ¹` form of the total variation distance, the
  equivalence of the three criteria, and the uniform convergence of the distribution functions
  and of the masses.

## Proof

The distribution functions and the masses determine one another by summing and differencing.
Pointwise convergence of the masses gives `∑' k, |p n k - q k| → 0` by Scheffé's lemma
(`MeasureTheory.scheffe_lemma`) for the counting measure, as both laws have total mass `1`.
Every `|F n k - G k|` and every `|p n k - q k|` is the difference of the two measures on one set,
`{0, …, k}` or `{k}`, so both are at most the total variation distance, which gives the uniform
convergence and the converse implications. The `ℓ¹` form combines
`TotalVariationDistance.tvDist_toMeasure_eq_tsum_abs_sub` with
`MeasurePinsker.tvDist_eq_two_mul_totalVariationDist`.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, the authors' posting
  https://ac.cs.princeton.edu/home/AC.pdf (dated 3 October 2008), §IX.2.1, Definition IX.1 and
  the remark after it (pp. 621–622), and Notes IX.2 and IX.4 (p. 623).
-/

@[expose] public section

open MeasureTheory Filter Topology
open MathlibExt.Probability.TotalVariationDistance (totalVariationDist)

namespace MathlibExt.Probability.DiscreteLawConvergence

-- The total variation distance of two laws on `ℕ` is half the `ℓ¹` distance of their masses.
private lemma totalVariationDist_eq_half_tsum (p q : PMF ℕ) :
    totalVariationDist p.toMeasure q.toMeasure =
      1 / 2 * ∑' k, |(p k).toReal - (q k).toReal| := by
  have h₁ := (TotalVariationDistance.tvDist_toMeasure_eq_tsum_abs_sub p q).2
  have h₂ := InformationTheory.MeasurePinsker.tvDist_eq_two_mul_totalVariationDist
    p.toMeasure q.toMeasure
  linarith

-- The mass of `{0, …, k}` is the distribution function at `k`.
private lemma real_range_succ (p : PMF ℕ) (k : ℕ) :
    p.toMeasure.real (Finset.range (k + 1) : Set ℕ) =
      ∑ j ∈ Finset.range (k + 1), (p j).toReal := by
  rw [measureReal_def, PMF.toMeasure_apply_finset,
    ENNReal.toReal_sum fun j _ => p.apply_ne_top j]

-- The mass of `{k}` is `p k`.
private lemma real_singleton (p : PMF ℕ) (k : ℕ) :
    p.toMeasure.real {k} = (p k).toReal := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton p k (measurableSet_singleton k)]

private lemma abs_cdf_sub_le (p q : PMF ℕ) (k : ℕ) :
    |∑ j ∈ Finset.range (k + 1), (p j).toReal - ∑ j ∈ Finset.range (k + 1), (q j).toReal| ≤
      totalVariationDist p.toMeasure q.toMeasure := by
  rw [← real_range_succ, ← real_range_succ]
  exact InformationTheory.MeasurePinsker.abs_sub_le_totalVariationDist
    (Finset.range (k + 1)).measurableSet

private lemma abs_mass_sub_le (p q : PMF ℕ) (k : ℕ) :
    |(p k).toReal - (q k).toReal| ≤ totalVariationDist p.toMeasure q.toMeasure := by
  rw [← real_singleton, ← real_singleton]
  exact InformationTheory.MeasurePinsker.abs_sub_le_totalVariationDist
    (measurableSet_singleton k)

-- The masses of a law on `ℕ`, as real numbers, sum to `1`.
private lemma hasSum_toReal (p : PMF ℕ) : HasSum (fun k => (p k).toReal) 1 := by
  have hs : Summable fun k => (p k).toReal :=
    ENNReal.summable_toReal (by rw [p.tsum_coe]; exact ENNReal.one_ne_top)
  convert hs.hasSum
  rw [← ENNReal.tsum_toReal_eq fun k => p.apply_ne_top k, p.tsum_coe, ENNReal.toReal_one]

-- Pointwise convergence of the masses gives convergence of the `ℓ¹` distance to `0`, by
-- Scheffé's lemma for the counting measure.
private lemma tendsto_tsum_abs_sub (p : ℕ → PMF ℕ) (q : PMF ℕ)
    (h : ∀ k, Tendsto (fun n => (p n k).toReal) atTop (𝓝 (q k).toReal)) :
    Tendsto (fun n => ∑' k, |(p n k).toReal - (q k).toReal|) atTop (𝓝 0) := by
  have hmeas : ∀ z : ℕ → ℝ, AEStronglyMeasurable z Measure.count := fun z =>
    Measurable.of_discrete.aestronglyMeasurable
  have hnorm : ∀ z : ℕ → ℝ, Summable (fun k => |z k|) →
      eLpNorm z 1 Measure.count = ENNReal.ofReal (∑' k, |z k|) := by
    intro z hz
    rw [eLpNorm_one_eq_lintegral_eNorm (hmeas z), lintegral_count,
      ENNReal.ofReal_tsum_of_nonneg (fun k => abs_nonneg _) hz]
    exact tsum_congr fun k => Real.eNorm_eq_ofReal_abs (z k)
  have hlaw : ∀ r : PMF ℕ, eLpNorm (fun k => (r k).toReal) 1 Measure.count = 1 := by
    intro r
    have hr := hasSum_toReal r
    have habs : Summable fun k => |(r k).toReal| :=
      hr.summable.congr fun k => (abs_of_nonneg ENNReal.toReal_nonneg).symm
    rw [hnorm _ habs, tsum_congr fun k => abs_of_nonneg ENNReal.toReal_nonneg, hr.tsum_eq,
      ENNReal.ofReal_one]
  have hq : Summable fun k => |(q k).toReal| :=
    (hasSum_toReal q).summable.congr fun k => (abs_of_nonneg ENNReal.toReal_nonneg).symm
  have hS := scheffe_lemma (μ := Measure.count) (f := fun n k => (p n k).toReal)
    (g := fun k => (q k).toReal) (fun n => hmeas _)
    (memLp_one_iff_integrable.2 (integrable_count_iff.2 (by simpa using hq)))
    (Eventually.of_forall h)
    (by simp only [hlaw]; exact tendsto_const_nhds)
  have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hS
  simp only [Function.comp_def, ENNReal.toReal_zero] at h'
  refine h'.congr fun n => ?_
  have hd : Summable fun k => |(p n k).toReal - (q k).toReal| :=
    ((hasSum_toReal (p n)).summable.sub (hasSum_toReal q).summable).abs
  rw [show ((fun k => (p n k).toReal) - fun k => (q k).toReal) =
      fun k => (p n k).toReal - (q k).toReal from rfl, hnorm _ hd,
    ENNReal.toReal_ofReal (tsum_nonneg fun k => abs_nonneg _)]

-- A quantity bounded by a vanishing total variation distance, uniformly in `k`, converges
-- uniformly.
private lemma tendstoUniformly_of_abs_sub_le {d : ℕ → ℝ} {F : ℕ → ℕ → ℝ} {G : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝 0)) (hle : ∀ n k, |F n k - G k| ≤ d n) :
    TendstoUniformly F G atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [hd.eventually (gt_mem_nhds hε)] with n hn k
  rw [Real.dist_eq, abs_sub_comm]
  exact (hle n k).trans_lt hn

/-- **Pointwise, local and total-variation convergence of laws on the nonnegative integers.**
Let $p_n$ ($n \in \mathbb{N}$) and $q$ be probability mass functions on the nonnegative integers
$\mathbb{N}$, with masses $p_n(k)$ and $q(k)$ taken as real numbers, and let
$F_n(k) = \sum_{j=0}^{k} p_n(j)$ and $G(k) = \sum_{j=0}^{k} q(j)$ be their distribution functions.
Write $d_{TV}(p_n, q)$ for the total variation distance $\sup_B |p_n(B) - q(B)|$ of the induced
probability measures, the supremum taken over all sets $B \subseteq \mathbb{N}$. Then:

1. $d_{TV}(p_n, q) = \frac{1}{2} \sum_{k \ge 0} |p_n(k) - q(k)|$ for every $n$;
2. the following are equivalent, with limits as $n \to \infty$: $F_n(k) \to G(k)$ for each
   $k \in \mathbb{N}$; $p_n(k) \to q(k)$ for each $k \in \mathbb{N}$; $d_{TV}(p_n, q) \to 0$;
3. when they hold, $F_n(k) \to G(k)$ and $p_n(k) \to q(k)$ uniformly in $k \in \mathbb{N}$.

Source: derived here, for the equivalence of conditions (5) and (7) of Definition IX.1
(§IX.2.1, pp. 621–622) and Notes IX.2 and IX.4 (p. 623) in P. Flajolet and R. Sedgewick,
*Analytic Combinatorics*, the authors' posting https://ac.cs.princeton.edu/home/AC.pdf (dated
3 October 2008), which are stated there for random variables supported by the nonnegative
integers, with $d_{TV} \to 0$ given there as a consequence of convergence in law but not as
equivalent to it. -/
theorem tendsto_cdf_mass_totalVariationDist_tfae (p : ℕ → PMF ℕ) (q : PMF ℕ) :
    let F : ℕ → ℕ → ℝ := fun n k => ∑ j ∈ Finset.range (k + 1), (p n j).toReal
    let G : ℕ → ℝ := fun k => ∑ j ∈ Finset.range (k + 1), (q j).toReal
    let d : ℕ → ℝ := fun n => totalVariationDist (p n).toMeasure q.toMeasure
    (∀ n, d n = 1 / 2 * ∑' k, |(p n k).toReal - (q k).toReal|) ∧
    [∀ k, Tendsto (fun n => F n k) atTop (𝓝 (G k)),
      ∀ k, Tendsto (fun n => (p n k).toReal) atTop (𝓝 (q k).toReal),
      Tendsto d atTop (𝓝 0)].TFAE ∧
    (Tendsto d atTop (𝓝 0) →
      TendstoUniformly F G atTop ∧
        TendstoUniformly (fun n k => (p n k).toReal) (fun k => (q k).toReal) atTop) := by
  intro F G d
  have hdist : ∀ n, d n = 1 / 2 * ∑' k, |(p n k).toReal - (q k).toReal| := fun n =>
    totalVariationDist_eq_half_tsum (p n) q
  have huniform : Tendsto d atTop (𝓝 0) →
      TendstoUniformly F G atTop ∧
        TendstoUniformly (fun n k => (p n k).toReal) (fun k => (q k).toReal) atTop :=
    fun hd => ⟨tendstoUniformly_of_abs_sub_le hd fun n k => abs_cdf_sub_le (p n) q k,
      tendstoUniformly_of_abs_sub_le hd fun n k => abs_mass_sub_le (p n) q k⟩
  refine ⟨hdist, ?_, huniform⟩
  tfae_have 1 → 2 := by
    intro hF k
    cases k with
    | zero => simpa [F, G] using hF 0
    | succ k =>
      have h := (hF (k + 1)).sub (hF k)
      simp only [F, G, Finset.sum_range_succ _ (k + 1), add_sub_cancel_left] at h
      exact h
  tfae_have 2 → 1 := fun hp k => tendsto_finsetSum _ fun j _ => hp j
  tfae_have 2 → 3 := by
    intro hp
    have h := (tendsto_tsum_abs_sub p q hp).const_mul (1 / 2)
    rw [mul_zero] at h
    exact h.congr fun n => (hdist n).symm
  tfae_have 3 → 2 := fun hd k => (huniform hd).2.tendsto_at k
  tfae_finish

end MathlibExt.Probability.DiscreteLawConvergence
