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
import Mathlib.Analysis.Normed.Group.Continuity
import MathlibExt.InformationTheory.MeasurePinsker
import MathlibExt.MeasureTheory.Function.ScheffeLemma
import MathlibExt.Probability.TotalVariationDistancePMF

/-!
# Convergence of laws on the nonnegative integers

For laws `pₙ` and `q` on `ℕ`, with distribution functions `Fₙ(k) = ∑_{j ≤ k} pₙ(j)` and
`G(k) = ∑_{j ≤ k} q(j)`, the following are equivalent:

* `Fₙ(k) → G(k)` for each `k`;
* `pₙ(k) → q(k)` for each `k`;
* `d_TV(pₙ, q) → 0`, where `d_TV(pₙ, q) = sup_E |pₙ(E) - q(E)| = (1/2) ∑ₖ |pₙ(k) - q(k)|`.

Under these criteria the distribution functions and the mass functions converge uniformly in `k`.
Masses are taken as real numbers. The distance is main's
`MathlibExt.Probability.TotalVariationDistance.totalVariationDist` of the two measures, and the
theorem also states that it is half the `ℓ¹` distance of the masses.

## Main definitions

* `NatLawConvergence.mass`, `NatLawConvergence.cdf`: the real mass and distribution function of a
  law on `ℕ`.

## Main results

* `NatLawConvergence.tendsto_cdf_mass_totalVariationDist_tfae`: the formula for the distance, the
  equivalence of the three criteria, and the uniform convergence in `k` of the distribution
  functions and of the mass functions under them.

## References

* [P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (§IX.2.1, Definition IX.1, (5) and (7),
  pp. 621–622; Notes IX.2 and IX.4, p. 623)][flajolet2009analytic]
-/

@[expose] public section

open MeasureTheory Filter Topology Finset

namespace MathlibExt.Probability.NatLawConvergence

/-- The mass `p k`, as a real number, that a law `p` on `ℕ` gives to `k`.

Source: [P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (§IX.2.1, Definition IX.1, (7),
p. 621)][flajolet2009analytic]. -/
noncomputable def mass (p : PMF ℕ) (k : ℕ) : ℝ := (p k).toReal

/-- The distribution function of a law `p` on `ℕ` at `k`: the real number `∑_{j ≤ k} p j`.

Source: [P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (§IX.2.1, Definition IX.1, (5),
p. 621)][flajolet2009analytic]. -/
noncomputable def cdf (p : PMF ℕ) (k : ℕ) : ℝ := ∑ j ∈ range (k + 1), mass p j

/-- Half the `ℓ¹` distance `(1/2) ∑ₖ |mass p k - mass q k|` between the mass functions of two laws
`p` and `q` on `ℕ`. -/
private noncomputable def halfL1 (p q : PMF ℕ) : ℝ := (1 / 2) * ∑' k, |mass p k - mass q k|

private lemma mass_nonneg (p : PMF ℕ) (k : ℕ) : 0 ≤ mass p k := ENNReal.toReal_nonneg

private lemma hasSum_mass (p : PMF ℕ) : HasSum (mass p) 1 := by
  have hs : Summable (mass p) := ENNReal.summable_toReal p.tsum_coe_ne_top
  have h1 : ∑' k, mass p k = 1 := by
    simp only [mass]
    rw [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one]
  exact h1 ▸ hs.hasSum

private lemma summable_abs_sub_mass (p q : PMF ℕ) : Summable fun k => |mass p k - mass q k| :=
  ((hasSum_mass p).summable.sub (hasSum_mass q).summable).abs

/-- A coordinate of the difference of two masses is at most twice the distance. -/
private lemma abs_mass_sub_le (p q : PMF ℕ) (k : ℕ) : |mass p k - mass q k| ≤ 2 * halfL1 p q := by
  have h := (summable_abs_sub_mass p q).le_tsum k fun _ _ => abs_nonneg _
  unfold halfL1
  linarith

/-- A coordinate of the difference of two distribution functions is at most twice the
distance. -/
private lemma abs_cdf_sub_le (p q : PMF ℕ) (k : ℕ) : |cdf p k - cdf q k| ≤ 2 * halfL1 p q := by
  have h1 : |cdf p k - cdf q k| ≤ ∑ j ∈ range (k + 1), |mass p j - mass q j| := by
    simpa [cdf, ← Finset.sum_sub_distrib] using
      Finset.abs_sum_le_sum_abs (fun j => mass p j - mass q j) (range (k + 1))
  have h2 : ∑ j ∈ range (k + 1), |mass p j - mass q j| ≤ ∑' j, |mass p j - mass q j| :=
    (summable_abs_sub_mass p q).sum_le_tsum _ fun _ _ => abs_nonneg _
  unfold halfL1
  linarith

private lemma eLpNorm_mass (p : PMF ℕ) :
    eLpNorm (mass p) 1 (Measure.count : Measure ℕ) = 1 := by
  rw [eLpNorm_one_eq_lintegral_eNorm measurable_from_nat.aestronglyMeasurable, lintegral_count]
  have h : ∀ k, ‖mass p k‖ₑ = p k := fun k => by
    rw [Real.eNorm_of_nonneg (mass_nonneg p k)]
    exact ENNReal.ofReal_toReal (p.apply_ne_top k)
  simp_rw [h]
  exact p.tsum_coe

private lemma toReal_eLpNorm_sub (p q : PMF ℕ) :
    (eLpNorm (mass p - mass q) 1 (Measure.count : Measure ℕ)).toReal =
      ∑' k, |mass p k - mass q k| := by
  rw [eLpNorm_one_eq_lintegral_eNorm measurable_from_nat.aestronglyMeasurable, lintegral_count,
    ENNReal.tsum_toReal_eq fun k => eNorm_ne_top]
  refine tsum_congr fun k => ?_
  rw [Pi.sub_apply, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)]

/-- Pointwise convergence of the masses gives convergence of the half `ℓ¹` distance: Scheffé's
lemma for the counting measure on `ℕ`. -/
private lemma tendsto_halfL1_of_tendsto_mass {p : ℕ → PMF ℕ} {q : PMF ℕ}
    (h : ∀ k, Tendsto (fun n => mass (p n) k) atTop (𝓝 (mass q k))) :
    Tendsto (fun n => halfL1 (p n) q) atTop (𝓝 0) := by
  have hg : MemLp (mass q) 1 (Measure.count : Measure ℕ) := by
    rw [memLp_one_iff_integrable, integrable_count_iff]
    simpa [Real.norm_eq_abs, abs_of_nonneg (mass_nonneg q _)] using (hasSum_mass q).summable
  have hs := scheffe_lemma (μ := (Measure.count : Measure ℕ)) (f := fun n => mass (p n))
    (g := mass q) (fun n => measurable_from_nat.aestronglyMeasurable) hg
    (Eventually.of_forall h) (by simp only [eLpNorm_mass]; exact tendsto_const_nhds)
  have h0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hs
  have h1 := h0.const_mul (1 / 2 : ℝ)
  simpa [Function.comp_def, toReal_eLpNorm_sub, halfL1] using h1

/-- The three criteria are equivalent. -/
private theorem tfae_cdf_mass_halfL1 (p : ℕ → PMF ℕ) (q : PMF ℕ) :
    List.TFAE
      [∀ k, Tendsto (fun n => cdf (p n) k) atTop (𝓝 (cdf q k)),
       ∀ k, Tendsto (fun n => mass (p n) k) atTop (𝓝 (mass q k)),
       Tendsto (fun n => halfL1 (p n) q) atTop (𝓝 0)] := by
  tfae_have 1 → 2 := by
    intro h k
    cases k with
    | zero => simpa [cdf] using h 0
    | succ k =>
      have h1 := (h (k + 1)).sub (h k)
      have e : ∀ r : PMF ℕ, mass r (k + 1) = cdf r (k + 1) - cdf r k := by
        intro r
        simp [cdf, Finset.sum_range_succ]
      simpa [e] using h1
  tfae_have 2 → 1 := fun h k => tendsto_finsetSum _ fun j _ => h j
  tfae_have 2 → 3 := tendsto_halfL1_of_tendsto_mass
  tfae_have 3 → 2 := by
    intro h k
    have h2 : Tendsto (fun n => 2 * halfL1 (p n) q) atTop (𝓝 0) := by simpa using h.const_mul 2
    have h3 : Tendsto (fun n => mass (p n) k - mass q k) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => by simpa [Real.norm_eq_abs] using abs_mass_sub_le (p n) q k) h2
    exact tendsto_sub_nhds_zero_iff.mp h3
  tfae_finish

private theorem tendstoUniformly_cdf_of_tendsto_halfL1 {p : ℕ → PMF ℕ} {q : PMF ℕ}
    (h : Tendsto (fun n => halfL1 (p n) q) atTop (𝓝 0)) :
    TendstoUniformly (fun n k => cdf (p n) k) (cdf q) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have h2 : Tendsto (fun n => 2 * halfL1 (p n) q) atTop (𝓝 0) := by simpa using h.const_mul 2
  filter_upwards [(tendsto_order.1 h2).2 ε hε] with n hn k
  rw [Real.dist_eq, abs_sub_comm]
  exact lt_of_le_of_lt (abs_cdf_sub_le (p n) q k) hn

private theorem tendstoUniformly_mass_of_tendsto_halfL1 {p : ℕ → PMF ℕ} {q : PMF ℕ}
    (h : Tendsto (fun n => halfL1 (p n) q) atTop (𝓝 0)) :
    TendstoUniformly (fun n k => mass (p n) k) (mass q) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have h2 : Tendsto (fun n => 2 * halfL1 (p n) q) atTop (𝓝 0) := by simpa using h.const_mul 2
  filter_upwards [(tendsto_order.1 h2).2 ε hε] with n hn k
  rw [Real.dist_eq, abs_sub_comm]
  exact lt_of_le_of_lt (abs_mass_sub_le (p n) q k) hn

/-- The supremum total variation distance of two laws on `ℕ` is half the `ℓ¹` distance of their
masses. -/
private lemma totalVariationDist_toMeasure_eq_halfL1 (p q : PMF ℕ) :
    TotalVariationDistance.totalVariationDist p.toMeasure q.toMeasure = halfL1 p q := by
  have h1 := (TotalVariationDistance.tvDist_toMeasure_eq_tsum_abs_sub p q).2
  have h2 := MathlibExt.InformationTheory.MeasurePinsker.tvDist_eq_two_mul_totalVariationDist
    p.toMeasure q.toMeasure
  unfold halfL1 mass
  linarith

open TotalVariationDistance in
/-- **Convergence of laws on the nonnegative integers.** Let `p n` (`n ∈ ℕ`) and `q` be laws on
`ℕ` (probability mass functions), with real masses `mass (p n) k`, `mass q k` and distribution
functions `cdf (p n) k = ∑_{j ≤ k} mass (p n) j`, `cdf q k = ∑_{j ≤ k} mass q j`. The total
variation distance `totalVariationDist (p n).toMeasure q.toMeasure` is
`(1/2) ∑ₖ |mass (p n) k - mass q k|`. The following three statements are equivalent:
`cdf (p n) k → cdf q k` for every `k`; `mass (p n) k → mass q k` for every `k`; and
`totalVariationDist (p n).toMeasure q.toMeasure → 0`. Moreover, when they hold,
`cdf (p n) k → cdf q k` and `mass (p n) k → mass q k` hold uniformly in the integer `k`.

Source: [P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (§IX.2.1, Definition IX.1, (5) and
(7), and the remark that (5) and (7) imply one another, pp. 621–622, for the equivalence of the
first two statements; Note IX.2, p. 623, for the uniform convergence; Note IX.4, p. 623, for the
two forms of the distance and for convergence implying that the distance tends to `0`)]
[flajolet2009analytic]. The source does not state the implication from the distance tending to `0`
to (7); it is derived here from `|mass (p n) k - mass q k| ≤ 2 * totalVariationDist …`. -/
theorem tendsto_cdf_mass_totalVariationDist_tfae (p : ℕ → PMF ℕ) (q : PMF ℕ) :
    (∀ n, totalVariationDist (p n).toMeasure q.toMeasure =
      (1 / 2) * ∑' k, |mass (p n) k - mass q k|) ∧
    List.TFAE
      [∀ k, Tendsto (fun n => cdf (p n) k) atTop (𝓝 (cdf q k)),
       ∀ k, Tendsto (fun n => mass (p n) k) atTop (𝓝 (mass q k)),
       Tendsto (fun n => totalVariationDist (p n).toMeasure q.toMeasure) atTop (𝓝 0)] ∧
    ((∀ k, Tendsto (fun n => mass (p n) k) atTop (𝓝 (mass q k))) →
      TendstoUniformly (fun n k => cdf (p n) k) (cdf q) atTop ∧
      TendstoUniformly (fun n k => mass (p n) k) (mass q) atTop) := by
  have hb : ∀ n, totalVariationDist (p n).toMeasure q.toMeasure = halfL1 (p n) q :=
    fun n => totalVariationDist_toMeasure_eq_halfL1 (p n) q
  have hfun : (fun n => totalVariationDist (p n).toMeasure q.toMeasure) =
      fun n => halfL1 (p n) q := funext hb
  refine ⟨hb, ?_, fun h => ?_⟩
  · rw [hfun]
    exact tfae_cdf_mass_halfL1 p q
  · have hd := tendsto_halfL1_of_tendsto_mass h
    exact ⟨tendstoUniformly_cdf_of_tendsto_halfL1 hd, tendstoUniformly_mass_of_tendsto_halfL1 hd⟩

end MathlibExt.Probability.NatLawConvergence
