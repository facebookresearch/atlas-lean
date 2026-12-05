/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.FiniteEntropy
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
public import MathlibExt.Probability.TotalVariationDistance

import MathlibExt.InformationTheory.MeasurePinsker

/-!
# Shannon entropy and statistical distance to uniform

For a law on the `n`-bit strings at statistical distance `δ` from uniform, the
entropy in bits is at least `(n - 1) * (1 - 2 * δ)`. In particular, if `n ≥ 1`
and `δ ≤ 1 / n²`, it is at least `n - 2`. The bound without the distance
hypothesis includes `n = 0`, when the alphabet consists of the empty string.

## References

* Yanyi Liu and Rafael Pass, “On One-way Functions and Kolmogorov Complexity”,
  2020 IEEE 61st Annual Symposium on Foundations of Computer Science (FOCS),
  pp. 1243–1254, §II-E, Lemma 2 (p. 1248). We use their cutoff at twice the
  uniform atom mass and improve the estimate to `2 * δ` for the mass above
  the cutoff by applying the event characterization of statistical distance.
-/

namespace InformationTheory

open MeasureTheory Set
open MathlibExt.Probability.TotalVariationDistance
open MathlibExt.InformationTheory.MeasurePinsker (abs_sub_le_totalVariationDist)
open scoped ENNReal

/-- **Shannon entropy lower bound from statistical distance to uniform.**
Let `p` be a probability mass function on the discrete alphabet of `n`-bit strings,
`U` its uniform law, and `δ` the supremum over events of the absolute difference
of their probabilities under `p` and `U` (equivalently, half the sum of the
absolute differences of the atom masses). The Shannon entropy `H(p)` in bits,
with zero-mass atoms contributing zero, is at least `(n - 1) * (1 - 2 * δ)`
for all natural `n`, including `n = 0` (the singleton empty-string alphabet).
For `n ≥ 1`, if `δ ≤ 1 / n²`, then `H(p) ≥ n - 2`. Both subtractions in the
bounds are in `ℝ`, not truncated natural subtraction.

Source: Yanyi Liu and Rafael Pass, “On One-way Functions and Kolmogorov Complexity”,
FOCS 2020, §II-E, Lemma 2 (p. 1248), which gives the `n - 2` bound for `n ≥ 4`.
The all-`n` bound uses the event form of statistical distance. -/
public theorem shannonEntropy_lower_bound_of_distance_to_uniform (n : ℕ)
    (p : PMF (Fin n → Bool)) :
    let δ := totalVariationDist p.toMeasure (PMF.uniformFintype (Fin n → Bool)).toMeasure
    ((n : ℝ) - 1) * (1 - 2 * δ) ≤ shannonEntropy p ∧
      (1 ≤ n → δ ≤ 1 / (n : ℝ) ^ 2 → (n : ℝ) - 2 ≤ shannonEntropy p) := by
  classical
  let q := PMF.uniformFintype (Fin n → Bool)
  let δ := totalVariationDist p.toMeasure q.toMeasure
  change ((n : ℝ) - 1) * (1 - 2 * δ) ≤ shannonEntropy p ∧ _
  by_cases hn : n = 0
  · subst n
    have hpq : p = q := by
      ext a
      have hone (r : PMF (Fin 0 → Bool)) : r a = 1 :=
        (tsum_eq_single a (fun b hb ↦ (hb (Subsingleton.elim b a)).elim)).symm.trans r.tsum_coe
      rw [hone p, hone q]
    have hδ : δ = 0 := by simp [δ, hpq, totalVariationDist_self]
    constructor
    · simp only [hδ, Nat.cast_zero, mul_zero, sub_zero, zero_sub, mul_one]
      exact le_trans (by norm_num) (shannonEntropy_nonneg p)
    · omega
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have h₁ : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr hn'
  let bad := Finset.univ.filter fun x ↦ 2 * (q x).toReal < (p x).toReal
  have hbad : MeasurableSet (bad : Set (Fin n → Bool)) := bad.measurableSet
  have hsum (r : PMF (Fin n → Bool)) :
      r.toMeasure.real (bad : Set (Fin n → Bool)) = ∑ x ∈ bad, (r x).toReal := by
    rw [measureReal_def, PMF.toMeasure_apply_finset, ENNReal.toReal_sum]
    exact fun x _ ↦ PMF.apply_ne_top r x
  have hmass : p.toMeasure.real (bad : Set (Fin n → Bool)) ≤ 2 * δ := by
    have htwice : (∑ x ∈ bad, (q x).toReal * 2) ≤ ∑ x ∈ bad, (p x).toReal := by
      refine Finset.sum_le_sum fun x hx ↦ ?_
      rw [mul_comm]
      exact (Finset.mem_filter.mp hx).2.le
    rw [← Finset.sum_mul, ← hsum q, ← hsum p] at htwice
    have hevent : p.toMeasure.real (bad : Set (Fin n → Bool)) -
        q.toMeasure.real (bad : Set (Fin n → Bool)) ≤ δ :=
      (le_abs_self _).trans (abs_sub_le_totalVariationDist hbad)
    linarith only [htwice, hevent]
  have hgood (x : Fin n → Bool) (hx : x ∈ (bad : Set (Fin n → Bool))ᶜ) :
      ENNReal.ofReal ((n : ℝ) - 1) ≤ surprisal (p x) := by
    by_cases hp : p x = 0
    · simp [hp, surprisal_zero]
    have hpx : 0 < (p x).toReal := ENNReal.toReal_pos hp (PMF.apply_ne_top p x)
    have hq : (q x).toReal = ((2 : ℝ) ^ n)⁻¹ := by
      simp [q]
    have hle : (p x).toReal ≤ 2 / (2 : ℝ) ^ n := by
      rw [div_eq_mul_inv, ← hq]
      exact le_of_not_gt fun h ↦ hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hlog := Real.logb_le_logb_of_le one_lt_two hpx hle
    rw [Real.logb_div two_ne_zero (pow_ne_zero _ two_ne_zero), Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, mul_one] at hlog
    rw [surprisal_of_ne_zero hp]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hint : ENNReal.ofReal ((n : ℝ) - 1) * p.toMeasure (bad : Set (Fin n → Bool))ᶜ ≤
      ENNReal.ofReal (shannonEntropy p) := by
    calc
      _ = ∫⁻ x, (bad : Set (Fin n → Bool))ᶜ.indicator
          (fun _ ↦ ENNReal.ofReal ((n : ℝ) - 1)) x ∂p.toMeasure :=
        (lintegral_indicator_const hbad.compl _).symm
      _ ≤ ∫⁻ x, surprisal (p x) ∂p.toMeasure := by
        apply lintegral_mono
        intro x
        by_cases hx : x ∈ (bad : Set (Fin n → Bool))ᶜ
        · rw [Set.indicator_of_mem hx]
          exact hgood x hx
        · rw [Set.indicator_of_notMem hx]
          exact zero_le
      _ = crossEntropy p p := lintegral_surprisal p p
      _ = _ := by
        rw [crossEntropy_eq_shannonEntropy_add_klDiv, klDiv_self, ENNReal.zero_div, add_zero]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hint
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal h₁,
    ENNReal.toReal_ofReal (shannonEntropy_nonneg p)] at hreal
  have hsharp : ((n : ℝ) - 1) * (1 - 2 * δ) ≤ shannonEntropy p := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ h₁) hreal
    rw [← measureReal_def, probReal_compl_eq_one_sub hbad]
    exact sub_le_sub_left hmass 1
  refine ⟨hsharp, fun _ hδ ↦ ?_⟩
  change δ ≤ 1 / (n : ℝ) ^ 2 at hδ
  have hn0 : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn'
  have hcost : 2 * ((n : ℝ) - 1) * δ ≤ 1 := calc
    _ ≤ 2 * ((n : ℝ) - 1) * (1 / (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hδ (mul_nonneg zero_le_two h₁)
    _ ≤ 1 := by
      rw [mul_one_div, div_le_iff₀ (sq_pos_of_pos hn0), one_mul]
      nlinarith only [sq_nonneg ((n : ℝ) - 1)]
  nlinarith only [hsharp, hcost]

end InformationTheory
