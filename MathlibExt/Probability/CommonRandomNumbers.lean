/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Prod
import MathlibExt.Probability.ProportionalStratification

/-!
# Variance of common random numbers

For two square-integrable real functions of a draw from a probability law and a positive
sample size, compare the variance of the mean of their paired differences with the variance
of the difference of two independent sample means of the same size. The paired design has
no larger variance exactly when the covariance of the two functions under the draw law is
nonnegative. In particular, this holds for two square-integrable observations that are
functions of the same linearly ordered input and monotone in the same direction.

## References

* Art B. Owen, *Monte Carlo Theory, Methods and Examples*, chapter 8, “Variance reduction”,
  §8.6, p. 17, equations (8.19)–(8.21) and the variance comparison.
  https://artowen.su.domains/mc/Ch-var-basic.pdf
* `MathlibExt.Probability.Stratification.variance_plainMean` supplies the i.i.d. mean variance.
-/

open MeasureTheory ProbabilityTheory

namespace MathlibExt.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma covariance_nonneg_of_increments {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (h : ∀ x y, 0 ≤ (X x - X y) * (Y x - Y y)) : 0 ≤ cov[X, Y; μ] := by
  let X₁ := fun p : Ω × Ω ↦ X p.1
  let X₂ := fun p : Ω × Ω ↦ X p.2
  let Y₁ := fun p : Ω × Ω ↦ Y p.1
  let Y₂ := fun p : Ω × Ω ↦ Y p.2
  have hX₁ : MemLp X₁ 2 (μ.prod μ) := hX.comp_fst μ
  have hX₂ : MemLp X₂ 2 (μ.prod μ) := hX.comp_snd μ
  have hcov {e : Ω × Ω → Ω} (he : MeasurePreserving e (μ.prod μ) μ) :
      cov[X ∘ e, Y ∘ e; μ.prod μ] = cov[X, Y; μ] := by
    have hm := covariance_map (Z := e) (he.map_eq ▸ hX.aestronglyMeasurable)
      (he.map_eq ▸ hY.aestronglyMeasurable) he.measurable.aemeasurable
    rw [he.map_eq] at hm
    exact hm.symm
  have hcov₁ : cov[X₁, Y₁; μ.prod μ] = cov[X, Y; μ] := hcov measurePreserving_fst
  have hcov₂ : cov[X₂, Y₂; μ.prod μ] = cov[X, Y; μ] := hcov measurePreserving_snd
  have hcross₁ : cov[X₁, Y₂; μ.prod μ] = 0 := covariance_fst_snd_prod hX hY
  have hcross₂ : cov[X₂, Y₁; μ.prod μ] = 0 :=
    (covariance_comm _ _).trans (covariance_fst_snd_prod hY hX)
  have hXdiff : (μ.prod μ)[fun p ↦ X₁ p - X₂ p] = 0 := by
    rw [integral_sub (hX₁.integrable one_le_two) (hX₂.integrable one_le_two)]
    simp [X₁, X₂, integral_fun_fst, integral_fun_snd]
  have hY₁ : MemLp Y₁ 2 (μ.prod μ) := hY.comp_fst μ
  have hY₂ : MemLp Y₂ 2 (μ.prod μ) := hY.comp_snd μ
  have hYdiff : (μ.prod μ)[fun p ↦ Y₁ p - Y₂ p] = 0 := by
    rw [integral_sub (hY₁.integrable one_le_two) (hY₂.integrable one_le_two)]
    simp [Y₁, Y₂, integral_fun_fst, integral_fun_snd]
  have hnonneg : 0 ≤ cov[fun p ↦ X₁ p - X₂ p, fun p ↦ Y₁ p - Y₂ p; μ.prod μ] := by
    rw [covariance, hXdiff, hYdiff]
    simpa only [sub_zero] using integral_nonneg (μ := μ.prod μ) (fun p ↦ h p.1 p.2)
  rw [covariance_fun_sub_fun_sub hX₁ hX₂ hY₁ hY₂, hcov₁, hcov₂, hcross₁, hcross₂] at hnonneg
  linarith

/-- **Variance of common random numbers.** Let `f` and `g` be square-integrable real
observations under a probability law $\mu$ and let $n \ge 1$. The mean of $f-g$ on one
sample of $n$ independent draws has variance $(\operatorname{Var} f+\operatorname{Var} g
-2\operatorname{Cov}(f,g))/n$. The difference of the means of $f$ and $g$ on two independent
samples of $n$ draws each has variance $(\operatorname{Var} f+\operatorname{Var} g)/n$.
The draws all have law $\mu$, and the variances and covariance on the right use $\mu$.
The first variance is at most the second exactly when $\operatorname{Cov}(f,g)\ge 0$.

On any probability space, if two real functions of a single linearly ordered input are
both nondecreasing or both nonincreasing, and the resulting observations are square-integrable,
then their covariance is nonnegative. No nonzero-variance assumption is required.

Source: Art B. Owen, *Monte Carlo Theory, Methods and Examples*, chapter 8, §8.6, p. 17,
equations (8.19)–(8.21), using covariance rather than the standardized correlation. -/
public theorem variance_common_random_numbers :
    (∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {f g : Ω → ℝ} {n : ℕ}, MemLp f 2 μ → MemLp g 2 μ → 0 < n →
      let ν := Measure.pi (fun _ : Fin n ↦ μ)
      let mean (h : Ω → ℝ) (x : Fin n → Ω) := (∑ i, h (x i)) / n
      let paired := Var[mean (fun x ↦ f x - g x); ν]
      let separate := Var[fun p ↦ mean f p.1 - mean g p.2; ν.prod ν]
      paired = (Var[f; μ] + Var[g; μ] - 2 * cov[f, g; μ]) / n ∧
        separate = (Var[f; μ] + Var[g; μ]) / n ∧ (paired ≤ separate ↔ 0 ≤ cov[f, g; μ])) ∧
    (∀ {Ω α : Type*} [MeasurableSpace Ω] [LinearOrder α] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {U : Ω → α} {f g : α → ℝ},
      (Monotone f ∧ Monotone g ∨ Antitone f ∧ Antitone g) →
      MemLp (f ∘ U) 2 μ → MemLp (g ∘ U) 2 μ → 0 ≤ cov[f ∘ U, g ∘ U; μ]) := by
  constructor
  · intro Ω _ μ _ f g n hf hg hn
    dsimp only
    let ν := Measure.pi (fun _ : Fin n ↦ μ)
    have hmean {h : Ω → ℝ} (hh : MemLp h 2 μ) :
        MemLp (Stratification.plainMean h n) 2 ν := by
      unfold Stratification.plainMean
      simp_rw [div_eq_mul_inv]
      simpa only [Finset.sum_apply, Function.comp_apply, Function.eval] using
        (memLp_finsetSum' Finset.univ fun i _ ↦
          hh.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ μ) i)).mul_const
          (n : ℝ)⁻¹
    have hpaired : Var[Stratification.plainMean (f - g) n; ν] =
        (Var[f; μ] + Var[g; μ] - 2 * cov[f, g; μ]) / n := by
      rw [Stratification.variance_plainMean (hf.sub hg) hn, variance_sub hf hg]
      ring
    have hsep : Var[fun p ↦ Stratification.plainMean f n p.1 - Stratification.plainMean g n p.2;
        ν.prod ν] = (Var[f; μ] + Var[g; μ]) / n := by
      calc
        _ = Var[Stratification.plainMean f n; ν] + Var[-Stratification.plainMean g n; ν] := by
          simpa only [sub_eq_add_neg, Pi.neg_apply] using
            variance_add_prod (hmean hf) (hmean hg).neg
        _ = _ := by
          rw [variance_neg, Stratification.variance_plainMean hf hn,
            Stratification.variance_plainMean hg hn, add_div]
    refine ⟨hpaired, hsep, ?_⟩
    change Var[Stratification.plainMean (f - g) n; ν] ≤
        Var[fun p ↦ Stratification.plainMean f n p.1 - Stratification.plainMean g n p.2;
          ν.prod ν] ↔ _
    rw [hpaired, hsep, div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hn)]
    constructor <;> intro h <;> linarith
  · intro Ω α _ _ μ _ U f g hm hf hg
    refine covariance_nonneg_of_increments hf hg fun x y ↦ ?_
    rcases le_total (U x) (U y) with hxy | hyx <;> rcases hm with ⟨hmf, hmg⟩ | ⟨hmf, hmg⟩
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hmf hxy)) (sub_nonpos.mpr (hmg hxy))
    · exact mul_nonneg (sub_nonneg.mpr (hmf hxy)) (sub_nonneg.mpr (hmg hxy))
    · exact mul_nonneg (sub_nonneg.mpr (hmf hyx)) (sub_nonneg.mpr (hmg hyx))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hmf hyx)) (sub_nonpos.mpr (hmg hyx))

end MathlibExt.Probability
