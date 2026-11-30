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
# Variance comparison for common random numbers

For two square-integrable real observations under a probability law `μ`, each sample consists
of `n` independent draws of law `μ`, with `n > 0`. The paired estimator uses one sample for both
observations; the separate estimator uses two independent samples, one per observation.
The paired estimator has no larger variance exactly when the observations have nonnegative
covariance.
For square-integrable observations of a shared linearly ordered input, monotonicity in the
same direction guarantees nonnegative covariance, independently of any sample size.

## References

* Art B. Owen, *Monte Carlo Theory, Methods and Examples*, chapter 8, “Variance reduction”,
  §8.6, p. 17, equations (8.19)–(8.21) and the variance comparison.
  https://artowen.su.domains/mc/Ch-var-basic.pdf
* The proofs are extracted from `MathlibExt.Probability.CommonRandomNumbers`;
  `MathlibExt.Probability.Stratification.variance_plainMean` supplies the i.i.d. mean variance.
-/

open MeasureTheory ProbabilityTheory

namespace MathlibExt.Probability

private lemma covariance_nonneg_of_increments {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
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

/-- **Variance comparison for paired and independent sample means.** Let `f` and `g` be
square-integrable real observations under a probability law `μ`, and let `n > 0`. Each sample
consists of `n` independent draws of law `μ`. The paired estimator uses one sample for both
observations and averages `f - g`; its variance is `(Var[f; μ] + Var[g; μ] - 2 * cov[f, g; μ]) / n`.
The separate estimator takes the difference of the means from two independent samples, one per
observation; its variance is `(Var[f; μ] + Var[g; μ]) / n`.
The paired variance is at most the separate variance exactly when the covariance is nonnegative. -/
public theorem variance_common_random_numbers_comparison {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f g : Ω → ℝ} {n : ℕ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hn : 0 < n) :
    let ν := Measure.pi (fun _ : Fin n ↦ μ)
    let mean (h : Ω → ℝ) (x : Fin n → Ω) := (∑ i, h (x i)) / n
    let paired := Var[mean (fun x ↦ f x - g x); ν]
    let separate := Var[fun p ↦ mean f p.1 - mean g p.2; ν.prod ν]
    paired = (Var[f; μ] + Var[g; μ] - 2 * cov[f, g; μ]) / n ∧
      separate = (Var[f; μ] + Var[g; μ]) / n ∧ (paired ≤ separate ↔ 0 ≤ cov[f, g; μ]) := by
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

/-- **Nonnegative covariance for observations monotone in the same direction.** Under a
probability law `μ`, suppose `f` and `g` are real functions of one linearly ordered input `U`
and both are nondecreasing or both are nonincreasing. If `f ∘ U` and `g ∘ U` are
square-integrable, their covariance under `μ` is nonnegative. -/
public theorem covariance_nonneg_of_same_monotonicity {Ω α : Type*} [MeasurableSpace Ω]
    [LinearOrder α] {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Ω → α} {f g : α → ℝ}
    (hm : Monotone f ∧ Monotone g ∨ Antitone f ∧ Antitone g)
    (hf : MemLp (f ∘ U) 2 μ) (hg : MemLp (g ∘ U) 2 μ) : 0 ≤ cov[f ∘ U, g ∘ U; μ] := by
  refine covariance_nonneg_of_increments hf hg fun x y ↦ ?_
  rcases le_total (U x) (U y) with hxy | hyx <;> rcases hm with ⟨hmf, hmg⟩ | ⟨hmf, hmg⟩
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hmf hxy)) (sub_nonpos.mpr (hmg hxy))
  · exact mul_nonneg (sub_nonneg.mpr (hmf hxy)) (sub_nonneg.mpr (hmg hxy))
  · exact mul_nonneg (sub_nonneg.mpr (hmf hyx)) (sub_nonneg.mpr (hmg hyx))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hmf hyx)) (sub_nonpos.mpr (hmg hyx))

end MathlibExt.Probability
