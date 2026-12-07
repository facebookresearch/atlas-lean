/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import MathlibExt.Probability.ProportionalStratification
import MathlibExt.Probability.CorrelationInequalities.ContinuousFKG

/-!
# Variance of antithetic sampling

For `m > 0` independent pairs of equally distributed real observations, with the first
observation square-integrable under the draw law, compare the mean of their pair averages
with the mean of `2 * m` independent unpaired observations. The sign of the within-pair
covariance determines the comparison, including for a monotone function of a uniform draw
on `[0, 1]` paired with its reflection. The variance formulas do not require the pair to
come from a reflection.

## References

* Art B. Owen, *Monte Carlo Theory, Methods and Examples*, chapter 8, “Variance reduction”,
  §8.2, pp. 6–7, equations (8.2)–(8.3) and the following discussion of monotonicity.
* `StatMech.Probability.chebyshev_correlation_prob` supplies Chebyshev's integral inequality
  for the reflected uniform example.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MathlibExt.Probability

private lemma abs_IccExtend_le {f : unitInterval → ℝ} (hf : Monotone f) (x : ℝ) :
    |Set.IccExtend zero_le_one f x| ≤ max |f 0| |f 1| := by
  let u := Set.projIcc (0 : ℝ) 1 zero_le_one x
  change |f u| ≤ max |f 0| |f 1|
  exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans
    ((neg_abs_le _).trans (hf unitInterval.nonneg')),
    (hf unitInterval.le_one').trans ((le_abs_self _).trans (le_max_right _ _))⟩

private lemma covariance_reflection_nonpos {f : unitInterval → ℝ} (hf : Monotone f) :
    cov[f, f ∘ unitInterval.symm; volume] ≤ 0 := by
  let ν := (volume : Measure ℝ).restrict (Set.Icc 0 1)
  have hcoe : MeasurePreserving Subtype.val (volume : Measure unitInterval) ν :=
    unitInterval.measurePreserving_coe
  let : IsProbabilityMeasure ν := ⟨by simp [ν, Real.volume_Icc]⟩
  let g : unitInterval → ℝ := fun u ↦ -f (unitInterval.symm u)
  have hg : Monotone g := fun _ _ huv ↦ neg_le_neg (hf (unitInterval.strictAnti_symm.antitone huv))
  let F := Set.IccExtend zero_le_one f
  let G := Set.IccExtend zero_le_one g
  have hF := hf.IccExtend (h := (zero_le_one : (0 : ℝ) ≤ 1))
  have hG := hg.IccExtend (h := (zero_le_one : (0 : ℝ) ≤ 1))
  have hFp : MemLp F 2 ν := .of_bound hF.measurable.aestronglyMeasurable _
    (.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using abs_IccExtend_le hf x)
  have hGp : MemLp G 2 ν := .of_bound hG.measurable.aestronglyMeasurable _
    (.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using abs_IccExtend_le hg x)
  have hcov : 0 ≤ cov[F, G; ν] := by
    rw [covariance_eq_sub hFp hGp, sub_nonneg]
    exact StatMech.Probability.chebyshev_correlation_prob ν hF.measurable hG.measurable
      (abs_IccExtend_le hf) (abs_IccExtend_le hg) hF hG
  have hmap := covariance_map
    (μ := (volume : Measure unitInterval)) (Z := (Subtype.val : unitInterval → ℝ))
    hF.measurable.aestronglyMeasurable hG.measurable.aestronglyMeasurable
    hcoe.measurable.aemeasurable
  rw [hcoe.map_eq] at hmap
  have hcompF : F ∘ (Subtype.val : unitInterval → ℝ) = f :=
    funext (Set.IccExtend_val zero_le_one f)
  have hcompG : G ∘ (Subtype.val : unitInterval → ℝ) = g :=
    funext (Set.IccExtend_val zero_le_one g)
  rw [hcompF, hcompG] at hmap
  rw [hmap, show g = fun u ↦ -(f ∘ unitInterval.symm) u from rfl,
    covariance_fun_neg_right, neg_nonneg] at hcov
  exact hcov

/-- **Variance of antithetic sampling.** Let `X` and `Y` be identically distributed real
observations on a probability space with law `μ`, with `X` square-integrable, and let `m > 0`
be a natural number. Put `n = 2 * m`, `s = Var[X; μ]` and `c = cov[X, Y; μ]`.
The mean of `m` independent copies of `(X + Y) / 2`, under the product of `m` copies of `μ`,
has variance `(s + c) / n`. The mean of `n` independent copies of `X`, under the product of
`n` copies of `μ`, has variance `s / n`. The paired variance is at most the unpaired one
if and only if `c ≤ 0`. If `s > 0`, the paired variance is `s * (1 + ρ) / n`, with the
same comparison equivalent to `ρ ≤ 0`, where `ρ = c / s` is the Pearson correlation
(the two variances are equal). If `s = 0`, both estimator variances are zero and the
correlation is not used.

For a real function `f` on `[0, 1]` that is nondecreasing or nonincreasing, the covariance
of `f(U)` and `f(1 - U)` is nonpositive under the uniform probability law on `[0, 1]`.

Source: Art B. Owen, *Monte Carlo Theory, Methods and Examples*, chapter 8, §8.2,
pp. 6–7, equations (8.2)–(8.3) and the monotonicity discussion on p. 7. -/
public theorem variance_antithetic_sampling :
    (∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {X Y : Ω → ℝ} {m : ℕ}, MemLp X 2 μ → IdentDistrib X Y μ μ → 0 < m →
      let n := 2 * m
      let s := Var[X; μ]
      let c := cov[X, Y; μ]
      let paired := Var[Stratification.plainMean (fun ω ↦ (X ω + Y ω) / 2) m;
        Measure.pi (fun _ : Fin m ↦ μ)]
      let unpaired := Var[Stratification.plainMean X n; Measure.pi (fun _ : Fin n ↦ μ)]
      paired = (s + c) / n ∧ unpaired = s / n ∧ (paired ≤ unpaired ↔ c ≤ 0) ∧
        (0 < s → let ρ := c / s; paired = s * (1 + ρ) / n ∧ (paired ≤ unpaired ↔ ρ ≤ 0)) ∧
        (s = 0 → paired = 0 ∧ unpaired = 0)) ∧
    (∀ {f : unitInterval → ℝ}, Monotone f ∨ Antitone f →
      cov[f, f ∘ unitInterval.symm; volume] ≤ 0) := by
  constructor
  · intro Ω _ μ _ X Y m hX hXY hm
    dsimp only
    have hY := hXY.memLp_snd hX
    have hpair : MemLp (fun ω ↦ (X ω + Y ω) / 2) 2 μ := by
      simpa only [div_eq_mul_inv, Pi.add_apply] using (hX.add hY).mul_const (2⁻¹ : ℝ)
    have hv : Var[fun ω ↦ (X ω + Y ω) / 2; μ] = (Var[X; μ] + cov[X, Y; μ]) / 2 := by
      simp_rw [div_eq_mul_inv]
      rw [variance_mul_const, variance_fun_add hX hY, ← hXY.variance_eq]
      ring
    rw [Stratification.variance_plainMean hpair hm, hv,
      Stratification.variance_plainMean hX (Nat.mul_pos (by decide) hm), Nat.cast_mul, Nat.cast_two,
      div_div]
    have hn : 0 < (2 : ℝ) * m := by positivity
    have hcmp : (Var[X; μ] + cov[X, Y; μ]) / (2 * m) ≤ Var[X; μ] / (2 * m) ↔
        cov[X, Y; μ] ≤ 0 := by rw [div_le_div_iff_of_pos_right hn, add_le_iff_nonpos_right]
    refine ⟨rfl, rfl, hcmp, ?_, ?_⟩
    · intro hs
      refine ⟨?_, hcmp.trans ?_⟩
      · congr 1
        field_simp
      · rw [div_le_iff₀ hs, zero_mul]
    · intro hs
      have hc : cov[X, Y; μ] = 0 := by
        rw [covariance]
        calc
          _ = ∫ _ : Ω, (0 : ℝ) ∂μ := by
            apply integral_congr_ae
            filter_upwards [ae_eq_integral_of_variance_eq_zero hX hs] with ω hω
            simp [hω]
          _ = 0 := integral_zero _ _
      simp [hs, hc]
  · intro f hf
    rcases hf with hf | hf
    · exact covariance_reflection_nonpos hf
    · have h := covariance_reflection_nonpos (f := fun u ↦ -f u) hf.neg
      change cov[fun u ↦ -f u, fun u ↦ -(f ∘ unitInterval.symm) u; volume] ≤ 0 at h
      rwa [covariance_fun_neg_left, covariance_fun_neg_right, neg_neg] at h

end MathlibExt.Probability
