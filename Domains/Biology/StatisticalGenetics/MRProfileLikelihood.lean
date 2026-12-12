/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.MendelianRandomization
public import MathlibExt.Probability.Statistics.ErrorsInVariables.GaussianProfile
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Profile-likelihood Mendelian randomization without pleiotropy

In Model 1 of Zhao et al., each pair of estimated associations has true means `(γⱼ, β₀ γⱼ)`.
Assumption 1 gives mutually independent centered Gaussian errors for all exposure and outcome
estimates, with known variances. For positive variances, profiling out each `γⱼ` in the joint
log-likelihood gives a criterion for the common slope. A finite global maximizer solves its
score equation, but a score root need not maximize it.
The results below concern the finite-sample criterion, not consistency or asymptotic normality.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory ErrorsInVariables

namespace MathlibExt.Biology.StatisticalGenetics.MendelianRandomization

/-- For finite real data `x, y`, variance parameters `u, v` and slope `b`, the criterion is
`-½ ∑ (yⱼ-b*xⱼ)²/(uⱼ*b²+vⱼ)`. It is the no-pleiotropy profile log-likelihood up to an additive
constant when the `2p` errors about the means `γⱼ, b*γⱼ` are mutually independent centered
Gaussians with known positive variances `uⱼ, vⱼ` (Assumption 1 and Model 1). An empty sum and
any summand with zero denominator are zero.

Sources:
- Zhao, Wang, Hemani, Bowden & Small, Ann. Statist. 48 (2020), Model 1, (3.2),
https://doi.org/10.1214/19-AOS1866. -/
noncomputable def profileLogLikelihood {ι : Type*} [Fintype ι]
    (x y u v : ι → ℝ) (b : ℝ) : ℝ :=
  ∑ j, profileLogTerm (x j) (y j) (u j) (v j) b

/-- A real `b` is a profile-likelihood estimate for a finite family of real observations
`x, y` and variance parameters `u, v` if it globally maximizes `-½ ∑ (yⱼ-b*xⱼ)²/(uⱼ*b²+vⱼ)`
among real slopes. Division by zero is zero; existence and uniqueness are not assumed.

Sources:
- Zhao, Wang, Hemani, Bowden & Small, Ann. Statist. 48 (2020), §3.1 after (3.2),
https://doi.org/10.1214/19-AOS1866. -/
def IsProfileLikelihoodEstimate {ι : Type*} [Fintype ι]
    (x y u v : ι → ℝ) (b : ℝ) : Prop :=
  IsMaxOn (profileLogLikelihood x y u v) Set.univ b

/-- For a finite family of real observations `x, y`, variance parameters `u, v` and slope `b`,
the no-pleiotropy score is `∑ (yⱼ-b*xⱼ)*(uⱼ*b*yⱼ+vⱼ*xⱼ)/(uⱼ*b²+vⱼ)²`. The empty sum is zero
and a zero denominator contributes zero. This is the one-parameter score, not a score for an
unknown pleiotropic variance.

Sources:
- Zhao, Wang, Hemani, Bowden & Small, Ann. Statist. 48 (2020), Model 1, displayed score
in (3.5), https://doi.org/10.1214/19-AOS1866. -/
noncomputable def profileScore {ι : Type*} [Fintype ι]
    (x y u v : ι → ℝ) (b : ℝ) : ℝ :=
  ∑ j, profileScoreTerm (x j) (y j) (u j) (v j) b

/-- For finite real observations `x, y`, strictly positive exposure and outcome variances
`u, v`, and fixed real common slope `b`, the profile criterion is the attained greatest value
of `-½ ∑ ((xⱼ-gⱼ)²/uⱼ+(yⱼ-b*gⱼ)²/vⱼ)` over all nuisance association vectors `g`. It profiles
the joint Gaussian log-likelihood when the errors in all exposure and outcome estimates are
mutually independent centered Gaussians with these known variances.

Sources:
- Zhao, Wang, Hemani, Bowden & Small, Ann. Statist. 48 (2020), §3.1, (3.1)–(3.2),
https://doi.org/10.1214/19-AOS1866. -/
theorem isGreatest_profileLogLikelihood {ι : Type*} [Fintype ι]
    (x y u v : ι → ℝ) (b : ℝ)
    (hu : ∀ j, 0 < u j) (hv : ∀ j, 0 < v j) :
    IsGreatest (Set.range fun g : ι → ℝ => ∑ j, -(1 / 2 : ℝ) *
      ((x j - g j) ^ 2 / u j + (y j - b * g j) ^ 2 / v j))
      (profileLogLikelihood x y u v b) := by
  have hm (j : ι) := isGreatest_profileLogTerm (x j) (y j) b (hu j) (hv j)
  choose g hg using fun j => (hm j).1
  refine ⟨⟨g, Finset.sum_congr rfl fun j _ => hg j⟩, ?_⟩
  rintro _ ⟨a, rfl⟩
  exact Finset.sum_le_sum fun j _ => (hm j).2 ⟨a j, rfl⟩

/-- For finite real data `x, y, u, v` with every observed exposure `xⱼ ≠ 0` and real slope `b`,
the same profile is `-½ ∑ (yⱼ/xⱼ-b)²/(uⱼ*b²/xⱼ²+vⱼ/xⱼ²)`, in terms of the individual Wald
ratios. A zero combined variance contributes zero on both sides.

Sources:
- Zhao, Wang, Hemani, Bowden & Small, Ann. Statist. 48 (2020), (3.2)–(3.3),
https://doi.org/10.1214/19-AOS1866. -/
theorem profileLogLikelihood_eq_ratio {ι : Type*} [Fintype ι]
    (x y u v : ι → ℝ) (b : ℝ) (hx : ∀ j, x j ≠ 0) :
    profileLogLikelihood x y u v b = -(1 / 2 : ℝ) * ∑ j,
      (ratioEstimate x y j - b) ^ 2 / (u j * b ^ 2 / x j ^ 2 + v j / x j ^ 2) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hr : (ratioEstimate x y j - b) ^ 2 = (y j - b * x j) ^ 2 / x j ^ 2 := by
    unfold ratioEstimate
    field_simp [hx j]
  rw [hr, ← add_div, div_div_div_cancel_right₀ (pow_ne_zero 2 (hx j))]
  rfl

/-- For finite real observations `x, y`, real variance parameters `u, v` and any real slope
`b` where every `uⱼ*b²+vⱼ` is nonzero, the derivative of the profile log-likelihood equals the
explicit one-parameter score.

Sources:
- Zhao, Wang, Hemani, Bowden & Small, Ann. Statist. 48 (2020), (3.2), (3.5); derivative
of the displayed criterion derived here, https://doi.org/10.1214/19-AOS1866. -/
theorem hasDerivAt_profileLogLikelihood {ι : Type*} [Fintype ι]
    (x y u v : ι → ℝ) (b : ℝ)
    (hd : ∀ j, u j * b ^ 2 + v j ≠ 0) :
    HasDerivAt (profileLogLikelihood x y u v) (profileScore x y u v b) b :=
  HasDerivAt.fun_sum fun j _ => hasDerivAt_profileLogTerm (x j) (y j) (u j) (v j) b (hd j)

/-- For a finite family of real observations `x, y` and real variance parameters `u, v`, if
`b` globally maximizes the profile log-likelihood over real slopes and every `uⱼ*b²+vⱼ ≠ 0`
there, then the profile score at `b` is zero. No converse or existence assertion is made.

Sources:
- Zhao, Wang, Hemani, Bowden & Small, Ann. Statist. 48 (2020), §3.2 after (3.5),
https://doi.org/10.1214/19-AOS1866. -/
theorem profileScore_eq_zero_of_isEstimate {ι : Type*} [Fintype ι]
    {x y u v : ι → ℝ} {b : ℝ}
    (hb : IsProfileLikelihoodEstimate x y u v b) (hd : ∀ j, u j * b ^ 2 + v j ≠ 0) :
    profileScore x y u v b = 0 :=
  (IsMaxOn.isLocalMax hb Filter.univ_mem).hasDerivAt_eq_zero
    (hasDerivAt_profileLogLikelihood x y u v b hd)

/-- On a probability space let the finite family of exposure estimates `Xⱼ` and outcome
estimates `Yⱼ` have Gaussian laws with respective means `γⱼ, b*γⱼ` and known nonnegative
variances `uⱼ, vⱼ`. If `Xⱼ` and `Yⱼ` are independent for each instrument, the expected
profile score at `b` is zero. Across-instrument independence is unnecessary for the mean.
The formula also covers zero variances using `a/0 = 0`.

Sources:
- Zhao, Wang, Hemani, Bowden & Small, Ann. Statist. 48 (2020), Model 1, (3.5) and
Appendix B.2; the weaker independence requirement is derived here,
https://doi.org/10.1214/19-AOS1866. -/
theorem integral_profileScore {ι : Type*} [Fintype ι]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : ι → Ω → ℝ} (γ : ι → ℝ) (b : ℝ) (u v : ι → NNReal)
    (hX : ∀ j, HasLaw (X j) (gaussianReal (γ j) (u j)) μ)
    (hY : ∀ j, HasLaw (Y j) (gaussianReal (b * γ j) (v j)) μ)
    (hI : ∀ j, IndepFun (X j) (Y j) μ) :
    ∫ ω, profileScore (fun j => X j ω) (fun j => Y j ω) (fun j => u j) (fun j => v j) b ∂μ =
      0 := by
  have hx (j : ι) : MemLp (X j) 2 μ := (hX j).memLp (memLp_id_gaussianReal' 2 (by norm_num))
  have hy (j : ι) : MemLp (Y j) 2 μ := (hY j).memLp (memLp_id_gaussianReal' 2 (by norm_num))
  unfold profileScore
  rw [integral_finsetSum _ fun j _ => integrable_profileScoreTerm (hx j) (hy j) _ _ _]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hm : μ[Y j] = b * μ[X j] := by
    rw [(hX j).integral_eq, (hY j).integral_eq, integral_id_gaussianReal, integral_id_gaussianReal]
  simpa only [(hX j).variance_eq, (hY j).variance_eq, variance_id_gaussianReal] using
    integral_profileScoreTerm (hx j) (hy j) b hm ((hI j).covariance_eq_zero (hx j) (hy j))

private theorem profileLogLikelihood_zero {ι : Type*} [Fintype ι]
    (x y se : ι → ℝ) (b : ℝ) :
    profileLogLikelihood x y 0 (fun j => se j ^ 2) b = -(1 / 2 : ℝ) * weightedSSR x y se b := by
  simp [profileLogLikelihood, profileLogTerm, weightedSSR, Finset.mul_sum]

private theorem profileScore_zero {ι : Type*} [Fintype ι]
    (x y se : ι → ℝ) (b : ℝ) :
    profileScore x y 0 (fun j => se j ^ 2) b = (∑ j, x j * y j / se j ^ 2) -
      b * ∑ j, ivwWeight x se j := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : se j = 0
  · simp [profileScoreTerm, ivwWeight, h]
  · simp only [profileScoreTerm, Pi.zero_apply, zero_mul, zero_add, ivwWeight]
    field_simp [h]

/-- For finite real exposure and outcome estimates `x, y`, zero exposure variances and strictly
positive outcome standard errors `se`, if some `xⱼ ≠ 0` then a real slope `b` maximizes the
profile log-likelihood if and only if it equals the usual first-order inverse-variance weighted
slope `∑ xⱼ*yⱼ/seⱼ² / ∑ xⱼ²/seⱼ²`. This is an exact boundary identity, not an approximation
to the weak-instrument bias.

Sources:
- Zhao, Wang, Hemani, Bowden & Small, Ann. Statist. 48 (2020), §3.3, (3.10),
https://doi.org/10.1214/19-AOS1866; heteroscedastic IVW form derived here from (3.2). -/
theorem isProfileLikelihoodEstimate_zero_iff {ι : Type*} [Fintype ι]
    (x y se : ι → ℝ) (b : ℝ)
    (hse : ∀ j, 0 < se j) (hx : ∃ j, x j ≠ 0) :
    IsProfileLikelihoodEstimate x y 0 (fun j => se j ^ 2) b ↔ b = ivw x y se := by
  constructor
  · intro hb
    have h := profileScore_eq_zero_of_isEstimate hb
      (fun j => by simpa using (pow_ne_zero 2 (hse j).ne'))
    rw [profileScore_zero] at h
    exact (eq_div_iff (sum_ivwWeight_pos hse hx).ne').2 (sub_eq_zero.mp h).symm
  · rintro rfl
    apply isMaxOn_univ_iff.mpr
    intro c
    rw [profileLogLikelihood_zero, profileLogLikelihood_zero]
    linarith [ivw_le_weightedSSR x y se c]

end MathlibExt.Biology.StatisticalGenetics.MendelianRandomization
