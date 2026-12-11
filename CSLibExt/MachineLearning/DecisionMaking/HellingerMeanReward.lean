/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.DecisionMaking.StructuredObservations
public import MathlibExt.Probability.HellingerDistance
public import MathlibExt.Probability.TotalVariationTestFunctions

/-!
# Hellinger distance controls differences of mean rewards

In decision making with structured observations, a model assigns each decision a law on pairs of a
real reward and an observation. When the reward lies in `[0, 1]` under the laws of two models at a
decision, their mean rewards differ by at most the total variation distance between the two laws,
and the total variation distance is at most `√2` times the Hellinger distance, the unnormalized
Hellinger distance `D_H`.

## Main results

* `abs_meanReward_sub_le_totalVariationDist_and_le`: for two models whose rewards lie in `[0, 1]`
  almost surely at a decision, the mean rewards differ by at most the total variation distance
  between their laws, which is at most `√2` times the Hellinger distance.

The other declaration is a private lemma.

## Implementation notes

The squared Hellinger distance `D²_H(P, Q) = ∫ (√(dP/dν) - √(dQ/dν))² dν` of the source is
`2 * hellingerDist P Q ^ 2`, as `hellingerDist` carries the factor `1/2`, so `D_H = √2 d_Hell`.

The first inequality compares the integrals of the clamped reward `max 0 (min r 1)`, which takes
values in `[0, 1]` everywhere and agrees with the reward almost surely, through the bound on
integrals of test functions with values in `[-1, 1]`
(`integral_sub_integral_le_two_mul_totalVariationDist`). The second is
`totalVariationDist_div_sqrt_two_le_hellingerDist`.

## References

* D. J. Foster and A. Rakhlin, *Foundations of reinforcement learning and interactive decision
  making*, lecture notes, arXiv:2312.16730v2: Section 7.2, Lemma 7.1 and Eq. (7.9).
* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer (2009), Section 2.4 (not
  read).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.HellingerDistance MathlibExt.Probability.TotalVariationDistance

namespace Cslib.MachineLearning.DecisionMaking

variable {D O : Type*} [MeasurableSpace D] [MeasurableSpace O]

-- For probability measures under which a measurable function lies in `[0, 1]` almost surely, the
-- integrals of the function differ by at most the total variation distance.
private theorem abs_integral_sub_le_totalVariationDist {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : Ω → ℝ}
    (hf : Measurable f) (hμ : ∀ᵐ ω ∂μ, f ω ∈ Set.Icc (0 : ℝ) 1)
    (hν : ∀ᵐ ω ∂ν, f ω ∈ Set.Icc (0 : ℝ) 1) :
    |∫ ω, f ω ∂μ - ∫ ω, f ω ∂ν| ≤ totalVariationDist μ ν := by
  set g : Ω → ℝ := fun ω => 2 * max 0 (min (f ω) 1) - 1 with hg
  have hgm : Measurable g :=
    (measurable_const.mul (measurable_const.max (hf.min measurable_const))).sub measurable_const
  have hg1 : ∀ ω, |g ω| ≤ 1 := fun ω => by
    have h1 : 0 ≤ max 0 (min (f ω) 1) := le_max_left _ _
    have h2 : max 0 (min (f ω) 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
    rw [abs_le]
    constructor <;> simp only [hg] <;> linarith
  -- Under a measure for which `f` lies in `[0, 1]`, the integral of `g` is `2 ∫ f - 1`.
  have hint : ∀ ρ : Measure Ω, [IsProbabilityMeasure ρ] → (∀ᵐ ω ∂ρ, f ω ∈ Set.Icc (0 : ℝ) 1) →
      ∫ ω, g ω ∂ρ = 2 * ∫ ω, f ω ∂ρ - 1 := by
    intro ρ _ hρ
    have hfi : Integrable f ρ := Integrable.of_mem_Icc 0 1 hf.aemeasurable hρ
    have hae : g =ᵐ[ρ] fun ω => 2 * f ω - 1 := by
      filter_upwards [hρ] with ω hω
      simp only [hg, min_eq_left hω.2, max_eq_right hω.1]
    rw [integral_congr_ae hae, integral_sub ((hfi.const_mul 2)) (integrable_const _),
      integral_const_mul, integral_const]
    simp
  have h1 := integral_sub_integral_le_two_mul_totalVariationDist (μ := μ) (ν := ν) hgm hg1
  have h2 := integral_sub_integral_le_two_mul_totalVariationDist (μ := ν) (ν := μ) hgm hg1
  rw [hint μ hμ, hint ν hν] at h1
  rw [hint μ hμ, hint ν hν, totalVariationDist_comm] at h2
  rw [abs_le]
  constructor <;> linarith

/-- **Hellinger distance controls differences of mean rewards.** In decision making with structured
observations, let $M$ and $M'$ be models and $\pi$ a decision such that the reward lies in $[0, 1]$
almost surely under the laws $P = M(\pi)$ and $Q = M'(\pi)$ of the reward–observation pairs. Then
the mean rewards satisfy $|f^M(\pi) - f^{M'}(\pi)| \le d_{\mathrm{TV}}(P, Q)$, and
$d_{\mathrm{TV}}(P, Q) \le D_H(P, Q)$.

Here a model $M$ assigns each decision $\pi$ a probability law $M(\pi)$ on pairs $(r, o)$ of a real
reward $r$ and an observation $o$; the mean reward $f^M(\pi)$ is the mean of $r$ under $P$, and
$f^{M'}(\pi)$ the mean of $r$ under $Q$; $d_{\mathrm{TV}}(P, Q)$ is the total variation distance,
the supremum of $|P(B) - Q(B)|$ over the measurable sets $B$; and
$D_H(P, Q) = \sqrt 2\, d_{\mathrm{Hell}}(P, Q)$ is the unnormalized Hellinger distance, with
$d_{\mathrm{Hell}}$ the Hellinger distance and
$D_H^2(P, Q) = \int (\sqrt{dP/d\nu} - \sqrt{dQ/d\nu})^2 \, d\nu$ for $\nu = P + Q$.

Source: derived here, from Lemma 7.1 and Eq. (7.9) of D. J. Foster and A. Rakhlin, "Foundations of
reinforcement learning and interactive decision making", lecture notes, arXiv:2312.16730v2,
Section 7.2, which state $d_{\mathrm{TV}}(P, Q)^2 \le D_H^2(P, Q)$ for all probability laws $P$ and
$Q$, and $d_{\mathrm{TV}}(P, Q)$ as the supremum of $|\int g \, dP - \int g \, dQ|$ over the
functions $g$ with values in $[0, 1]$.

Source: A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer (2009), Section 2.4
(not read), which the page cites for the same inequalities. -/
theorem abs_meanReward_sub_le_totalVariationDist_and_le {M M' : Model D O} {π : D}
    (hM : ∀ᵐ x ∂M.kernel π, x.1 ∈ Set.Icc (0 : ℝ) 1)
    (hM' : ∀ᵐ x ∂M'.kernel π, x.1 ∈ Set.Icc (0 : ℝ) 1) :
    |M.meanReward π - M'.meanReward π| ≤ totalVariationDist (M.kernel π) (M'.kernel π) ∧
      totalVariationDist (M.kernel π) (M'.kernel π) ≤
        √2 * hellingerDist (M.kernel π) (M'.kernel π) := by
  refine ⟨abs_integral_sub_le_totalVariationDist measurable_fst hM hM', ?_⟩
  have h := totalVariationDist_div_sqrt_two_le_hellingerDist (M.kernel π) (M'.kernel π)
  rw [div_le_iff₀ (Real.sqrt_pos.mpr two_pos)] at h
  linarith

end Cslib.MachineLearning.DecisionMaking
