/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import MathlibExt.Probability.TotalVariationDistance
import MathlibExt.InformationTheory.MeasurePinsker

/-!
# Total variation distance as a supremum over bounded test functions

For probability measures `μ` and `ν` on a measurable space, write
`TV(μ, ν) = sup_B |μ(B) - ν(B)|` for the supremum over measurable sets `B`
(`totalVariationDist`). Twice this distance is the largest difference of expectations
`∫ g dμ - ∫ g dν` over measurable test functions `g` with `|g| ≤ 1`.

## Main results

* `integral_sub_integral_le_two_mul_totalVariationDist`: every measurable `g` with `|g| ≤ 1`
  has `∫ g dμ - ∫ g dν ≤ 2 TV(μ, ν)`.
* `integral_sub_integral_eq_two_mul_totalVariationDist`: for a Hahn set `s` of `(μ, ν)` (a
  measurable set on whose subsets `μ ≤ ν`, with `ν ≤ μ` on the subsets of its complement), the
  function equal to `-1` on `s` and to `1` off `s`, written `1 - 2 · 1_s`, attains this bound.
* `isGreatest_integral_sub_integral`: so `2 TV(μ, ν)` is the greatest value of
  `∫ g dμ - ∫ g dν` over these test functions.
* `tsum_singleton_sub_eq_zero_and_two_mul_totalVariationDist_eq_two`: the sum
  `∑ x, |μ{x} - ν{x}|` of the differences of point masses, which is `2 TV(μ, ν)` for discrete
  laws, can miss it for laws without atoms: for the uniform laws on `[0, 1]` and `[1, 2]` it is
  `0`, while `2 TV = 2`.

`2 TV(μ, ν)` is Mathlib's `tvDist μ ν` for probability measures
(`MathlibExt.InformationTheory.MeasurePinsker.tvDist_eq_two_mul_totalVariationDist`).

## References

D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed., American Mathematical
Society, 2017, Proposition 4.5, the same identity for probability distributions on a finite set.
-/

@[expose] public section

open MeasureTheory

namespace MathlibExt.Probability.TotalVariationDistance

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}

-- A measurable function bounded by `C` is integrable for every finite measure.
private lemma integrable_of_abs_le {g : Ω → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ ω, |g ω| ≤ C)
    (ρ : Measure Ω) [IsFiniteMeasure ρ] : Integrable g ρ :=
  Integrable.of_bound hg.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hC ω)

/-- **Expectations of bounded test functions differ by at most twice the total variation.**
Let $\mu$ and $\nu$ be probability measures on a measurable space $\Omega$ and let
$g : \Omega \to \mathbb{R}$ be measurable with $|g(\omega)| \le 1$ for every $\omega$. Then
$$
\int g \, d\mu - \int g \, d\nu \le 2 \sup_B |\mu(B) - \nu(B)|,
$$
the supremum over measurable sets $B \subseteq \Omega$.

Source: D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed., AMS, 2017,
Proposition 4.5, for probability distributions on a finite set; derived here for probability
measures on a measurable space, through a Hahn decomposition. -/
theorem integral_sub_integral_le_two_mul_totalVariationDist [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {g : Ω → ℝ} (hg : Measurable g) (hg1 : ∀ ω, |g ω| ≤ 1) :
    ∫ ω, g ω ∂μ - ∫ ω, g ω ∂ν ≤ 2 * totalVariationDist μ ν := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  have hsm := hs.measurableSet
  rw [MathlibExt.InformationTheory.MeasurePinsker.totalVariationDist_eq_of_isHahnDecomposition hs]
  have hint : ∀ ρ : Measure Ω, [IsFiniteMeasure ρ] → Integrable g ρ :=
    fun ρ _ => integrable_of_abs_le hg hg1 ρ
  -- On `s`, where `μ ≤ ν`, compare the integrals of the nonnegative function `g + 1`.
  have h1 : ∫ ω in s, (g ω + 1) ∂μ ≤ ∫ ω in s, (g ω + 1) ∂ν :=
    integral_mono_measure hs.le_on
      (Filter.Eventually.of_forall fun ω => by
        have := (abs_le.mp (hg1 ω)).1
        simp only [Pi.zero_apply]
        linarith)
      ((hint _).add (integrable_const _))
  -- On `sᶜ`, where `ν ≤ μ`, compare the integrals of the nonnegative function `1 - g`.
  have h2 : ∫ ω in sᶜ, (1 - g ω) ∂ν ≤ ∫ ω in sᶜ, (1 - g ω) ∂μ :=
    integral_mono_measure hs.ge_on_compl
      (Filter.Eventually.of_forall fun ω => by
        have := (abs_le.mp (hg1 ω)).2
        simp only [Pi.zero_apply]
        linarith)
      ((integrable_const _).sub (hint _))
  rw [integral_add (hint _) (integrable_const _), integral_add (hint _) (integrable_const _),
    setIntegral_const, setIntegral_const] at h1
  rw [integral_sub (integrable_const _) (hint _), integral_sub (integrable_const _) (hint _),
    setIntegral_const, setIntegral_const] at h2
  simp only [smul_eq_mul, mul_one] at h1 h2
  have hμ := integral_add_compl hsm (hint μ)
  have hν := integral_add_compl hsm (hint ν)
  have hμc : μ.real sᶜ = 1 - μ.real s := probReal_compl_eq_one_sub hsm
  have hνc : ν.real sᶜ = 1 - ν.real s := probReal_compl_eq_one_sub hsm
  linarith

/-- **A Hahn set gives a test function attaining twice the total variation.** Let $\mu$ and $\nu$
be probability measures on a measurable space $\Omega$ and let $s \subseteq \Omega$ be a Hahn set
of $(\mu, \nu)$: $s$ is measurable, $\mu(B) \le \nu(B)$ for measurable $B \subseteq s$ and
$\nu(B) \le \mu(B)$ for measurable $B \subseteq \Omega \setminus s$. The test function
$g = 1 - 2 \cdot \mathbf{1}_s$, equal to $-1$ on $s$ and to $1$ off $s$, satisfies
$$
\int g \, d\mu - \int g \, d\nu = 2 \sup_B |\mu(B) - \nu(B)|,
$$
the supremum over measurable sets $B \subseteq \Omega$.

Source: D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed., AMS, 2017,
Proposition 4.5, for probability distributions on a finite set; derived here for probability
measures on a measurable space. -/
theorem integral_sub_integral_eq_two_mul_totalVariationDist [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {s : Set Ω} (hs : IsHahnDecomposition μ ν s) :
    ∫ ω, (1 - 2 * s.indicator 1 ω) ∂μ - ∫ ω, (1 - 2 * s.indicator 1 ω) ∂ν =
      2 * totalVariationDist μ ν := by
  have hsm := hs.measurableSet
  rw [MathlibExt.InformationTheory.MeasurePinsker.totalVariationDist_eq_of_isHahnDecomposition hs]
  have hind : ∀ ρ : Measure Ω, [IsProbabilityMeasure ρ] →
      ∫ ω, (1 - 2 * s.indicator 1 ω) ∂ρ = 1 - 2 * ρ.real s := by
    intro ρ _
    have hi : Integrable (s.indicator (1 : Ω → ℝ)) ρ :=
      (integrable_const (1 : ℝ)).indicator hsm
    rw [integral_sub (integrable_const _) (hi.const_mul 2), integral_const_mul,
      integral_indicator_one hsm]
    simp
  rw [hind μ, hind ν]
  ring

/-- **Twice the total variation is the largest difference of bounded expectations.** Let $\mu$
and $\nu$ be probability measures on a measurable space $\Omega$. Among the differences
$\int g \, d\mu - \int g \, d\nu$ over measurable functions $g : \Omega \to \mathbb{R}$ with
$|g(\omega)| \le 1$ for every $\omega$, the greatest is
$$
2 \sup_B |\mu(B) - \nu(B)|,
$$
the supremum over measurable sets $B \subseteq \Omega$: every such difference is at most this
value, and some such $g$ attains it.

Source: D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed., AMS, 2017,
Proposition 4.5, for probability distributions on a finite set; derived here for probability
measures on a measurable space. -/
theorem isGreatest_integral_sub_integral [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsGreatest {d | ∃ g : Ω → ℝ, Measurable g ∧ (∀ ω, |g ω| ≤ 1) ∧
      d = ∫ ω, g ω ∂μ - ∫ ω, g ω ∂ν} (2 * totalVariationDist μ ν) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
    refine ⟨fun ω => 1 - 2 * s.indicator 1 ω, ?_, fun ω => ?_,
      (integral_sub_integral_eq_two_mul_totalVariationDist hs).symm⟩
    · exact measurable_const.sub
        (measurable_const.mul (measurable_const.indicator hs.measurableSet))
    · by_cases hω : ω ∈ s <;> norm_num [hω]
  · rintro d ⟨g, hg, hg1, rfl⟩
    exact integral_sub_integral_le_two_mul_totalVariationDist hg hg1

/-- **Point masses miss the total variation between two uniform laws on the real line.** For the
uniform laws $\mu$ on $[0, 1]$ and $\nu$ on $[1, 2]$, Lebesgue measure restricted to these
intervals, every point of $\mathbb{R}$ has mass $0$ under both, so
$$
\sum_{x \in \mathbb{R}} |\mu(\{x\}) - \nu(\{x\})| = 0,
$$
while $2 \sup_B |\mu(B) - \nu(B)| = 2$, the supremum over measurable sets $B \subseteq \mathbb{R}$.

Source: derived here; W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford,
*Model-based RL in Contextual Decision Processes: PAC bounds and Exponential Improvements over
Model-free Approaches*, COLT 2019, PMLR 99:2898–2933; arXiv:1811.08540v3, footnote 7, writes the
total variation of discrete laws as the sum of the differences of point masses. -/
theorem tsum_singleton_sub_eq_zero_and_two_mul_totalVariationDist_eq_two :
    (∑' x : ℝ, |(volume.restrict (Set.Icc (0 : ℝ) 1)).real {x} -
        (volume.restrict (Set.Icc (1 : ℝ) 2)).real {x}|) = 0 ∧
      2 * totalVariationDist (volume.restrict (Set.Icc (0 : ℝ) 1))
        (volume.restrict (Set.Icc (1 : ℝ) 2)) = 2 := by
  refine ⟨by simp [Measure.real], ?_⟩
  -- The set `[0, 1]` has probability `1` under `μ` and `0` under `ν`, and the distance is at most
  -- `1`.
  have h1 : (volume.restrict (Set.Icc (0 : ℝ) 1)).real (Set.Icc 0 1) = 1 := by
    simp [Measure.real, Measure.restrict_apply measurableSet_Icc, Real.volume_Icc]
  have h2 : (volume.restrict (Set.Icc (1 : ℝ) 2)).real (Set.Icc 0 1) = 0 := by
    rw [Measure.real, Measure.restrict_apply measurableSet_Icc]
    have hinter : Set.Icc (0 : ℝ) 1 ∩ Set.Icc 1 2 = {1} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨_, h⟩, ⟨h', _⟩⟩
        linarith
      · rintro rfl
        norm_num
    simp [hinter]
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by simp [Measure.restrict_apply MeasurableSet.univ, Real.volume_Icc]⟩
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (1 : ℝ) 2)) :=
    ⟨by
      simp [Measure.restrict_apply MeasurableSet.univ, Real.volume_Icc]
      norm_num⟩
  have hle := totalVariationDist_le_one (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
    (ν := volume.restrict (Set.Icc (1 : ℝ) 2))
  have hge := MathlibExt.InformationTheory.MeasurePinsker.abs_sub_le_totalVariationDist
    (μ := volume.restrict (Set.Icc (0 : ℝ) 1)) (ν := volume.restrict (Set.Icc (1 : ℝ) 2))
    (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
  rw [h1, h2] at hge
  norm_num at hge
  linarith

end MathlibExt.Probability.TotalVariationDistance
