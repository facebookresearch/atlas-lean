/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.Superspreading
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import MathlibExt.MeasureTheory.Integral.IntervalIntegral.NatFloor
import MathlibExt.Probability.Distributions.NegativeBinomialSplitting

/-!
# Size-biased negative-binomial offspring and the 80% transmission share

Let the number of secondary cases caused by an infected individual be negative binomial with mean
`R > 0` and dispersion `k > 0`, with probabilities `NB(x; k, q) = nbPmf R k x` for
`q = k / (k + R)`. The negative-binomial law with dispersion `k + 1` and the same `q` has mean
`(k + 1) R / k`, and size biasing turns the first law into it shifted by one:
`(x / R) NB(x; k, q) = NB(x - 1; k + 1, q)` for every integer `x ≥ 1`.

Endo et al. (2020) define the proportion `p₈₀` of infected individuals responsible for 80% of all
secondary transmissions through the piecewise-constant interpolation `x ↦ NB(⌊x⌋; k, q)` of the
offspring law: `1 - p₈₀ = ∫₀^X NB(⌊x⌋; k, q) dx`, where `X` solves
`1 - 0.8 = (1 / R) ∫₀^X ⌊x⌋ NB(⌊x⌋; k, q) dx`. By the size-biasing identity the right-hand side is
`∫₀^{X - 1} NB(⌊x⌋; k + 1, q) dx`, and this equation has exactly one solution `X > 1`.

## Main definitions

* `proportionResponsible80 R k`: the proportion `p₈₀`.

## Main results

* `sizeBiased_nbPmf_and_transmissionShare`: the size-biasing identity, the size-biased offspring law
  as the law of `1 + Y'` with `Y' ~ NB(·; k + 1, q)`, the rearrangement of the integral, the
  existence and uniqueness of `X > 1`, and the formula for `p₈₀`.

## Implementation notes

The size-biasing identity is `ProbabilityTheory.succ_mul_negBinomialPMF_succ` in the
success-probability parametrization. The rearrangement is
`intervalIntegral.integral_comp_natFloor_eq_integral_sub_one` applied to `x ↦ x NB(x; k, q) / R`,
and the unique `X` comes from `existsUnique_pos_integral_comp_natFloor_eq` applied to the masses of
`NB(·; k + 1, q)`, which are positive and sum to `1`.

## References

* A. Endo, Centre for the Mathematical Modelling of Infectious Diseases COVID-19 Working Group,
  S. Abbott, A. J. Kucharski and S. Funk, *Estimating the overdispersion in COVID-19 transmission
  using outbreak sizes outside China*, Wellcome Open Research 5 (2020) 67, version 3,
  <https://doi.org/10.12688/wellcomeopenres.15842.3>, Methods, "Proportion responsible for 80% of
  secondary transmissions".
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open MathlibExt.Biology.Epidemiology.Superspreading

namespace Domains.Biology.Epidemiology.SizeBiasedNegativeBinomial

private lemma nbPmf_eq_negBinomialPMF {R k : ℝ} (hk : 0 < k) (hR : 0 ≤ R) (n : ℕ) :
    nbPmf R k n = negBinomialPMF k (k / (k + R)) n := by
  rw [nbPmf_eq_negBinomialReal, negBinomialReal_eq_negBinomialPMF hk hR]

private lemma succ_div_mul_nbPmf_succ {R k : ℝ} (hk : 0 < k) (hR : 0 < R) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) / R * nbPmf R k (n + 1) = nbPmf ((k + 1) * R / k) (k + 1) n := by
  have hR' : 0 ≤ (k + 1) * R / k := by positivity
  have hq : (k + 1) / ((k + 1) + (k + 1) * R / k) = k / (k + R) := by
    field_simp
  rw [nbPmf_eq_negBinomialPMF hk hR.le, nbPmf_eq_negBinomialPMF (by linarith) hR', hq]
  have h := succ_mul_negBinomialPMF_succ k (p := k / (k + R)) (by positivity) n
  have hm : k * (1 - k / (k + R)) / (k / (k + R)) = R := by
    field_simp
    ring
  rw [hm] at h
  push_cast
  rw [div_mul_eq_mul_div, h, mul_div_cancel_left₀ _ hR.ne']

private lemma withDensity_nbOffspring {R k : ℝ} (hk : 0 < k) (hR : 0 < R) :
    (nbOffspring R k).withDensity (fun n => ENNReal.ofReal (n / R)) =
      (nbOffspring ((k + 1) * R / k) (k + 1)).map (· + 1) := by
  refine Measure.ext_of_singleton fun n => ?_
  rw [withDensity_apply _ (measurableSet_singleton n), lintegral_singleton,
    Measure.map_apply measurable_from_nat (measurableSet_singleton n)]
  simp only [nbOffspring, negBinomialMeasure_singleton, ← nbPmf_eq_negBinomialReal]
  rcases n with _ | n
  · have : ((· + 1) ⁻¹' ({0} : Set ℕ)) = ∅ := by
      ext m
      simp
    simp [this]
  · have : ((· + 1) ⁻¹' ({n + 1} : Set ℕ)) = {n} := by
      ext m
      simp
    rw [this, negBinomialMeasure_singleton, ← nbPmf_eq_negBinomialReal,
      ← ENNReal.ofReal_mul (by positivity), ← succ_div_mul_nbPmf_succ hk hR n]

/-- **Proportion of infected individuals responsible for 80% of transmission.** For a
negative-binomial offspring law with mean `R` and dispersion `k`, with `q = k / (k + R)` and
`NB(x; k, q) = nbPmf R k x`, `p₈₀` is given by `1 - p₈₀ = ∫₀^X NB(⌊x⌋; k, q) dx`, where `X` is the
infimum of the solutions `X > 1` of `1 - 0.8 = (1 / R) ∫₀^X ⌊x⌋ NB(⌊x⌋; k, q) dx`, read as `0` when
there is none. Meaningful for `R > 0` and `k > 0`, where this is the proportion of Endo et al.; at
`R = 0` the factor `1 / R` is read as `0`, so the equation has no solution and the formula gives
`p₈₀ = 1`.

The source's version: Endo et al. define `p₈₀` by the same formula, with `X` satisfying the same
equation.

Source: A. Endo, Centre for the Mathematical Modelling of Infectious Diseases COVID-19 Working
Group, S. Abbott, A. J. Kucharski and S. Funk, "Estimating the overdispersion in COVID-19
transmission using outbreak sizes outside China", Wellcome Open Research 5 (2020) 67, version 3
(the version read), Methods, "Proportion responsible for 80% of secondary transmissions". -/
noncomputable def proportionResponsible80 (R k : ℝ) : ℝ :=
  1 - ∫ x in (0 : ℝ)..sInf {X : ℝ | 1 < X ∧
    (1 - 0.8 : ℝ) = 1 / R * ∫ x in (0 : ℝ)..X, (⌊x⌋₊ : ℝ) * nbPmf R k ⌊x⌋₊}, nbPmf R k ⌊x⌋₊

/-- **Size-biased negative-binomial identity and the 80% transmission share.** Let `R > 0`,
`k > 0` and `q = k / (k + R)`, let `NB(x; k, q) = nbPmf R k x` be the negative-binomial probability
of `x` offspring with mean `R` and dispersion `k`, and let
`NB(x; k + 1, q) = nbPmf ((k + 1) R / k) (k + 1) x` be the one with mean `(k + 1) R / k` and
dispersion `k + 1`. Then:

1. `(x / R) NB(x; k, q) = NB(x - 1; k + 1, q)` for every integer `x ≥ 1`;
2. the size-biased offspring law, with mass `(x / R) NB(x; k, q)` at `x`, is the law of `1 + Y'`
   with `Y'` distributed as `NB(·; k + 1, q)`;
3. `(1 / R) ∫₀^X ⌊x⌋ NB(⌊x⌋; k, q) dx = ∫₀^{X - 1} NB(⌊x⌋; k + 1, q) dx` for every `X ≥ 1`;
4. exactly one `X > 1` solves `1 - 0.8 = (1 / R) ∫₀^X ⌊x⌋ NB(⌊x⌋; k, q) dx`;
5. for that `X`, the proportion `p₈₀ = proportionResponsible80 R k` satisfies
   `1 - p₈₀ = ∫₀^X NB(⌊x⌋; k, q) dx`.

The source's version: Endo et al. define `p₈₀` by `1 - p₈₀ = ∫₀^X NB(⌊x⌋; k, k / (R₀ + k)) dx`,
where `X` satisfies `1 - 0.8 = (1 / R₀) ∫₀^X ⌊x⌋ NB(⌊x⌋; k, k / (R₀ + k)) dx`, and give the
rearrangement of part 3 for that `X`; they state neither the identities of parts 1 and 2 nor that
such an `X` exists or is unique.

Source: A. Endo, Centre for the Mathematical Modelling of Infectious Diseases COVID-19 Working
Group, S. Abbott, A. J. Kucharski and S. Funk, "Estimating the overdispersion in COVID-19
transmission using outbreak sizes outside China", Wellcome Open Research 5 (2020) 67, version 3
(the version read), Methods, "Proportion responsible for 80% of secondary transmissions"; parts 1,
2 and 4 are derived here. -/
theorem sizeBiased_nbPmf_and_transmissionShare {R k : ℝ} (hR : 0 < R) (hk : 0 < k) :
    (∀ x : ℕ, 1 ≤ x → (x : ℝ) / R * nbPmf R k x = nbPmf ((k + 1) * R / k) (k + 1) (x - 1)) ∧
    (nbOffspring R k).withDensity (fun n => ENNReal.ofReal (n / R)) =
      (nbOffspring ((k + 1) * R / k) (k + 1)).map (· + 1) ∧
    (∀ X : ℝ, 1 ≤ X → 1 / R * ∫ x in (0 : ℝ)..X, (⌊x⌋₊ : ℝ) * nbPmf R k ⌊x⌋₊ =
      ∫ x in (0 : ℝ)..X - 1, nbPmf ((k + 1) * R / k) (k + 1) ⌊x⌋₊) ∧
    (∃! X : ℝ, 1 < X ∧
      (1 - 0.8 : ℝ) = 1 / R * ∫ x in (0 : ℝ)..X, (⌊x⌋₊ : ℝ) * nbPmf R k ⌊x⌋₊) ∧
    ∀ X : ℝ, 1 < X →
      (1 - 0.8 : ℝ) = 1 / R * ∫ x in (0 : ℝ)..X, (⌊x⌋₊ : ℝ) * nbPmf R k ⌊x⌋₊ →
      1 - proportionResponsible80 R k = ∫ x in (0 : ℝ)..X, nbPmf R k ⌊x⌋₊ := by
  have h1 : ∀ x : ℕ, 1 ≤ x →
      (x : ℝ) / R * nbPmf R k x = nbPmf ((k + 1) * R / k) (k + 1) (x - 1) := by
    intro x hx
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hx
    simpa using succ_div_mul_nbPmf_succ hk hR n
  have h3 : ∀ X : ℝ, 1 ≤ X → 1 / R * ∫ x in (0 : ℝ)..X, (⌊x⌋₊ : ℝ) * nbPmf R k ⌊x⌋₊ =
      ∫ x in (0 : ℝ)..X - 1, nbPmf ((k + 1) * R / k) (k + 1) ⌊x⌋₊ := by
    intro X hX
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_natFloor_eq_integral_sub_one
        (fun n => 1 / R * ((n : ℝ) * nbPmf R k n)) (by simp) hX]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [← succ_div_mul_nbPmf_succ hk hR]
    push_cast
    ring
  have h4 : ∃! X : ℝ, 1 < X ∧
      (1 - 0.8 : ℝ) = 1 / R * ∫ x in (0 : ℝ)..X, (⌊x⌋₊ : ℝ) * nbPmf R k ⌊x⌋₊ := by
    have hR' : 0 < (k + 1) * R / k := by positivity
    have hk' : (0 : ℝ) < k + 1 := by linarith
    obtain ⟨Y, ⟨hY0, hYeq⟩, hYu⟩ := existsUnique_pos_integral_comp_natFloor_eq
      (h := nbPmf ((k + 1) * R / k) (k + 1))
      (fun n => by rw [nbPmf_eq_negBinomialReal]; exact negBinomialReal_pos hk' hR' n)
      (by simpa [funext (nbPmf_eq_negBinomialReal _ _)] using hasSum_negBinomialReal hk' hR'.le)
      (s := 1 - 0.8) (by norm_num) (by norm_num)
    refine ⟨Y + 1, ⟨by linarith, ?_⟩, fun X hX => ?_⟩
    · rw [h3 _ (by linarith), add_sub_cancel_right, hYeq]
    · have := hYu (X - 1) ⟨by linarith [hX.1], by rw [← h3 X hX.1.le]; exact hX.2.symm⟩
      linarith
  refine ⟨h1, withDensity_nbOffspring hk hR, h3, h4, fun X hX hXeq => ?_⟩
  have hset : {X : ℝ | 1 < X ∧
      (1 - 0.8 : ℝ) = 1 / R * ∫ x in (0 : ℝ)..X, (⌊x⌋₊ : ℝ) * nbPmf R k ⌊x⌋₊} = {X} := by
    ext Z
    constructor
    · intro hZ
      exact h4.unique hZ ⟨hX, hXeq⟩
    · rintro rfl
      exact ⟨hX, hXeq⟩
  rw [proportionResponsible80, hset, csInf_singleton]
  ring

end Domains.Biology.Epidemiology.SizeBiasedNegativeBinomial
