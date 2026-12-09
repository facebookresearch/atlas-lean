/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.MutationSelectionBalance
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Moments.Variance

/-!
# Fitness variance from deleterious mutations at mutation–selection balance

Consider a finite, nonempty class of sites where deleterious semidominant alleles arise by
mutation at rates `uᵢ > 0`, with genotype fitnesses `1`, `1 - sᵢ` and `1 - 2sᵢ` for
`0 < sᵢ ≤ 1/2`. Ignoring drift, each site sits at a nonfixated (`qᵢ < 1`) equilibrium of
selection followed by mutation. The rare-mutation regime is quantified by `uᵢ ≤ εsᵢ`,
where `0 < ε < 1`.

## Main results

* `fitnessVariance_at_mutationSelectionBalance`: the semidominant equilibrium is exactly
  `qᵢ = uᵢ / (sᵢ(1 + uᵢ))`; at any allele frequency `x`, fitness `1 - sᵢk` under dosage
  law `Bin(2, x)` has additive variance `2x(1 - x)sᵢ²`; at equilibrium the site variance
  `Vᵢ` satisfies `0 ≤ 2uᵢsᵢ - Vᵢ ≤ 3uᵢ²`; across independent sites the total variance is
  `∑ᵢ Vᵢ` with leading term `∑ᵢ 2uᵢsᵢ = 2Us̄` (`U = ∑ᵢ uᵢ` and mutation-weighted
  `s̄ = ∑ᵢ uᵢsᵢ / U`); each site contributes leading variance `2sᵢ` per mutation; and the
  total relative error is at most `3ε/2`.

## References

* A. Eyre-Walker, *Genetic architecture of a complex trait and its implications for
  fitness and genome-wide association studies*, PNAS 107 (2010), 1752–1756,
  https://doi.org/10.1073/pnas.0906182107, Results (argument following Fig. 2) and Discussion
  (categories of mutations).
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.FitnessVarianceMutationSelectionBalance

open MeasureTheory ProbabilityTheory
open scoped unitInterval
open MathlibExt.Biology.PopulationGenetics.MutationSelectionBalance

/-- Semidominant fixed point: `diploidStep s (2s) u q = q` with `q < 1` forces
`q = u / (s (1 + u))`. -/
private lemma fixedPoint {s u q : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 2) (hu0 : 0 < u)
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hfix : diploidStep s (2 * s) u q = q) :
    q = u / (s * (1 + u)) := by
  have hw : 0 < meanFitness s (2 * s) q :=
    meanFitness_pos (by linarith) (by linarith) hq0 hq1
  have hwne : meanFitness s (2 * s) q ≠ 0 := ne_of_gt hw
  have h := hfix
  unfold diploidStep selected at h
  rw [← mul_div_assoc] at h
  have hdiv : (1 - u) * (q * (1 - s * (1 - q) - 2 * s * q)) /
      meanFitness s (2 * s) q = q - u := by linarith
  have h2 : (1 - u) * (q * (1 - s * (1 - q) - 2 * s * q)) =
      (q - u) * meanFitness s (2 * s) q :=
    (div_eq_iff hwne).mp hdiv
  unfold meanFitness at h2
  have hfac : (1 - q) * (u - s * q * (1 + u)) = 0 := by linear_combination h2
  have h1q : (1 : ℝ) - q ≠ 0 := ne_of_gt (by linarith)
  have hmid : u - s * q * (1 + u) = 0 := (mul_eq_zero.mp hfac).resolve_left h1q
  have hsne : s ≠ 0 := ne_of_gt hs0
  have h1u : (1 : ℝ) + u ≠ 0 := ne_of_gt (by linarith)
  have hsu : s * (1 + u) ≠ 0 := mul_ne_zero hsne h1u
  rw [eq_div_iff hsu]
  linear_combination -hmid

/-- Every real function is square-integrable against `Bin(ℝ, 2, x)`. -/
private lemma memLp_binomial2 (f : ℝ → ℝ) (x : unitInterval) :
    MemLp f 2 Bin(ℝ, 2, x) := by
  have key : ∀ s : Finset ℕ, MemLp f 2
      (∑ k ∈ s, ENNReal.ofReal (((2 : ℕ).choose k : ℝ) * (x : ℝ) ^ k * (1 - (x : ℝ)) ^ (2 - k)) •
        Measure.dirac ((k : ℕ) : ℝ)) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      rw [Finset.sum_empty]
      exact memLp_measure_zero
    | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      refine MemLp.add_measure ?_ ih
      refine MemLp.smul_measure ?_ ENNReal.ofReal_ne_top
      exact memLp_dirac (by simp)
  rw [map_cast_binomial_eq_sum_dirac]
  exact key (Finset.Iic 2)

/-- Mean dosage under `Bin(ℝ, 2, x)`. -/
private lemma integral_id_binomial2 (x : unitInterval) :
    ∫ k : ℝ, k ∂Bin(ℝ, 2, x) = 2 * (x : ℝ) := by
  rw [integral_map_cast_binomial]
  have hIic : Finset.Iic 2 = ({0, 1, 2} : Finset ℕ) := by decide
  have h0 : (0 : ℕ) ∉ ({1, 2} : Finset ℕ) := by decide
  have h1 : (1 : ℕ) ∉ ({2} : Finset ℕ) := by decide
  rw [hIic, Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_singleton]
  simp only [show (2 : ℕ).choose 0 = 1 from rfl, show (2 : ℕ).choose 1 = 2 from rfl,
    show (2 : ℕ).choose 2 = 1 from rfl, show (2 : ℕ) - 0 = 2 from rfl,
    show (2 : ℕ) - 1 = 1 from rfl, show (2 : ℕ) - 2 = 0 from rfl,
    Nat.cast_one, Nat.cast_ofNat, Nat.cast_zero, smul_eq_mul, pow_zero, pow_one]
  ring

/-- Second moment of dosage under `Bin(ℝ, 2, x)`. -/
private lemma integral_sq_binomial2 (x : unitInterval) :
    ∫ k : ℝ, k ^ 2 ∂Bin(ℝ, 2, x) = 2 * (x : ℝ) + 2 * (x : ℝ) ^ 2 := by
  rw [integral_map_cast_binomial]
  have hIic : Finset.Iic 2 = ({0, 1, 2} : Finset ℕ) := by decide
  have h0 : (0 : ℕ) ∉ ({1, 2} : Finset ℕ) := by decide
  have h1 : (1 : ℕ) ∉ ({2} : Finset ℕ) := by decide
  rw [hIic, Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_singleton]
  simp only [show (2 : ℕ).choose 0 = 1 from rfl, show (2 : ℕ).choose 1 = 2 from rfl,
    show (2 : ℕ).choose 2 = 1 from rfl, show (2 : ℕ) - 0 = 2 from rfl,
    show (2 : ℕ) - 1 = 1 from rfl, show (2 : ℕ) - 2 = 0 from rfl,
    Nat.cast_one, Nat.cast_ofNat, Nat.cast_zero, smul_eq_mul, pow_zero, pow_one]
  ring

/-- Variance of dosage under `Bin(ℝ, 2, x)`. -/
private lemma variance_id_binomial2 (x : unitInterval) :
    variance id Bin(ℝ, 2, x) = 2 * (x : ℝ) * (1 - (x : ℝ)) := by
  have hmem : MemLp id 2 Bin(ℝ, 2, x) := memLp_binomial2 id x
  rw [variance_eq_sub hmem]
  have h1 : ∫ x_ : ℝ, id x_ ∂Bin(ℝ, 2, x) = 2 * (x : ℝ) := integral_id_binomial2 x
  have h2 : ∫ x_ : ℝ, (id ^ 2) x_ ∂Bin(ℝ, 2, x) = 2 * (x : ℝ) + 2 * (x : ℝ) ^ 2 :=
    integral_sq_binomial2 x
  rw [h1, h2]
  ring

/-- Additive variance `2x(1-x)s²` of fitness `1 - sk` under `Bin(ℝ, 2, x)`. -/
private lemma variance_affine_binomial2 (s : ℝ) (x : unitInterval) :
    variance (fun k : ℝ => 1 - s * k) Bin(ℝ, 2, x) =
      2 * (x : ℝ) * (1 - (x : ℝ)) * s ^ 2 := by
  have hmem : MemLp (fun k : ℝ => s * k) 2 Bin(ℝ, 2, x) := memLp_binomial2 _ x
  have hsub : variance (fun k : ℝ => 1 - s * k) Bin(ℝ, 2, x) =
      variance (fun k : ℝ => s * k) Bin(ℝ, 2, x) :=
    variance_const_sub hmem.aestronglyMeasurable 1
  have hmul : variance (fun k : ℝ => s * k) Bin(ℝ, 2, x) =
      s ^ 2 * variance id Bin(ℝ, 2, x) := by
    have h := variance_const_mul s id Bin(ℝ, 2, x)
    simpa using h
  rw [hsub, hmul, variance_id_binomial2]
  ring

/-- Total variance across independent sites is the sum of site variances. -/
private lemma variance_total {ι : Type*} [Fintype ι] (s : ι → ℝ)
    (q : ι → unitInterval) :
    variance (fun k : ι → ℝ => 1 - ∑ i, s i * k i)
        (Measure.pi (fun i => Bin(ℝ, 2, q i))) =
      ∑ i, variance (fun k : ℝ => 1 - s i * k) Bin(ℝ, 2, q i) := by
  have hmem : ∀ i, MemLp (fun k : ℝ => s i * k) 2 Bin(ℝ, 2, q i) :=
    fun i => memLp_binomial2 _ _
  have hsum : MemLp (∑ i, fun ω : ι → ℝ => s i * ω i) 2
      (Measure.pi (fun i => Bin(ℝ, 2, q i))) := by
    apply memLp_finsetSum' Finset.univ
    intro i _
    exact (hmem i).comp_measurePreserving (measurePreserving_eval _ i)
  have hmain : variance (∑ i, fun ω : ι → ℝ => s i * ω i)
      (Measure.pi (fun i => Bin(ℝ, 2, q i))) =
      ∑ i, variance (fun k : ℝ => s i * k) Bin(ℝ, 2, q i) :=
    variance_sum_pi hmem
  have hfun : (fun k : ι → ℝ => 1 - ∑ i, s i * k i) =
      fun k => 1 - (∑ i, fun ω : ι → ℝ => s i * ω i) k := by
    ext k
    simp only [Finset.sum_apply]
  have hTot : variance (fun k : ι → ℝ => 1 - ∑ i, s i * k i)
      (Measure.pi (fun i => Bin(ℝ, 2, q i))) =
      variance (∑ i, fun ω : ι → ℝ => s i * ω i)
        (Measure.pi (fun i => Bin(ℝ, 2, q i))) := by
    rw [hfun]
    exact variance_const_sub hsum.aestronglyMeasurable 1
  rw [hTot, hmain]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact (variance_const_sub (hmem i).aestronglyMeasurable 1).symm

/-- Per-site error bounds `0 ≤ 2us - V ≤ 3u²` at the semidominant equilibrium. -/
private lemma siteBounds {s u q V : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 2)
    (hu0 : 0 < u) (hq0 : 0 ≤ q) (hq_eq : q = u / (s * (1 + u)))
    (hV : V = 2 * q * (1 - q) * s ^ 2) :
    0 ≤ 2 * u * s - V ∧ 2 * u * s - V ≤ 3 * u ^ 2 := by
  have hsne : s ≠ 0 := ne_of_gt hs0
  have h1b : (0 : ℝ) < 1 + u := by linarith
  have hsu : s * (1 + u) ≠ 0 := mul_ne_zero hsne (ne_of_gt h1b)
  have hclear : q * s * (1 + u) = u := by
    have h := (eq_div_iff hsu).mp hq_eq
    linear_combination h
  have hsub : u - q * (1 - q) * s = s * q * (u + q) := by
    linear_combination -hclear
  have hval : 2 * u * s - 2 * q * (1 - q) * s ^ 2 = 2 * s ^ 2 * q * (u + q) := by
    have e1 : 2 * u * s - 2 * q * (1 - q) * s ^ 2
        = 2 * s * (u - q * (1 - q) * s) := by ring
    rw [e1, hsub]
    ring
  rw [hV, hval]
  constructor
  · positivity
  · have hnn_ac : 0 ≤ 2 * s * q := by positivity
    have hca2 : 2 * s * q * (1 + u) = 2 * u := by
      have e : 2 * s * q * (1 + u) = 2 * (q * s * (1 + u)) := by ring
      rw [e, hclear]
    have h15 : (2 * s * q) * (1 + u) = 2 * u := by linear_combination hca2
    have hac_le : 2 * s * q ≤ 2 * u := by
      calc 2 * s * q = (2 * s * q) * 1 := by ring
        _ ≤ (2 * s * q) * (1 + u) :=
          mul_le_mul_of_nonneg_left (by linarith) hnn_ac
        _ = 2 * u := h15
    have h2a : 2 * s ≤ 1 + 3 * u := by linarith
    have h2ab : 2 * s * u ≤ u + 3 * u ^ 2 := by
      calc 2 * s * u = u * (2 * s) := by ring
        _ ≤ u * (1 + 3 * u) := mul_le_mul_of_nonneg_left h2a (le_of_lt hu0)
        _ = u + 3 * u ^ 2 := by ring
    have hC2 : 2 * s * (u + q) ≤ 3 * u * (1 + u) := by
      have e : 2 * s * (u + q) = 2 * s * u + 2 * s * q := by ring
      rw [e]
      have eR : 3 * u * (1 + u) = (u + 3 * u ^ 2) + 2 * u := by ring
      rw [eR]
      exact add_le_add h2ab hac_le
    have hC : 2 * s * u * (u + q) ≤ 3 * u ^ 2 * (1 + u) := by
      have e1 : 2 * s * u * (u + q) = u * (2 * s * (u + q)) := by ring
      have e2 : 3 * u ^ 2 * (1 + u) = u * (3 * u * (1 + u)) := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left hC2 (le_of_lt hu0)
    have hLHS : 2 * s ^ 2 * q * (u + q) * (1 + u) = 2 * s * u * (u + q) := by
      have e : 2 * s ^ 2 * q * (u + q) * (1 + u)
          = 2 * s * (q * s * (1 + u)) * (u + q) := by ring
      rw [e, hclear]
    have hG1 : (2 * s ^ 2 * q * (u + q)) * (1 + u) ≤ (3 * u ^ 2) * (1 + u) := by
      have eL : (2 * s ^ 2 * q * (u + q)) * (1 + u) = 2 * s * u * (u + q) := by
        linear_combination hLHS
      rw [eL]
      exact hC
    have hG := (mul_le_mul_iff_left₀ h1b).mp hG1
    exact hG

/-- Leading total `∑ 2us = 2U s̄`. -/
private lemma leadingDecomp {ι : Type*} [Fintype ι] [Nonempty ι] (u s : ι → ℝ)
    (hu : ∀ i, 0 < u i) :
    (∑ i, 2 * u i * s i) = 2 * (∑ i, u i) * ((∑ i, u i * s i) / (∑ i, u i)) := by
  have hUpos : 0 < ∑ i, u i :=
    Finset.sum_pos (fun i _ => hu i) Finset.univ_nonempty
  have hUne : (∑ i, u i) ≠ 0 := ne_of_gt hUpos
  have e2 : 2 * (∑ i, u i) * ((∑ i, u i * s i) / (∑ i, u i))
      = 2 * (∑ i, u i * s i) := by
    field_simp
  rw [e2, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => by ring)

/-- Leading variance per mutation is `2s`. -/
private lemma perMutation {u s : ℝ} (hu : 0 < u) : (2 * u * s) / u = 2 * s := by
  have hui : u ≠ 0 := ne_of_gt hu
  rw [div_eq_iff hui]
  ring

/-- Total lower bound `0 ≤ M - Vt` from per-site bounds. -/
private lemma totalLower {ι : Type*} [Fintype ι] (u s V : ι → ℝ)
    (hC : ∀ i, 0 ≤ 2 * u i * s i - V i) (M Vt : ℝ)
    (hM : M = ∑ i, 2 * u i * s i) (hVt : Vt = ∑ i, V i) :
    0 ≤ M - Vt := by
  rw [hM, hVt, ← Finset.sum_sub_distrib]
  exact Finset.sum_nonneg (fun i _ => hC i)

/-- Total relative-error bound from per-site bounds and rarity. -/
private lemma totalUpper {ι : Type*} [Fintype ι] (u s V : ι → ℝ) (ε : ℝ)
    (hu : ∀ i, 0 < u i) (hrare : ∀ i, u i ≤ ε * s i)
    (hC : ∀ i, 2 * u i * s i - V i ≤ 3 * u i ^ 2) (M Vt : ℝ)
    (hM : M = ∑ i, 2 * u i * s i) (hVt : Vt = ∑ i, V i) :
    M - Vt ≤ (3 / 2) * ε * M := by
  have h1 : ∑ i, (2 * u i * s i - V i) ≤ ∑ i, 3 * u i ^ 2 :=
    Finset.sum_le_sum (fun i _ => hC i)
  have h2 : ∀ i, (3 : ℝ) * u i ^ 2 ≤ 3 * ε * (u i * s i) := by
    intro i
    have hui0 : 0 ≤ u i := le_of_lt (hu i)
    have hsq : u i ^ 2 ≤ ε * (u i * s i) := by
      have h := mul_le_mul_of_nonneg_right (hrare i) hui0
      have e1 : u i ^ 2 = u i * u i := by ring
      have e2 : ε * (u i * s i) = (ε * s i) * u i := by ring
      rw [e1, e2]
      exact h
    calc 3 * u i ^ 2 = 3 * (u i ^ 2) := by ring
      _ ≤ 3 * (ε * (u i * s i)) := mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ = 3 * ε * (u i * s i) := by ring
  have h3 : ∑ i, (3 : ℝ) * u i ^ 2 ≤ ∑ i, 3 * ε * (u i * s i) :=
    Finset.sum_le_sum (fun i _ => h2 i)
  have h4 : ∑ i, (3 : ℝ) * ε * (u i * s i)
      = (3 / 2) * ε * (∑ i, 2 * u i * s i) := by
    have eS : (∑ i, (3 : ℝ) * ε * (u i * s i)) = 3 * ε * (∑ i, u i * s i) := by
      rw [Finset.mul_sum]
    have eS2 : (∑ i, 2 * u i * s i) = 2 * (∑ i, u i * s i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [eS, eS2]
    ring
  have hMV : M - Vt = ∑ i, (2 * u i * s i - V i) := by
    rw [hM, hVt, ← Finset.sum_sub_distrib]
  have hRHS : (3 / 2) * ε * M = ∑ i, 3 * ε * (u i * s i) := by
    rw [hM]
    exact h4.symm
  rw [hMV, hRHS]
  exact le_trans h1 h3

set_option linter.unusedVariables false in
/-- **Fitness variance from deleterious mutations at mutation–selection balance.**
For a finite, nonempty class of sites, mutation rates `uᵢ > 0` and semidominant selection
coefficients `0 < sᵢ ≤ 1/2`, ignore drift and take a nonfixated deleterious-allele equilibrium
`qᵢ < 1` of selection followed by mutation, with genotype fitnesses `1, 1 - sᵢ, 1 - 2sᵢ`.
The rare-mutation regime is quantified by `uᵢ ≤ εsᵢ`, where `0 < ε < 1`.

The semidominant recurrence has `qᵢ = uᵢ / (sᵢ(1 + uᵢ))`, hence `qᵢ ≈ uᵢ / sᵢ`.
The prerequisite `diploidStep_mult_fixed` gives exactly `uᵢ / sᵢ` for multiplicative fitnesses;
here `hfix` uses the semidominant homozygote disadvantage `2sᵢ` instead of `2sᵢ - sᵢ²`.
At any allele frequency `x`, Hardy–Weinberg allele dosage has law `Bin(2, x)` and fitness
`1 - sᵢ k`, whose additive variance is `2x(1 - x)sᵢ²`. At the semidominant equilibrium,
`0 ≤ 2uᵢsᵢ - Vᵢ ≤ 3uᵢ²` makes the site's leading variance `2uᵢsᵢ` precise.

The product of the dosage laws specifies independent sites. Variance of the additive fitness
`1 - ∑ᵢ sᵢ kᵢ` is therefore `∑ᵢ Vᵢ`. Its leading term is `∑ᵢ 2uᵢsᵢ = 2U s̄`, with
`U = ∑ᵢ uᵢ` and mutation-weighted `s̄ = (∑ᵢ uᵢsᵢ) / U`. The relative error is at most
`3ε/2`, which tends to zero in the rare-mutation regime. The leading variance per mutation is
`2sᵢ`, so stronger selection contributes more variance per mutation. Finiteness and
nonemptiness ensure that all sums exist and that `U > 0`; binomial laws supply probability
normalisation and finite second moments. This statement concerns the additive fitness
component and does not impose nonnegativity on its sum across sites.

Source: A. Eyre-Walker, *Genetic architecture of a complex trait and its implications for
fitness and genome-wide association studies*, PNAS 107 (2010), 1752–1756,
https://doi.org/10.1073/pnas.0906182107, Results (argument following Fig. 2) and Discussion
(categories of mutations). The error bounds give a precise deterministic interpretation of
the source's approximations. -/
public theorem fitnessVariance_at_mutationSelectionBalance {ι : Type*} [Fintype ι]
    [Nonempty ι] (u s : ι → ℝ) (q : ι → unitInterval) (ε : ℝ)
    (hs : ∀ i, 0 < s i ∧ s i ≤ 1 / 2) (hu : ∀ i, 0 < u i)
    (hε : 0 < ε ∧ ε < 1) (hrare : ∀ i, u i ≤ ε * s i)
    (hq : ∀ i, (q i : ℝ) < 1)
    (hfix : ∀ i, diploidStep (s i) (2 * s i) (u i) (q i) = (q i : ℝ)) :
    let U := ∑ i, u i
    let sMean := (∑ i, u i * s i) / U
    let V := fun i => variance (fun k : ℝ => 1 - s i * k) Bin(ℝ, 2, q i)
    let Vtotal := variance (fun k : ι → ℝ => 1 - ∑ i, s i * k i)
      (Measure.pi (fun i => Bin(ℝ, 2, q i)))
    (∀ i, (q i : ℝ) = u i / (s i * (1 + u i))) ∧
    (∀ (i : ι) (x : unitInterval),
      variance (fun k : ℝ => 1 - s i * k) Bin(ℝ, 2, x) =
        2 * (x : ℝ) * (1 - (x : ℝ)) * s i ^ 2) ∧
    (∀ i, 0 ≤ 2 * u i * s i - V i ∧ 2 * u i * s i - V i ≤ 3 * u i ^ 2) ∧
    Vtotal = ∑ i, V i ∧
    (∑ i, 2 * u i * s i) = 2 * U * sMean ∧
    (∀ i, (2 * u i * s i) / u i = 2 * s i) ∧
    0 ≤ 2 * U * sMean - Vtotal ∧
    2 * U * sMean - Vtotal ≤ (3 / 2) * ε * (2 * U * sMean)
    := by
  have hA : ∀ i, (q i : ℝ) = u i / (s i * (1 + u i)) := by
    intro i
    exact fixedPoint (hs i).1 (hs i).2 (hu i) (unitInterval.nonneg (q i)) (hq i)
      (hfix i)
  have hB : ∀ (i : ι) (x : unitInterval),
      variance (fun k : ℝ => 1 - s i * k) Bin(ℝ, 2, x) =
        2 * (x : ℝ) * (1 - (x : ℝ)) * s i ^ 2 :=
    fun i x => variance_affine_binomial2 (s i) x
  have hC : ∀ i, 0 ≤ 2 * u i * s i
        - variance (fun k : ℝ => 1 - s i * k) Bin(ℝ, 2, q i)
      ∧ 2 * u i * s i - variance (fun k : ℝ => 1 - s i * k) Bin(ℝ, 2, q i)
        ≤ 3 * u i ^ 2 := by
    intro i
    exact siteBounds (hs i).1 (hs i).2 (hu i) (unitInterval.nonneg (q i)) (hA i)
      (hB i (q i))
  have hD : variance (fun k : ι → ℝ => 1 - ∑ i, s i * k i)
      (Measure.pi (fun i => Bin(ℝ, 2, q i))) =
      ∑ i, variance (fun k : ℝ => 1 - s i * k) Bin(ℝ, 2, q i) :=
    variance_total s q
  have hE : (∑ i, 2 * u i * s i)
      = 2 * (∑ i, u i) * ((∑ i, u i * s i) / (∑ i, u i)) :=
    leadingDecomp u s hu
  have hF : ∀ i, (2 * u i * s i) / u i = 2 * s i :=
    fun i => perMutation (hu i)
  have hG : 0 ≤ 2 * (∑ i, u i) * ((∑ i, u i * s i) / (∑ i, u i))
      - variance (fun k : ι → ℝ => 1 - ∑ i, s i * k i)
        (Measure.pi (fun i => Bin(ℝ, 2, q i))) :=
    totalLower u s _ (fun i => (hC i).1) _ _ hE.symm hD
  have hH : 2 * (∑ i, u i) * ((∑ i, u i * s i) / (∑ i, u i))
      - variance (fun k : ι → ℝ => 1 - ∑ i, s i * k i)
        (Measure.pi (fun i => Bin(ℝ, 2, q i)))
      ≤ (3 / 2) * ε * (2 * (∑ i, u i) * ((∑ i, u i * s i) / (∑ i, u i))) :=
    totalUpper u s _ ε hu hrare (fun i => (hC i).2) _ _ hE.symm hD
  exact ⟨hA, hB, hC, hD, hE, hF, hG, hH⟩

end Domains.Biology.StatisticalGenetics.FitnessVarianceMutationSelectionBalance
