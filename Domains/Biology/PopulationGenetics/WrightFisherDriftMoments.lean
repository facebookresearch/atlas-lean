/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.WrightFisherChain
public import MathlibExt.Probability.ErgodicMarkovChain
public import Mathlib.Probability.Moments.Variance

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Allele-frequency moments of independent neutral Wright–Fisher chains

Start finitely many independent chains at specified allele counts, with the same number
$M \ge 2$ of gene copies and the same number $t$ of generations at every locus. The generation-$t$
frequencies lie in $[0,1]$, are measurable and independent, and have ancestral means $p_0$. The
variance of a locus frequency is $(1-(1-1/M)^t)p_0(1-p_0)$. Thus a finite-generation neutral drift
model supplies the common moment coefficient used in comparisons of $Q_{ST}$ and $F_{ST}$.

## References

* W. J. Ewens, *Mathematical Population Genetics I*, 2nd ed., Springer (2004), Chapter 3.
  The proof uses the finite chain's count martingale and geometric loss of heterozygosity.
-/

public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.FiniteMarkovChain
open scoped BigOperators ProbabilityTheory

namespace Domains.Biology.PopulationGenetics.WrightFisherDriftMoments

open MathlibExt.Biology.PopulationGenetics.WrightFisherChain

/-- **Neutral Wright–Fisher frequency moments.** For finitely many loci with deterministic
starting counts `start i`, a common number `M ≥ 2` of gene copies and time `t` in generations,
`μ` is the product of the generation-`t` laws, the rows at `start i` of the `t`-th power of the
neutral Wright–Fisher transition matrix. The reference frequencies `p i` (count divided by
`M`) are measurable, independent under `μ`, and lie in `[0,1]`. Their means are the ancestral
frequencies `p₀ i` and their variances are `F * p₀ i * (1 - p₀ i)`, where the common drift
coefficient `F = 1 - (1 - 1/M)^t` lies in `[0,1)`, including `F = 0` at `t = 0`.

See Ewens (2004), Chapter 3, for the neutral chain and the decay of heterozygosity. -/
theorem independent_drift_moments {ι : Type*} [Fintype ι] {M : ℕ} (hM : 2 ≤ M)
    (t : ℕ) (start : ι → Fin (M + 1)) :
    let P := (wrightFisher M).pow t
    let μ := Measure.pi (fun i ↦ finiteChainKernel P (start i))
    let p := fun i (ω : ι → Fin (M + 1)) ↦ (bernstein.z (ω i) : ℝ)
    let p₀ := fun i ↦ (bernstein.z (start i) : ℝ)
    let F := 1 - (1 - 1 / (M : ℝ)) ^ t
    F ∈ Set.Ico 0 1 ∧ (∀ i ω, p i ω ∈ Set.Icc 0 1) ∧ (∀ i, Measurable (p i)) ∧
      iIndepFun p μ ∧ (∀ i, (∫ ω, p i ω ∂μ) = p₀ i) ∧
      (∀ i, variance (p i) μ = F * p₀ i * (1 - p₀ i)) := by
  intro P μ p p₀ F
  have hmass (i : ι) (j : Fin (M + 1)) :
      (finiteChainKernel P (start i)).real {j} = (wrightFisher M).matPow t (start i) j := by
    have h := finiteChainKernel_apply P (start i) ({j} : Finset (Fin (M + 1)))
    simp only [Finset.coe_singleton, Finset.sum_singleton] at h
    change (finiteChainKernel P (start i) {j}).toReal = _
    rw [h, ENNReal.toReal_ofReal (P.nonneg _ _), ← StochasticMatrix.matPow_one P]
    simpa only [Nat.mul_one] using (wrightFisher M).matPow_pow t 1 (start i) j
  have hIntegral (i : ι) (f : Fin (M + 1) → ℝ) :
      (∫ ω, f (ω i) ∂μ) = ∑ j, (wrightFisher M).matPow t (start i) j * f j := by
    calc
      _ = ∫ j, f j ∂finiteChainKernel P (start i) :=
        integral_comp_eval (μ := fun k ↦ finiteChainKernel P (start k))
          (measurable_of_finite f).aestronglyMeasurable
      _ = _ := by rw [integral_fintype .of_finite]; simp only [hmass, smul_eq_mul]
  have hmean (i : ι) : (∫ ω, p i ω ∂μ) = p₀ i := by
    change (∫ ω, (bernstein.z (ω i) : ℝ) ∂μ) = (bernstein.z (start i) : ℝ)
    rw [hIntegral i (fun j ↦ (bernstein.z j : ℝ))]
    simp_rw [coe_z, ← mul_div_assoc, ← Finset.sum_div, sum_matPow_mul_wrightFisher]
  have hM' : (1 : ℝ) < M := by exact_mod_cast hM
  have hpos : 0 < 1 - 1 / (M : ℝ) :=
    sub_pos.mpr ((div_lt_one (by positivity)).2 hM')
  have hle : 1 - 1 / (M : ℝ) ≤ 1 := sub_le_self _ (by positivity)
  refine ⟨⟨sub_nonneg.mpr (pow_le_one₀ hpos.le hle), sub_lt_self _ (pow_pos hpos t)⟩,
    fun i ω ↦ (bernstein.z (ω i)).property, fun i ↦ measurable_of_finite (p i),
    iIndepFun_pi (μ := fun i ↦ finiteChainKernel P (start i))
      (X := fun _ j ↦ (bernstein.z j : ℝ)) fun _ ↦ .of_discrete, hmean, ?_⟩
  intro i
  have hhet : (∫ ω, heterozygosity M (ω i) ∂μ) =
      (1 - 1 / (M : ℝ)) ^ t * heterozygosity M (start i) :=
    (hIntegral i _).trans (sum_matPow_mul_heterozygosity M t (start i))
  have hLp : MemLp (p i) 2 μ := .of_discrete
  have hsplit : (∫ ω, heterozygosity M (ω i) ∂μ) =
      2 * (p₀ i - ∫ ω, p i ω ^ 2 ∂μ) := by
    have (ω : ι → Fin (M + 1)) : heterozygosity M (ω i) = 2 * (p i ω - p i ω ^ 2) := by
      simp only [heterozygosity, p]
      ring
    simp_rw [this]
    rw [integral_const_mul, integral_sub (hLp.integrable one_le_two) hLp.integrable_sq, hmean]
  rw [hsplit] at hhet
  change 2 * (p₀ i - ∫ ω, p i ω ^ 2 ∂μ) =
    (1 - 1 / (M : ℝ)) ^ t * (2 * p₀ i * (1 - p₀ i)) at hhet
  rw [variance_eq_sub hLp, hmean]
  change (∫ ω, p i ω ^ 2 ∂μ) - (p₀ i) ^ 2 = (1 - (1 - 1 / (M : ℝ)) ^ t) * p₀ i * (1 - p₀ i)
  linear_combination -hhet / 2

end Domains.Biology.PopulationGenetics.WrightFisherDriftMoments
