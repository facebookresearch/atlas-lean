/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.Mutation

/-!
# Mutation-rate ratios from segregating-site counts

Wang et al., *Landscape of multi-nucleotide variants in 125,748 human exomes and 15,708 genomes*
(2020), Methods, “Estimation of the global MNV rate per substitution pattern”,
<https://doi.org/10.1038/s41467-019-12438-5>, estimate the global adjacent one-step MNV rate by
scaling a known SNV rate by the observed MNV-to-SNV site-count ratio (`countRatioEstimate`).
The counts are inputs; the procedure for identifying one-step events is not modeled here.

The target-size adjustment and the identities for population means below are **derived**, not
formulas attributed to Wang et al. Counts are infinite-sites mutation marks. The rate per target
unit is per lineage per unit of the branch lengths: per generation for lengths in generations,
or per coalescent time unit for lengths in coalescent units. In the ratio of the two *mean counts*,
a common finite positive mean tree length cancels when the reference aggregate intensity is
positive. This does not say that the observed ratio is unbiased.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal
open MathlibExt.Biology.PopulationGenetics.Coalescent

namespace Domains.Biology.PopulationGenetics.Coalescent.MutationRateRatio

/-- Wang et al.'s global count-ratio estimate: scale the known reference rate by the number of
new-class sites per reference-class site. A zero reference count gives `none`. -/
noncomputable def countRatioEstimate (refRate : ℝ≥0) (sRef sNew : ℕ) : Option ℝ≥0 :=
  if sRef = 0 then none else some (refRate * (sNew / (sRef : ℝ≥0)))

/-- Derived method-of-moments estimate allowing unequal target sizes. If both target sizes
`lRef`, `lNew` and the reference count `sRef` are positive, return
`some (refRate * ((sNew / lNew) / (sRef / lRef)))`. A zero new-class count then gives `some 0`.
If either target size or the reference count is zero, return `none`. -/
noncomputable def targetAdjustedEstimate (refRate : ℝ≥0) (lRef lNew sRef sNew : ℕ) : Option ℝ≥0 :=
  if lRef = 0 ∨ lNew = 0 ∨ sRef = 0 then none
  else some (refRate * ((sNew / (lNew : ℝ≥0)) / (sRef / (lRef : ℝ≥0))))

/-- Equal positive target sizes give the count-ratio estimate for every pair of observed counts.
In particular, both estimators return `none` when the reference count is zero. -/
theorem targetAdjustedEstimate_same_targets (refRate : ℝ≥0) {l : ℕ} (hl : l ≠ 0) (sRef sNew : ℕ) :
    targetAdjustedEstimate refRate l l sRef sNew = countRatioEstimate refRate sRef sNew := by
  have hl' : (l : ℝ≥0) ≠ 0 := by exact_mod_cast hl
  simp [targetAdjustedEstimate, countRatioEstimate, hl, div_div_div_cancel_right₀ hl']

/-- With both target sizes and the observed reference count positive, the estimator returns
`some rate` if and only if `rate` times the reference count per target equals the reference rate
times the new-class count per target. -/
theorem targetAdjustedEstimate_eq_some_iff {refRate rate : ℝ≥0} {lRef lNew sRef sNew : ℕ}
    (hlRef : lRef ≠ 0) (hlNew : lNew ≠ 0) (hsRef : sRef ≠ 0) :
    targetAdjustedEstimate refRate lRef lNew sRef sNew = some rate ↔
      rate * (sRef / (lRef : ℝ≥0)) = refRate * (sNew / (lNew : ℝ≥0)) := by
  have hd : (sRef : ℝ≥0) / lRef ≠ 0 :=
    div_ne_zero (by exact_mod_cast hsRef) (by exact_mod_cast hlRef)
  simp only [targetAdjustedEstimate, hlRef, hlNew, hsRef, or_self, ite_false, Option.some.injEq]
  rw [← mul_div_assoc, div_eq_iff_mul_eq hd]

/-- On a random finite genealogy with integrable total branch length, suppose that, conditional
on the tree, the branch counts are independent Poisson variables with means `rate * targets`
times the respective branch lengths. The segregating-site count `S` is the sum of those branch
counts. Then `E[S] = rate * targets * E[total branch length]`.
No particular coalescent law or closed form for its mean length is needed. -/
theorem integral_segSites_per_target {Ω G B : Type*} [MeasurableSpace Ω] [MeasurableSpace G]
    [Fintype B] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → G} (hX : Measurable X)
    {len : G → B → ℝ≥0} {hm : Measurable len} {N : Ω → B → ℕ} {rate : ℝ≥0} {targets : ℕ}
    (hN : HasCondDistrib N X (branchMutationKernel (rate * targets) len hm) P)
    (hi : Integrable (fun ω => ((∑ b, len (X ω) b : ℝ≥0) : ℝ)) P) :
    P[segSites N] = (rate : ℝ) * targets * ∫ ω, ((∑ b, len (X ω) b : ℝ≥0) : ℝ) ∂P := by
  have hmean := condExp_natCast_of_hasCondDistrib_poisson hX
    (hasCondDistrib_sum_of_branchMutation hN) (hi.const_mul ((rate * targets : ℝ≥0) : ℝ))
  calc
    P[segSites N] = ∫ ω, (P[segSites N | MeasurableSpace.comap X inferInstance]) ω ∂P :=
      (integral_condExp hX.comap_le).symm
    _ = ∫ ω, ((rate * targets : ℝ≥0) : ℝ) * ((∑ b, len (X ω) b : ℝ≥0) : ℝ) ∂P :=
      integral_congr_ae hmean
    _ = _ := by rw [integral_const_mul]; norm_cast

/-- Suppose that, given the tree, the counts on its finitely many branches are independent
Poisson variables within each class, with means equal to branch length times that class's
aggregate intensity `rᵢ * lᵢ`. Let `Sᵢ` be the total segregating-site count for class `i`,
the sum of its branch counts. If the two total branch lengths are integrable with the same
positive mean and `0 < r₁ * l₁`, then `E[S₂] / E[S₁] = (r₂ * l₂) / (r₁ * l₁)`.
Independence between classes is not required. -/
theorem integral_segSites_ratio {Ω G B : Type*} [MeasurableSpace Ω] [MeasurableSpace G]
    [Fintype B] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → G} (hX : Measurable X)
    {len₁ len₂ : G → B → ℝ≥0} {hm₁ : Measurable len₁} {hm₂ : Measurable len₂}
    {N₁ N₂ : Ω → B → ℕ} {r₁ r₂ : ℝ≥0} {l₁ l₂ : ℕ}
    (h₁ : HasCondDistrib N₁ X (branchMutationKernel (r₁ * l₁) len₁ hm₁) P)
    (h₂ : HasCondDistrib N₂ X (branchMutationKernel (r₂ * l₂) len₂ hm₂) P)
    (hi₁ : Integrable (fun ω => ((∑ b, len₁ (X ω) b : ℝ≥0) : ℝ)) P)
    (hi₂ : Integrable (fun ω => ((∑ b, len₂ (X ω) b : ℝ≥0) : ℝ)) P)
    (heq : (∫ ω, ((∑ b, len₂ (X ω) b : ℝ≥0) : ℝ) ∂P) =
      ∫ ω, ((∑ b, len₁ (X ω) b : ℝ≥0) : ℝ) ∂P)
    (ht : 0 < ∫ ω, ((∑ b, len₁ (X ω) b : ℝ≥0) : ℝ) ∂P) (hr : 0 < (r₁ : ℝ) * l₁) :
    P[segSites N₂] / P[segSites N₁] = ((r₂ : ℝ) * l₂) / ((r₁ : ℝ) * l₁) := by
  rw [integral_segSites_per_target hX h₂ hi₂, integral_segSites_per_target hX h₁ hi₁, heq]
  apply (div_eq_div_iff (mul_pos hr ht).ne' hr.ne').2
  ring

/-- If a finite tree has independent Poisson branch counts conditional on the tree, with means
`r` times the respective branch lengths, then the probability of observing zero segregating
sites is strictly positive. This holds even for a positive rate and requires no integrability
of total branch length. -/
theorem measure_segSites_zero_pos {Ω G B : Type*} [MeasurableSpace Ω] [MeasurableSpace G]
    [Fintype B] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → G} {N : Ω → B → ℕ}
    {len : G → B → ℝ≥0} {hm : Measurable len} {r : ℝ≥0}
    (hN : HasCondDistrib N X (branchMutationKernel r len hm) P) :
    0 < P {ω | segSites N ω = 0} := by
  let k := poissonMeasureKernel.comap (fun x => r * ∑ b, len x b)
    (measurable_const.mul (Finset.measurable_sum _ fun _ _ => hm.eval))
  have h := hasCondDistrib_sum_of_branchMutation hN
  have hzero := h.measure_eq (p := fun q : G × ℕ => q.2 = 0)
    (measurable_snd (measurableSet_singleton 0))
  change P {ω | ∑ b, N ω b = 0} = (P.map X ⊗ₘ k) {q | q.2 = 0} at hzero
  have hset : {q : G × ℕ | q.2 = 0} = Set.univ ×ˢ {0} := by ext q; simp
  simp only [segSites, Nat.cast_eq_zero]
  rw [hzero, hset, Measure.compProd_apply_prod MeasurableSet.univ (measurableSet_singleton 0),
    Measure.restrict_univ, lintegral_pos_iff_support (k.measurable_coe (measurableSet_singleton 0))]
  have hs : Function.support (fun x => k x {0}) = Set.univ := by
    ext x
    simp [Function.mem_support, k, poissonMeasure_singleton, Real.exp_pos]
  rw [hs, Measure.map_apply_of_aemeasurable hN.aemeasurable_fst MeasurableSet.univ]
  simp

/-- In the marked Kingman model, for the same sample size `n ≥ 2` and positive reference
aggregate intensity `0 < r₁ * l₁`, the ratio of the expected Watterson statistics (class 2
to class 1) is `(r₂ * l₂) / (r₁ * l₁)`. The sample size makes the harmonic normalizer
positive; the reference intensity makes the class 1 mean positive. Each expectation uses its
own class law with `θ` twice its aggregate intensity per coalescent time unit. -/
theorem watterson_mean_ratio {n : ℕ} (hn : 2 ≤ n) {r₁ r₂ : ℝ≥0} {l₁ l₂ : ℕ}
    (hr : 0 < (r₁ : ℝ) * l₁) :
    (∫ p, segSites Prod.snd p / (harmonic (n - 1) : ℝ)
        ∂kingmanMutationMeasure n (2 * (r₂ * l₂))) /
      (∫ p, segSites Prod.snd p / (harmonic (n - 1) : ℝ)
        ∂kingmanMutationMeasure n (2 * (r₁ * l₁))) = ((r₂ : ℝ) * l₂) / ((r₁ : ℝ) * l₁) := by
  rw [watterson_unbiased_kingmanMutationMeasure _ hn,
    watterson_unbiased_kingmanMutationMeasure _ hn]
  push_cast
  apply (div_eq_div_iff (mul_pos zero_lt_two hr).ne' hr.ne').2
  ring

end Domains.Biology.PopulationGenetics.Coalescent.MutationRateRatio
