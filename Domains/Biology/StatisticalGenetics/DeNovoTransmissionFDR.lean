/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Bernoulli
public import MathlibExt.Probability.Distributions.BinomialEventCount
public import MathlibExt.Probability.Distributions.FiniteMultinomialHistogram
public import MathlibExt.Probability.Statistics.BinomialSizeMLE

/-!
# Estimating a trio's false discovery fraction from offspring observations

Of `y` putative singlet de novo mutations called in a parent, exactly `w` are true. We work
at this fixed unknown size, without a prior on `w`. A true call is *observed* in the child
with probability `q`, accounting for both inheritance and detection. The model treats a false
call as never observed. Independent observations across true calls give a binomial count;
the plug-in false discovery estimate is the fraction of candidates not explained by the
fitted true count. It is not a multiple-testing error guarantee.

With two siblings the trial for one true call is a **pair** of Boolean observations. Its two
components need not be independent merely because their marginal observation probabilities
are known. Under within-call independence and independence across calls, we obtain the
four-cell multinomial law. Its neither-observed cell counts only *true* calls; counting all
candidates would add the `y - w` spurious calls to that cell.

## Source

F. L. Wu et al., *A comparison of humans and baboons suggests germline mutation rates do not
track cell divisions*, PLoS Biology 18 (2020), e3000838, Methods, “Estimating FDRs”,
<https://doi.org/10.1371/journal.pbio.3000838>. The paper calibrates marginal observation
probabilities, assumes independence for the sibling product model, and specifies constrained
likelihood maximization. The floor formula and its tie convention below are derived results.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace Domains.Biology.StatisticalGenetics.DeNovoTransmissionFDR

/-- The count over **all** `y` candidate calls has binomial size `w`. The embedding enumerates
the genuine calls in any order. Only their observation events must be measurable, mutually
independent, and of probability `q`; every other event is almost surely absent. -/
theorem hasLaw_observedCount {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {w y : ℕ}
    (trueCalls : Fin w ↪ Fin y) (seen : Fin y → Set Ω)
    {q : unitInterval} (hm : ∀ i, MeasurableSet (seen (trueCalls i)))
    (hind : iIndepSet (seen ∘ trueCalls) μ) (hq : ∀ i, μ.real (seen (trueCalls i)) = q)
    (hfalse : ∀ i ∉ Set.range trueCalls, ∀ᵐ ω ∂μ, ω ∉ seen i) :
    HasLaw (fun ω => {i | ω ∈ seen i}.ncard) (binomial w q) μ := by
  apply (hind.hasLaw_ncard_binomial hm hq).congr
  have hall : ∀ᵐ ω ∂μ, ∀ i, i ∉ Set.range trueCalls → ω ∉ seen i := by
    refine ae_all_iff.mpr fun i => ?_
    by_cases hi : i ∈ Set.range trueCalls
    · simp [hi]
    · simpa [hi] using hfalse i hi
  filter_upwards [hall] with ω hω
  exact (Set.ncard_preimage_of_injective_subset_range trueCalls.injective
    (show {i | ω ∈ seen i} ⊆ Set.range trueCalls from fun i hi => by
      by_contra h
      exact hω i h hi)).symm

/-- False fraction among the `y` candidates for a fitted number of true calls. Its statistical
interpretation requires `0 < y` and `fitted ≤ y`; theorems below enforce that domain. -/
noncomputable def falseDiscoveryFraction (y fitted : ℕ) : ℝ := ((y - fitted : ℕ) : ℝ) / y

/-- With at least one candidate, the plug-in false fraction is one minus the fitted true
proportion, as used by Wu et al. -/
theorem falseDiscoveryFraction_eq {w y : ℕ} (hy : 0 < y) (hw : w ≤ y) :
    falseDiscoveryFraction y w = 1 - (w : ℝ) / y := by
  have hy' : (y : ℝ) ≠ 0 := by positivity
  rw [falseDiscoveryFraction, Nat.cast_sub hw, sub_div, div_self hy']

/-- Every feasible fitted count gives a false fraction in `[0, 1 - z/y]`: none of the `z`
observed calls can be spurious in this model. -/
theorem falseDiscoveryFraction_mem {w y z : ℕ} (hy : 0 < y) (hw : w ∈ Set.Icc z y) :
    falseDiscoveryFraction y w ∈ Set.Icc 0 (1 - (z : ℝ) / y) := by
  rw [falseDiscoveryFraction_eq hy hw.2]
  have hden : (0 : ℝ) < y := by exact_mod_cast hy
  exact ⟨sub_nonneg.mpr ((div_le_one hden).mpr (Nat.cast_le.mpr hw.2)),
    sub_le_sub_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr hw.1) hden.le) _⟩

/-- Capping a fitted count at the candidate count clips the estimated false fraction at zero.
At the larger binomial MLE, `k` is the floor of `z / q`. -/
theorem falseDiscoveryFraction_min {y : ℕ} (hy : 0 < y) (k : ℕ) :
    falseDiscoveryFraction y (min y k) = max 0 (1 - (k : ℝ) / y) := by
  have hden : (0 : ℝ) < y := by exact_mod_cast hy
  rw [falseDiscoveryFraction_eq hy (min_le_left _ _)]
  rcases le_total y k with h | h
  · rw [min_eq_left h, div_self hden.ne', sub_self, max_eq_left]
    exact sub_nonpos.mpr ((one_le_div hden).mpr (Nat.cast_le.mpr h))
  · rw [min_eq_right h, max_eq_right]
    exact sub_nonneg.mpr ((div_le_one hden).mpr (Nat.cast_le.mpr h))

/-- **Transmission-based FDR estimate.** Among maximum-likelihood fits, choosing the largest
true count gives the *least* fitted false fraction, `max 0 (1 - ⌊z/q⌋ / y)`. This convention
matters at an integer tie: the paper specifies maximization, not a unique false fraction. -/
theorem isLeast_fitted_falseDiscoveryFraction {y z : ℕ} {q : unitInterval}
    (hq : 0 < (q : ℝ))
    (hq' : (q : ℝ) < 1) (hy : 0 < y) (hzy : z ≤ y) :
    IsLeast (falseDiscoveryFraction y '' {n ∈ Set.Icc z y |
      IsMaxOn (fun m => (binomial m q).real {z}) (Set.Icc z y) n})
      (max 0 (1 - (⌊z / (q : ℝ)⌋₊ : ℝ) / y)) := by
  set k := ⌊z / (q : ℝ)⌋₊
  have hden : (0 : ℝ) < y := by exact_mod_cast hy
  have hfit := binomial_size_mle hq hq' hzy
  have hformula := falseDiscoveryFraction_min hy k
  refine ⟨⟨min y k, hfit, hformula⟩, ?_⟩
  rintro _ ⟨w, ⟨hw, hmax⟩, rfl⟩
  have hstep := ((isMaxOn_binomial_size_iff hq hq' hw.1 hw.2).mp hmax).1
  have hle : w ≤ min y k := le_min hw.2 (Nat.le_floor hstep)
  rw [← hformula, falseDiscoveryFraction_eq hy (min_le_left _ _), falseDiscoveryFraction_eq hy hw.2]
  exact sub_le_sub_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) hden.le) _

/-- Under independent observation in the two siblings, the joint probabilities are products
of the appropriate marginal success or failure probabilities. The two coordinates are ordered
(first child, second child), so the four patterns are distinct also for unequal marginals. -/
noncomputable def siblingPatternProb (q₁ q₂ : unitInterval) (pattern : Bool × Bool) : ℝ :=
  (if pattern.1 then (q₁ : ℝ) else 1 - q₁) * (if pattern.2 then (q₂ : ℝ) else 1 - q₂)

/-- The atom at a sibling pattern under the product of the two Boolean observation laws. -/
theorem siblingProduct_atom (q₁ q₂ : unitInterval) (b : Bool × Bool) :
    ((bernoulliMeasure true false q₁).prod (bernoulliMeasure true false q₂)).real {b} =
      siblingPatternProb q₁ q₂ b := by
  obtain ⟨b, c⟩ := b
  rw [← Set.singleton_prod_singleton, measureReal_prod_prod]
  cases b <;> cases c <;> simp [siblingPatternProb]

/-- A Boolean status is characterized by its positive-observation probability; the other
atom is its complement on the probability space. -/
private theorem hasLaw_status {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → Bool} (hm : Measurable X)
    {q : unitInterval} (hq : μ.real (X ⁻¹' {true}) = q) :
    HasLaw X (bernoulliMeasure true false q) μ := by
  refine ⟨hm.aemeasurable, Measure.ext_of_measureReal_singleton fun b => ?_⟩
  rw [map_measureReal_apply hm (measurableSet_singleton b)]
  cases b with
  | true => simpa using hq
  | false =>
    have hc : X ⁻¹' {false} = (X ⁻¹' {true})ᶜ := by
      ext ω
      cases h : X ω <;> simp [h]
    rw [hc, measureReal_compl (hm (measurableSet_singleton true)), hq]
    simp

/-- For one true call, independence of the two children's observation statuses, not just
knowledge of their marginal probabilities, yields the four sibling pattern probabilities. -/
theorem measureReal_siblingPattern {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → Bool}
    (hmX : Measurable X) (hmY : Measurable Y) (hsib : IndepFun X Y μ) {q₁ q₂ : unitInterval}
    (h₁ : μ.real (X ⁻¹' {true}) = q₁) (h₂ : μ.real (Y ⁻¹' {true}) = q₂) (b : Bool × Bool) :
    μ.real {ω | (X ω, Y ω) = b} = siblingPatternProb q₁ q₂ b := by
  have h := hsib.hasLaw_prod (hasLaw_status hmX h₁) (hasLaw_status hmY h₂)
  rw [h.measureReal_eq (p := (· = b)) (measurableSet_singleton b), Set.ofPred_eq_eq_singleton]
  exact siblingProduct_atom q₁ q₂ b

/-- **Sibling count law for the `w` true calls.** Within each pair, sibling observations are
independent with the specified marginal success probabilities. Across calls the *pairs* are
mutually independent. The resulting random histogram is multinomial on the four patterns,
including patterns of probability zero when a marginal is zero or one. -/
theorem hasLaw_siblingCounts {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {w : ℕ}
    {X Y : Fin w → Ω → Bool} (hmX : ∀ i, Measurable (X i))
    (hmY : ∀ i, Measurable (Y i)) (hsib : ∀ i, IndepFun (X i) (Y i) μ)
    (hcalls : iIndepFun (fun i ω => (X i ω, Y i ω)) μ) {q₁ q₂ : unitInterval}
    (h₁ : ∀ i, μ.real (X i ⁻¹' {true}) = q₁) (h₂ : ∀ i, μ.real (Y i ⁻¹' {true}) = q₂) :
    HasLaw (fun ω b => #{i | (X i ω, Y i ω) = b})
      (multinomial w (siblingPatternProb q₁ q₂)
        (fun b => (siblingProduct_atom q₁ q₂ b) ▸ measureReal_nonneg)
        (by simp_rw [← siblingProduct_atom]; simp)).toMeasure μ := by
  have := hcalls.isProbabilityMeasure
  convert hcalls.hasLaw_fin_histogram (fun i => (hsib i).hasLaw_prod
    (hasLaw_status (hmX i) (h₁ i)) (hasLaw_status (hmY i) (h₂ i))) using 1
  congr 2
  exact (funext (siblingProduct_atom q₁ q₂)).symm

end Domains.Biology.StatisticalGenetics.DeNovoTransmissionFDR
