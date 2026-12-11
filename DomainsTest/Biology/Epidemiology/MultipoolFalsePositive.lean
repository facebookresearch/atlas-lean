/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.MultipoolFalsePositive
import Mathlib.Tactic.NormNum

/-!
# Triangle multipool tests

These tests apply
`WantedExt.Biology.MultipoolFalsePositiveWanted.falsePositiveProbability_le`
to the three pools `{0,1}`, `{0,2}`, and `{1,2}`, with infection probabilities `1/2` and `1/4`.
The examples exercise no missed infections, conditional positivity, posterior false-positive
probability, and the logarithmic bound. At rate `1/2`, conditional positivity is `1/4`, the
posterior is `1/5`, and the bound uses `ε_fp = 1/4`. At rate `1/4`, conditional positivity
is `1/16`, the posterior is `3/19`, and the bound uses `ε_fp = 1/5`, with a nonzero
`Real.log (ρ / (1 - ρ))` term. Both positive events have positive mass.
`DomainsTest.Biology.MultipoolFalsePositive.trianglePosterior` computes the half-rate posterior,
and `DomainsTest.Biology.MultipoolFalsePositive.triangleInteriorPosterior` computes the
quarter-rate posterior.

Source: M. Täufer, "Rapid, large-scale, and effective detection of COVID-19 via non-adaptive
testing", Journal of Theoretical Biology 506 (2020), 110450, Definition 1, Eqs. (3.6)–(3.10)
and Theorem 1, https://doi.org/10.1016/j.jtbi.2020.110450.
-/

@[expose] public section

namespace DomainsTest.Biology.MultipoolFalsePositive

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.MultipoolFalsePositiveWanted

private def pools : Fin 3 → Finset (Fin 3) := ![{0, 1}, {0, 2}, {1, 2}]

private noncomputable def rate : unitInterval := ⟨1 / 2, by norm_num⟩

private theorem multipool : IsMultipool 2 2 pools := by
  unfold IsMultipool pools
  decide

private theorem positive_mass (ρ : unitInterval) (hρ : 0 < (ρ : ℝ)) :
    setBernoulli (Set.univ : Set (Fin 3)) ρ
    (declaredPositive pools 0) ≠ 0 := by
  classical
  let μ := setBernoulli (Set.univ : Set (Fin 3)) ρ
  have ht := falsePositiveProbability_le 3 2 2 3 pools ρ 0 (by decide) multipool
  have hs : ({(Set.univ : Set (Fin 3))} : Set (Set (Fin 3))) ⊆ declaredPositive pools 0 := by
    rintro s rfl
    exact ht.1 _ (Set.mem_univ _)
  have ha : 0 < μ.real {(Set.univ : Set (Fin 3))} := by
    rw [setBernoulli_real_singleton ρ (Set.subset_univ _) (Set.toFinite _)]
    simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using pow_pos hρ 3
  have hp := lt_of_lt_of_le ha (measureReal_mono hs)
  intro h
  simp [μ, h, measureReal_def] at hp

example : ({0, 1} : Set (Fin 3)) ∈ declaredPositive pools 0 := by
  exact (falsePositiveProbability_le 3 2 2 3 pools rate 0 (by decide) multipool).1 _ (by simp)

example : (cond (setBernoulli (Set.univ : Set (Fin 3)) rate)
    {s | (0 : Fin 3) ∉ s}).real (declaredPositive pools 0) = 1 / 4 := by
  have h := (falsePositiveProbability_le 3 2 2 3 pools rate 0
    (by decide) multipool).2.1 (by norm_num [rate])
  convert h using 1; norm_num [rate]

/-- `DomainsTest.Biology.MultipoolFalsePositive.trianglePosterior` computes the posterior
for the triangle multipool at infection probability `1/2`. -/
private theorem trianglePosterior :
    (cond (setBernoulli (Set.univ : Set (Fin 3)) ⟨1 / 2, by norm_num⟩)
      (declaredPositive ![{0, 1}, {0, 2}, {1, 2}] 0)).real
      {s | (0 : Fin 3) ∉ s} = 1 / 5 := by
  change (cond (setBernoulli (Set.univ : Set (Fin 3)) rate)
    (declaredPositive pools 0)).real {s | (0 : Fin 3) ∉ s} = 1 / 5
  have h := (falsePositiveProbability_le 3 2 2 3 pools rate 0
    (by decide) multipool).2.2.1 (positive_mass rate (by norm_num [rate]))
  convert h using 1; norm_num [rate]

example : (cond (setBernoulli (Set.univ : Set (Fin 3)) rate)
    (declaredPositive pools 0)).real {s | (0 : Fin 3) ∉ s} ≤ 1 / 4 := by
  apply (falsePositiveProbability_le 3 2 2 3 pools rate 0
    (by decide) multipool).2.2.2 (1 / 4) (by norm_num) (by norm_num [rate])
    (by norm_num [rate]) (by norm_num) (by norm_num)
  norm_num [rate]
  apply (div_le_iff_of_neg (Real.log_neg (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1))).2
  have h : Real.log ((1 / 2 : ℝ) ^ 2) ≤ Real.log (1 / 3) :=
    Real.log_le_log (by norm_num) (by norm_num)
  simpa [Real.log_pow] using h

private noncomputable def interiorRate : unitInterval := ⟨1 / 4, by norm_num⟩

example : ({0, 2} : Set (Fin 3)) ∈ declaredPositive pools 0 := by
  exact (falsePositiveProbability_le 3 2 2 3 pools interiorRate 0
    (by decide) multipool).1 _ (by simp)

example : (cond (setBernoulli (Set.univ : Set (Fin 3)) interiorRate)
    {s | (0 : Fin 3) ∉ s}).real (declaredPositive pools 0) = 1 / 16 := by
  have h := (falsePositiveProbability_le 3 2 2 3 pools interiorRate 0
    (by decide) multipool).2.1 (by norm_num [interiorRate])
  convert h using 1; norm_num [interiorRate]

/-- `DomainsTest.Biology.MultipoolFalsePositive.triangleInteriorPosterior` computes the
posterior for the triangle multipool at infection probability `1/4`. -/
private theorem triangleInteriorPosterior :
    (cond (setBernoulli (Set.univ : Set (Fin 3)) interiorRate)
      (declaredPositive pools 0)).real {s | (0 : Fin 3) ∉ s} = 3 / 19 := by
  have h := (falsePositiveProbability_le 3 2 2 3 pools interiorRate 0
    (by decide) multipool).2.2.1 (positive_mass interiorRate (by norm_num [interiorRate]))
  convert h using 1; norm_num [interiorRate]

example : (cond (setBernoulli (Set.univ : Set (Fin 3)) interiorRate)
    (declaredPositive pools 0)).real {s | (0 : Fin 3) ∉ s} ≤ 1 / 5 := by
  apply (falsePositiveProbability_le 3 2 2 3 pools interiorRate 0
    (by decide) multipool).2.2.2 (1 / 5) (by norm_num) (by norm_num [interiorRate])
    (by norm_num [interiorRate]) (by norm_num) (by norm_num)
  norm_num [interiorRate]
  apply (div_le_iff_of_neg (Real.log_neg (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1))).2
  have h : Real.log ((1 / 4 : ℝ) ^ 2) ≤ Real.log ((1 / 4) * (1 / 3)) :=
    Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_mul (by norm_num : (1 / 4 : ℝ) ≠ 0)
    (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
  simpa only [Nat.cast_ofNat, one_div, Real.log_inv, mul_neg, ← neg_add,
    neg_le_neg_iff, add_comm] using h

end DomainsTest.Biology.MultipoolFalsePositive
