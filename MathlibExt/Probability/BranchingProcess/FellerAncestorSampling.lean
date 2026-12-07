/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import MathlibExt.Probability.IIDRepeatProbability
import Mathlib.Basic.ENNReal.BigOperators

/-!
# Sampling from a fixed number of Feller families

The population ancestor count is fixed to `l + 1`. Given the terminal family masses, sampling
an individual amounts to drawing its family label with probability proportional to its mass.
The sample ancestor count is the number of distinct labels among independent draws.
-/

@[expose] public section

namespace MathlibExt.Probability.FellerGenealogy

open scoped ENNReal NNReal

/-- Total terminal mass of a nonempty collection of families. -/
public noncomputable def totalFamilyMass {l : ℕ} (mass : Fin (l + 1) → ℝ≥0) : ℝ≥0 :=
  ∑ i, mass i

/-- Conditional sampling weight of family `i`, proportional to its terminal mass. At total
mass zero the model uses a point mass on family `0`; the positive-rate exponential model uses
this fallback only on a null set. -/
public noncomputable def ancestorSamplingWeight {l : ℕ}
    (mass : Fin (l + 1) → ℝ≥0) (i : Fin (l + 1)) : ℝ≥0 :=
  if totalFamilyMass mass = 0 then if i = 0 then 1 else 0 else mass i / totalFamilyMass mass

/-- Sampling weights sum to one, including for the zero-mass fallback. -/
public theorem sum_ancestorSamplingWeight {l : ℕ} (mass : Fin (l + 1) → ℝ≥0) :
    ∑ i, ancestorSamplingWeight mass i = 1 := by
  by_cases h : totalFamilyMass mass = 0
  · simp [ancestorSamplingWeight, h]
  · simp only [ancestorSamplingWeight, h, if_false, div_eq_mul_inv, ← Finset.sum_mul]
    change totalFamilyMass mass * (totalFamilyMass mass)⁻¹ = 1
    exact mul_inv_cancel₀ h

/-- The law of one sampled family label, concentrated on label `0` when total mass is zero. -/
public noncomputable def ancestorSamplingPMF {l : ℕ} (mass : Fin (l + 1) → ℝ≥0) :
    PMF (Fin (l + 1)) :=
  PMF.ofFintype (fun i => (ancestorSamplingWeight mass i : ℝ≥0∞)) (by
    rw [← ENNReal.ofNNReal_finsetSum, sum_ancestorSamplingWeight, ENNReal.coe_one])

@[simp]
public theorem ancestorSamplingPMF_apply {l : ℕ} (mass : Fin (l + 1) → ℝ≥0)
    (i : Fin (l + 1)) : ancestorSamplingPMF mass i = (ancestorSamplingWeight mass i : ℝ≥0∞) :=
  PMF.ofFintype_apply _ _

/-- Number of distinct families represented by the sample. Repeated draws from the same family
count once. -/
public def sampledAncestorCount {l n : ℕ} (label : Fin n → Fin (l + 1)) : ℕ :=
  (Finset.univ.image label).card

/-- Given the family masses, the probability of representing exactly `k` families in `n`
independent draws from the law of one sampled family. -/
public noncomputable def sampledAncestorCountWeight {l : ℕ}
    (mass : Fin (l + 1) → ℝ≥0) (n k : ℕ) : ℝ≥0∞ :=
  ((ancestorSamplingPMF mass).iidTuple n).toOuterMeasure {label | sampledAncestorCount label = k}

/-- Evaluate the count event by summing the masses of its ordered tuples. -/
public theorem sampledAncestorCountWeight_eq_sum {l : ℕ}
    (mass : Fin (l + 1) → ℝ≥0) (n k : ℕ) :
    sampledAncestorCountWeight mass n k =
      ∑ label : Fin n → Fin (l + 1),
        if sampledAncestorCount label = k then
          ∏ j, (ancestorSamplingWeight mass (label j) : ℝ≥0∞)
        else 0 := by
  classical
  rw [sampledAncestorCountWeight, PMF.toOuterMeasure_apply_fintype]
  refine Finset.sum_congr rfl fun label _ => ?_
  by_cases h : sampledAncestorCount label = k <;> simp [Set.indicator, h]

/-- There cannot be more represented families than there are draws. -/
public theorem sampledAncestorCountWeight_eq_zero_of_lt {l n k : ℕ}
    (mass : Fin (l + 1) → ℝ≥0) (h : n < k) : sampledAncestorCountWeight mass n k = 0 := by
  rw [sampledAncestorCountWeight_eq_sum]
  refine Finset.sum_eq_zero fun label _ => ?_
  have hcard : sampledAncestorCount label ≤ n := calc
    sampledAncestorCount label ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
    _ = n := by simp
  simp [ne_of_lt (hcard.trans_lt h)]

/-- The closed probability in Burden–Griffiths equation (7) for a positive population ancestor
count `l`, sample size `n` and sample ancestor count `k`. Its source domain is `0 < l`, `0 < n`
and `1 ≤ k ≤ l`; the expression uses the ordinary totalized real division outside it.

Source: C. J. Burden and R. C. Griffiths, *The Feller diffusion conditioned on a single ancestral
founder*, <https://arxiv.org/abs/2504.19428v3>, Lemma 1 and equation (7). -/
public noncomputable def fellerAncestorCountProbability (l n k : ℕ) : ℝ :=
  (l.choose k : ℝ) * (n.factorial : ℝ) * ((n - 1).choose (k - 1) : ℝ) /
    (l.ascFactorial n : ℝ)

end MathlibExt.Probability.FellerGenealogy
