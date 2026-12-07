/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.ENNReal.Basic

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

/-- Number of distinct families represented by the sample. Repeated draws from the same family
count once. -/
public def sampledAncestorCount {l n : ℕ} (label : Fin n → Fin (l + 1)) : ℕ :=
  (Finset.univ.image label).card

/-- Given the family masses, the probability of representing exactly `k` families in `n`
independent draws. Sum the product weights of the ordered label sequences with that count. -/
public noncomputable def sampledAncestorCountWeight {l : ℕ}
    (mass : Fin (l + 1) → ℝ≥0) (n k : ℕ) : ℝ≥0∞ :=
  ∑ label : Fin n → Fin (l + 1),
    if sampledAncestorCount label = k then ∏ j, (ancestorSamplingWeight mass (label j) : ℝ≥0∞)
    else 0

/-- The closed probability in Burden–Griffiths equation (7) for a positive population ancestor
count `l`, sample size `n` and sample ancestor count `k`. Its source domain is `0 < l`, `0 < n`
and `1 ≤ k ≤ l`; the expression uses the ordinary totalized real division outside it.

Source: C. J. Burden and R. C. Griffiths, *The Feller diffusion conditioned on a single ancestral
founder*, <https://arxiv.org/abs/2504.19428v3>, Lemma 1 and equation (7). -/
public noncomputable def fellerAncestorCountProbability (l n k : ℕ) : ℝ :=
  (l.choose k : ℝ) * (n.factorial : ℝ) * ((n - 1).choose (k - 1) : ℝ) /
    (l.ascFactorial n : ℝ)

end MathlibExt.Probability.FellerGenealogy
