/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.GammaCentroid
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# γ-centroid estimator tests

A posterior on four binary vectors of length `3`, all with at most one `1` among the coordinates
`0` and `1` (the exclusion family `F = {{0, 1}}`):

| `θ`         | `π(θ)`  |
| ----------- | ------- |
| `(1, 0, 1)` | `3/10`  |
| `(0, 1, 1)` | `2/5`   |
| `(1, 0, 0)` | `1/4`   |
| `(0, 0, 0)` | `1/20`  |

Its marginals are `p = (11/20, 2/5, 7/10)`. For `γ = 1` the threshold `1 / (γ + 1)` is `1/2` and
the consensus estimator is `(1, 0, 1)`; for `γ = 1/2` it is `2/3` and the consensus estimator is
`(0, 0, 1)`. No marginal equals either threshold, so each consensus estimator is the only
γ-centroid estimator over `exclusionSpace F`.

* The Bayesian maximum likelihood estimator (delta gain) is `(0, 1, 1)`, the vector of largest
  posterior weight `2/5`, and it is not a `1`-centroid estimator: the expected numbers of correct
  coordinates are `37/20` at `(1, 0, 1)` against `31/20` at `(0, 1, 1)`, computed directly and from
  the marginal formula.
* For `α = (1, 3, 1, 1)`, `γ = (α₁ + α₄) / (α₂ + α₃) = 1/2`: the gain `TP + 3 TN - FP - FN` has
  expected value `13/5` at `(0, 0, 1)` and `19/10` at `(1, 0, 1)` (computed directly), and its
  maximum expected gain estimator over `exclusionSpace F` is exactly `(0, 0, 1)`.
* Coordinates below the threshold are excluded: `p₁ = 2/5 < 1/2`, so every `1`-centroid estimator
  has `y₁ = 0`; `p₀ = 11/20 < 2/3`, so every `1/2`-centroid estimator has `y₀ = 0`.
* Boundary: on one coordinate with `π = 1/2` on each of `(1)` and `(0)`, the marginal is `1/2`,
  equal to the threshold for `γ = 1`, and both vectors are `1`-centroid estimators: the uniqueness
  clause needs its hypothesis.
-/

open scoped Finset

namespace Cslib.Bioinformatics.GammaCentroid.Test

/-- The first structure, `(1, 0, 1)`. -/
def a : Fin 3 → Bool := ![true, false, true]

/-- The second structure, `(0, 1, 1)`. -/
def b : Fin 3 → Bool := ![false, true, true]

/-- The third structure, `(1, 0, 0)`. -/
def c : Fin 3 → Bool := ![true, false, false]

/-- The fourth structure, `(0, 0, 0)`. -/
def d : Fin 3 → Bool := ![false, false, false]

/-- The example posterior. -/
noncomputable def π (θ : Fin 3 → Bool) : ℝ :=
  if θ = a then 3 / 10 else if θ = b then 2 / 5 else if θ = c then 1 / 4 else
    if θ = d then 1 / 20 else 0

/-- The exclusion family: coordinates `0` and `1` are never both `1`. -/
def F : Set (Set (Fin 3)) := {{0, 1}}

theorem π_a : π a = 3 / 10 := by simp [π]

theorem π_b : π b = 2 / 5 := by simp [π, show b ≠ a by decide]

theorem π_c : π c = 1 / 4 := by simp [π, show c ≠ a by decide, show c ≠ b by decide]

theorem π_d : π d = 1 / 20 := by
  simp [π, show d ≠ a by decide, show d ≠ b by decide, show d ≠ c by decide]

theorem π_eq_zero (θ : Fin 3 → Bool) (h : θ ∉ ({a, b, c, d} : Finset (Fin 3 → Bool))) :
    π θ = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
  simp [π, h.1, h.2.1, h.2.2.1, h.2.2.2]

/-- A sum over all binary vectors of a function that vanishes off the support of `π`. -/
theorem sum_eq (f : (Fin 3 → Bool) → ℝ) (hf : ∀ θ, π θ = 0 → f θ = 0) :
    ∑ θ, f θ = f a + f b + f c + f d := by
  rw [← Finset.sum_subset (Finset.subset_univ {a, b, c, d})
    (fun θ _ hθ => hf θ (π_eq_zero θ hθ))]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  ring

theorem π_nonneg : ∀ θ, 0 ≤ π θ := by
  intro θ
  unfold π
  split_ifs <;> norm_num

theorem sum_π : ∑ θ, π θ = 1 := by
  rw [sum_eq π fun _ h => h, π_a, π_b, π_c, π_d]
  norm_num

theorem mem_exclusionSpace_F (θ : Fin 3 → Bool) :
    θ ∈ exclusionSpace F ↔ ¬(θ 0 = true ∧ θ 1 = true) := by
  constructor
  · rintro h ⟨h0, h1⟩
    exact absurd (h {0, 1} rfl 0 (by simp) 1 (by simp) h0 h1) (by decide)
  · rintro h S hS i hi j hj hθi hθj
    simp only [F, Set.mem_singleton_iff] at hS
    subst hS
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp_all

-- The posterior is supported on `exclusionSpace F`, and that space is not everything.
theorem π_supp : ∀ θ, θ ∉ exclusionSpace F → π θ = 0 := by
  intro θ hθ
  rw [mem_exclusionSpace_F, not_not] at hθ
  apply π_eq_zero
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro (rfl | rfl | rfl | rfl) <;> simp [a, b, c, d] at hθ

example : ![true, true, false] ∉ exclusionSpace F := by simp [mem_exclusionSpace_F]

/-! ### Marginals, thresholds and consensus estimators -/

theorem marginal_zero : marginal π 0 = 11 / 20 := by
  rw [marginal, Finset.sum_filter, sum_eq _ fun θ h => by simp [h], π_a, π_b, π_c, π_d]
  norm_num [a, b, c, d]

theorem marginal_one : marginal π 1 = 2 / 5 := by
  rw [marginal, Finset.sum_filter, sum_eq _ fun θ h => by simp [h], π_a, π_b, π_c, π_d]
  norm_num [a, b, c, d]

theorem marginal_two : marginal π 2 = 7 / 10 := by
  rw [marginal, Finset.sum_filter, sum_eq _ fun θ h => by simp [h], π_a, π_b, π_c, π_d]
  norm_num [a, b, c, d]

-- The thresholds `1 / (γ + 1)` for `γ = 1` and `γ = 1/2`.
example : (1 : ℝ) / (1 + 1) = 1 / 2 := by norm_num

example : (1 : ℝ) / (1 / 2 + 1) = 2 / 3 := by norm_num

theorem consensus_one : consensus π 1 = a := by
  funext i
  fin_cases i <;> norm_num [consensus, marginal_zero, marginal_one, marginal_two, a]

theorem consensus_half : consensus π (1 / 2) = ![false, false, true] := by
  funext i
  fin_cases i <;> norm_num [consensus, marginal_zero, marginal_one, marginal_two]

theorem marginal_ne_half : ∀ i, marginal π i ≠ 1 / (1 + 1) := by
  intro i
  fin_cases i <;> norm_num [marginal_zero, marginal_one, marginal_two]

theorem marginal_ne_twoThirds : ∀ i, marginal π i ≠ 1 / (1 / 2 + 1) := by
  intro i
  fin_cases i <;> norm_num [marginal_zero, marginal_one, marginal_two]

/-! ### The thresholding theorem on the example -/

theorem consensus_one_mem : consensus π 1 ∈ exclusionSpace F :=
  consensus_mem_exclusionSpace π π_nonneg sum_π π_supp zero_le_one le_rfl

theorem consensus_half_mem : consensus π (1 / 2) ∈ exclusionSpace F :=
  consensus_mem_exclusionSpace π π_nonneg sum_π π_supp (by norm_num) (by norm_num)

-- `(1, 0, 1)` is a `1`-centroid estimator over `exclusionSpace F`, and the only one.
example : IsGammaCentroidEstimator π (exclusionSpace F) 1 a := by
  rw [← consensus_one]
  exact isGammaCentroidEstimator_consensus π sum_π (by norm_num) consensus_one_mem

theorem eq_a_of_one {y : Fin 3 → Bool} (hy : IsGammaCentroidEstimator π (exclusionSpace F) 1 y) :
    y = a := by
  rw [← consensus_one]
  exact eq_consensus_of_isGammaCentroidEstimator π sum_π (by norm_num) consensus_one_mem
    marginal_ne_half hy

-- `(0, 0, 1)` is a `1/2`-centroid estimator over `exclusionSpace F`, and the only one.
theorem isGammaCentroidEstimator_half :
    IsGammaCentroidEstimator π (exclusionSpace F) (1 / 2) ![false, false, true] := by
  rw [← consensus_half]
  exact isGammaCentroidEstimator_consensus π sum_π (by norm_num) consensus_half_mem

theorem eq_of_half {y : Fin 3 → Bool}
    (hy : IsGammaCentroidEstimator π (exclusionSpace F) (1 / 2) y) :
    y = ![false, false, true] := by
  rw [← consensus_half]
  exact eq_consensus_of_isGammaCentroidEstimator π sum_π (by norm_num) consensus_half_mem
    marginal_ne_twoThirds hy

-- Non-estimators: `(0, 1, 1)` and `(1, 0, 1)` lie in `exclusionSpace F`, but the first is no
-- `1`-centroid estimator and the second no `1/2`-centroid estimator.
example : b ∈ exclusionSpace F ∧ ¬IsGammaCentroidEstimator π (exclusionSpace F) 1 b := by
  refine ⟨by simp [mem_exclusionSpace_F, b], fun h => ?_⟩
  have := congrFun (eq_a_of_one h) 0
  simp [a, b] at this

example : a ∈ exclusionSpace F ∧ ¬IsGammaCentroidEstimator π (exclusionSpace F) (1 / 2) a := by
  refine ⟨by simp [mem_exclusionSpace_F, a], fun h => ?_⟩
  have := congrFun (eq_of_half h) 0
  simp [a] at this

-- Exclusion below the threshold, from the closure of `exclusionSpace F` under switching a
-- coordinate from `1` to `0`: `p₁ = 2/5 < 1/2` and `p₀ = 11/20 < 2/3`.
theorem update_mem (z : Fin 3 → Bool) (hz : z ∈ exclusionSpace F) (i : Fin 3) :
    Function.update z i false ∈ exclusionSpace F := by
  intro S hS j hj k hk hzj hzk
  refine hz S hS j hj k hk ?_ ?_
  · by_cases h : j = i
    · subst h
      simp at hzj
    · simpa [Function.update_of_ne h] using hzj
  · by_cases h : k = i
    · subst h
      simp at hzk
    · simpa [Function.update_of_ne h] using hzk

example {y : Fin 3 → Bool} (hy : IsGammaCentroidEstimator π (exclusionSpace F) 1 y) :
    y 1 = false :=
  eq_false_of_isGammaCentroidEstimator π sum_π update_mem (by norm_num) hy
    (by norm_num [marginal_one])

example {y : Fin 3 → Bool} (hy : IsGammaCentroidEstimator π (exclusionSpace F) (1 / 2) y) :
    y 0 = false :=
  eq_false_of_isGammaCentroidEstimator π sum_π update_mem (by norm_num) hy
    (by norm_num [marginal_zero])

/-! ### Expected gains, directly and from the marginals -/

-- The expected number of correct coordinates, `37/20` at `(1, 0, 1)` and `31/20` at
-- `(0, 1, 1)`: the matches are `3, 1, 2, 1` and `1, 3, 0, 1` against `a, b, c, d`.
example : expectedGain π (gammaGain 1) a = 37 / 20 := by
  rw [expectedGain, sum_eq _ fun θ h => by simp [h], π_a, π_b, π_c, π_d]
  rw [gammaGain_one, gammaGain_one, gammaGain_one, gammaGain_one]
  rw [show #{i | a i = a i} = 3 by decide, show #{i | b i = a i} = 1 by decide,
    show #{i | c i = a i} = 2 by decide, show #{i | d i = a i} = 1 by decide]
  norm_num

example : expectedGain π (gammaGain 1) b = 31 / 20 := by
  rw [expectedGain, sum_eq _ fun θ h => by simp [h], π_a, π_b, π_c, π_d]
  rw [gammaGain_one, gammaGain_one, gammaGain_one, gammaGain_one]
  rw [show #{i | a i = b i} = 1 by decide, show #{i | b i = b i} = 3 by decide,
    show #{i | c i = b i} = 0 by decide, show #{i | d i = b i} = 1 by decide]
  norm_num

-- The marginal formula gives the same values: `(1/10 + 2/5) + 27/20` and `(-1/5 + 2/5) + 27/20`.
example : expectedGain π (gammaGain 1) a = 37 / 20 := by
  rw [expectedGain_gammaGain π sum_π, Fin.sum_univ_three, Finset.sum_filter, Fin.sum_univ_three,
    marginal_zero, marginal_one, marginal_two]
  norm_num [a]

example : expectedGain π (gammaGain 1) b = 31 / 20 := by
  rw [expectedGain_gammaGain π sum_π, Fin.sum_univ_three, Finset.sum_filter, Fin.sum_univ_three,
    marginal_zero, marginal_one, marginal_two]
  norm_num [b]

-- The Bayesian maximum likelihood estimator `(0, 1, 1)` maximizes `π` over `exclusionSpace F`,
-- so it is the maximum expected gain estimator for the delta gain; it is no `1`-centroid
-- estimator (above).
example : IsMaximumExpectedGainEstimator π (fun θ y => if θ = y then 1 else 0)
    (exclusionSpace F) b := by
  rw [isMaximumExpectedGainEstimator_delta_iff, isMaxOn_iff]
  refine ⟨by simp [mem_exclusionSpace_F, b], fun z _ => ?_⟩
  rw [π_b]
  unfold π
  split_ifs <;> norm_num

/-! ### Linear combinations of TP, TN, FP and FN -/

/-- The gain `TP + 3 TN - FP - FN`, the case `α = (1, 3, 1, 1)`. -/
noncomputable def gain1311 (θ y : Fin 3 → Bool) : ℝ :=
  1 * truePositives θ y + 3 * trueNegatives θ y - 1 * falsePositives θ y -
    1 * falseNegatives θ y

-- Its expected values `13/5` at `(0, 0, 1)` and `19/10` at `(1, 0, 1)`: the gains are
-- `3, 3, 1, 5` and `5, -1, 3, 1` against `a, b, c, d`.
example : expectedGain π gain1311 ![false, false, true] = 13 / 5 := by
  rw [expectedGain, sum_eq _ fun θ h => by simp [h], π_a, π_b, π_c, π_d]
  simp only [gain1311]
  rw [show truePositives a ![false, false, true] = 1 by decide,
    show trueNegatives a ![false, false, true] = 1 by decide,
    show falsePositives a ![false, false, true] = 0 by decide,
    show falseNegatives a ![false, false, true] = 1 by decide,
    show truePositives b ![false, false, true] = 1 by decide,
    show trueNegatives b ![false, false, true] = 1 by decide,
    show falsePositives b ![false, false, true] = 0 by decide,
    show falseNegatives b ![false, false, true] = 1 by decide,
    show truePositives c ![false, false, true] = 0 by decide,
    show trueNegatives c ![false, false, true] = 1 by decide,
    show falsePositives c ![false, false, true] = 1 by decide,
    show falseNegatives c ![false, false, true] = 1 by decide,
    show truePositives d ![false, false, true] = 0 by decide,
    show trueNegatives d ![false, false, true] = 2 by decide,
    show falsePositives d ![false, false, true] = 1 by decide,
    show falseNegatives d ![false, false, true] = 0 by decide]
  norm_num

example : expectedGain π gain1311 a = 19 / 10 := by
  rw [expectedGain, sum_eq _ fun θ h => by simp [h], π_a, π_b, π_c, π_d]
  simp only [gain1311]
  rw [show truePositives a a = 2 by decide, show trueNegatives a a = 1 by decide,
    show falsePositives a a = 0 by decide, show falseNegatives a a = 0 by decide,
    show truePositives b a = 1 by decide, show trueNegatives b a = 0 by decide,
    show falsePositives b a = 1 by decide, show falseNegatives b a = 1 by decide,
    show truePositives c a = 1 by decide, show trueNegatives c a = 1 by decide,
    show falsePositives c a = 1 by decide, show falseNegatives c a = 0 by decide,
    show truePositives d a = 0 by decide, show trueNegatives d a = 1 by decide,
    show falsePositives d a = 2 by decide, show falseNegatives d a = 0 by decide]
  norm_num

-- `γ = (1 + 1) / (3 + 1) = 1/2`, so the maximum expected gain estimators for `TP + 3 TN - FP - FN`
-- over `exclusionSpace F` are the `1/2`-centroid estimators: exactly `(0, 0, 1)`.
theorem isMaximumExpectedGainEstimator_gain1311_iff (y : Fin 3 → Bool) :
    IsMaximumExpectedGainEstimator π gain1311 (exclusionSpace F) y ↔ y = ![false, false, true] := by
  have h := isMaximumExpectedGainEstimator_linearGain_iff π (exclusionSpace F)
    (α₁ := 1) (α₂ := 3) (α₃ := 1) (α₄ := 1) (by norm_num) y
  rw [show ((1 : ℝ) + 1) / (3 + 1) = 1 / 2 by norm_num] at h
  rw [show gain1311 = fun θ y => (1 : ℝ) * truePositives θ y + 3 * trueNegatives θ y -
      1 * falsePositives θ y - 1 * falseNegatives θ y from rfl, h]
  exact ⟨eq_of_half, fun hy => hy ▸ isGammaCentroidEstimator_half⟩

/-! ### Boundary: a marginal at the threshold -/

/-- Weight `1/2` on each binary vector of length `1`. -/
noncomputable def πhalf (_ : Fin 1 → Bool) : ℝ := 1 / 2

theorem sum_πhalf : ∑ θ, πhalf θ = 1 := by
  simp [πhalf]

theorem marginal_πhalf : marginal πhalf 0 = 1 / 2 := by
  simp only [marginal, πhalf, Finset.sum_const, nsmul_eq_mul]
  rw [show #{θ : Fin 1 → Bool | θ 0 = true} = 1 by decide]
  norm_num

-- Both binary vectors of length `1` are `1`-centroid estimators over all binary vectors: the
-- marginal `1/2` equals the threshold, and the consensus estimator `(0)` is not the only one.
example : IsGammaCentroidEstimator πhalf Set.univ 1 ![true] ∧
    IsGammaCentroidEstimator πhalf Set.univ 1 ![false] ∧ consensus πhalf 1 = ![false] := by
  have hall (y : Fin 1 → Bool) : IsGammaCentroidEstimator πhalf Set.univ 1 y := by
    rw [isGammaCentroidEstimator_iff_isMaxOn πhalf sum_πhalf _ (by norm_num), isMaxOn_iff]
    refine ⟨Set.mem_univ _, fun z _ => ?_⟩
    rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_one, Fin.sum_univ_one, marginal_πhalf]
    norm_num
  refine ⟨hall _, hall _, ?_⟩
  funext i
  fin_cases i
  norm_num [consensus, marginal_πhalf]

end Cslib.Bioinformatics.GammaCentroid.Test
