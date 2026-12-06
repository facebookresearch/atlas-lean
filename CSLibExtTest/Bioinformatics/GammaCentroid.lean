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
* For `α = (1, 3, 2, 1)`, `γ = (α₁ + α₄) / (α₂ + α₃) = 2/5`, whose threshold `5/7` is above every
  marginal: the gain `TP + 3 TN - 2 FP - FN` has expected value `12/5` at `(0, 0, 0)` and `23/10`
  at `(0, 0, 1)` (computed directly), and its maximum expected gain estimator over
  `exclusionSpace F` is exactly `(0, 0, 0)`. The swapped ratio `(α₁ + α₃) / (α₂ + α₄) = 3/4` would
  give `(0, 0, 1)` instead, so the example tells the two apart.
* Coordinates below the threshold are excluded: `p₁ = 2/5 < 1/2`, so every `1`-centroid estimator
  has `y₁ = 0`; `p₀ = 11/20 < 2/3`, so every `1/2`-centroid estimator has `y₀ = 0`.
* `gammaCentroid_characterization` applied to this posterior: the delta-gain estimator, the
  reduction for `α = (1, 3, 2, 1)`, the marginal formula, the exclusion clause and item 3; and its
  Hamming clause, with expected Hamming losses `23/20` at `(1, 0, 1)`, the `1`-centroid estimator,
  and `29/20` at `(0, 1, 1)`.
* Boundary: on one coordinate with `π = 1/2` on each of `(1)` and `(0)`, the marginal is `1/2`,
  equal to the threshold for `γ = 1`, and both vectors are `1`-centroid estimators: the uniqueness
  clause needs its hypothesis.
-/

open scoped Finset

namespace Cslib.Bioinformatics.GammaCentroid.Test

/-- The first vector, `(1, 0, 1)`. -/
def a : Fin 3 → Bool := ![true, false, true]

/-- The second vector, `(0, 1, 1)`. -/
def b : Fin 3 → Bool := ![false, true, true]

/-- The third vector, `(1, 0, 0)`. -/
def c : Fin 3 → Bool := ![true, false, false]

/-- The fourth vector, `(0, 0, 0)`. -/
def d : Fin 3 → Bool := ![false, false, false]

/-- The example posterior on the binary vectors of length `3`. -/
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
theorem isGammaCentroidEstimator_one_a : IsGammaCentroidEstimator π 1 (exclusionSpace F) a := by
  rw [← consensus_one]
  exact isGammaCentroidEstimator_consensus π sum_π (by norm_num) consensus_one_mem

theorem eq_a_of_one {y : Fin 3 → Bool} (hy : IsGammaCentroidEstimator π 1 (exclusionSpace F) y) :
    y = a := by
  rw [← consensus_one]
  exact eq_consensus_of_isGammaCentroidEstimator π sum_π (by norm_num) consensus_one_mem
    marginal_ne_half hy

-- `(0, 0, 1)` is a `1/2`-centroid estimator over `exclusionSpace F`, and the only one.
theorem isGammaCentroidEstimator_half :
    IsGammaCentroidEstimator π (1 / 2) (exclusionSpace F) ![false, false, true] := by
  rw [← consensus_half]
  exact isGammaCentroidEstimator_consensus π sum_π (by norm_num) consensus_half_mem

theorem eq_of_half {y : Fin 3 → Bool}
    (hy : IsGammaCentroidEstimator π (1 / 2) (exclusionSpace F) y) :
    y = ![false, false, true] := by
  rw [← consensus_half]
  exact eq_consensus_of_isGammaCentroidEstimator π sum_π (by norm_num) consensus_half_mem
    marginal_ne_twoThirds hy

-- Non-estimators: `(0, 1, 1)` and `(1, 0, 1)` lie in `exclusionSpace F`, but the first is no
-- `1`-centroid estimator and the second no `1/2`-centroid estimator.
example : b ∈ exclusionSpace F ∧ ¬IsGammaCentroidEstimator π 1 (exclusionSpace F) b := by
  refine ⟨by simp [mem_exclusionSpace_F, b], fun h => ?_⟩
  have := congrFun (eq_a_of_one h) 0
  simp [a, b] at this

example : a ∈ exclusionSpace F ∧ ¬IsGammaCentroidEstimator π (1 / 2) (exclusionSpace F) a := by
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

example {y : Fin 3 → Bool} (hy : IsGammaCentroidEstimator π 1 (exclusionSpace F) y) :
    y 1 = false :=
  eq_false_of_isGammaCentroidEstimator π sum_π update_mem (by norm_num) hy
    (by norm_num [marginal_one])

example {y : Fin 3 → Bool} (hy : IsGammaCentroidEstimator π (1 / 2) (exclusionSpace F) y) :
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

-- The marginal formula gives the same value at `(0, 1, 1)`: `(-1/5 + 2/5) + 27/20` (at `(1, 0, 1)`
-- through the characterization below).
example : expectedGain π (gammaGain 1) b = 31 / 20 := by
  rw [expectedGain_gammaGain π sum_π, Fin.sum_univ_three, Finset.sum_filter, Fin.sum_univ_three,
    marginal_zero, marginal_one, marginal_two]
  norm_num [b]

/-! ### Linear combinations of TP, TN, FP and FN -/

/-- The gain `TP + 3 TN - 2 FP - FN`, the case `α = (1, 3, 2, 1)`. -/
noncomputable def gain1321 (θ y : Fin 3 → Bool) : ℝ :=
  1 * truePositives θ y + 3 * trueNegatives θ y - 2 * falsePositives θ y -
    1 * falseNegatives θ y

-- Its expected values `12/5` at `(0, 0, 0)` and `23/10` at `(0, 0, 1)`: the gains are
-- `1, 1, 5, 9` and `3, 3, 0, 4` against `a, b, c, d`.
example : expectedGain π gain1321 d = 12 / 5 := by
  rw [expectedGain, sum_eq _ fun θ h => by simp [h], π_a, π_b, π_c, π_d]
  simp only [gain1321]
  rw [show truePositives a d = 0 by decide, show trueNegatives a d = 1 by decide,
    show falsePositives a d = 0 by decide, show falseNegatives a d = 2 by decide,
    show truePositives b d = 0 by decide, show trueNegatives b d = 1 by decide,
    show falsePositives b d = 0 by decide, show falseNegatives b d = 2 by decide,
    show truePositives c d = 0 by decide, show trueNegatives c d = 2 by decide,
    show falsePositives c d = 0 by decide, show falseNegatives c d = 1 by decide,
    show truePositives d d = 0 by decide, show trueNegatives d d = 3 by decide,
    show falsePositives d d = 0 by decide, show falseNegatives d d = 0 by decide]
  norm_num

example : expectedGain π gain1321 ![false, false, true] = 23 / 10 := by
  rw [expectedGain, sum_eq _ fun θ h => by simp [h], π_a, π_b, π_c, π_d]
  simp only [gain1321]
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

-- For `γ = 2/5` the threshold is `5/7`, above every marginal, and for `γ = 3/4` it is `4/7`,
-- below `p₂ = 7/10` only.
theorem consensus_twoFifths : consensus π (2 / 5) = d := by
  funext i
  fin_cases i <;> norm_num [consensus, marginal_zero, marginal_one, marginal_two, d]

theorem marginal_ne_fiveSevenths : ∀ i, marginal π i ≠ 1 / (2 / 5 + 1) := by
  intro i
  fin_cases i <;> norm_num [marginal_zero, marginal_one, marginal_two]

theorem consensus_threeFourths : consensus π (3 / 4) = ![false, false, true] := by
  funext i
  fin_cases i <;> norm_num [consensus, marginal_zero, marginal_one, marginal_two]

theorem marginal_ne_fourSevenths : ∀ i, marginal π i ≠ 1 / (3 / 4 + 1) := by
  intro i
  fin_cases i <;> norm_num [marginal_zero, marginal_one, marginal_two]

-- `γ = (1 + 1) / (3 + 2) = 2/5`, so the maximum expected gain estimators for
-- `TP + 3 TN - 2 FP - FN` over `exclusionSpace F` are the `2/5`-centroid estimators: exactly
-- `(0, 0, 0)`.
theorem isMaximumExpectedGainEstimator_gain1321_iff (y : Fin 3 → Bool) :
    IsMaximumExpectedGainEstimator π gain1321 (exclusionSpace F) y ↔ y = d := by
  have h := isMaximumExpectedGainEstimator_linearGain_iff π (exclusionSpace F)
    (α₁ := 1) (α₂ := 3) (α₃ := 2) (α₄ := 1) (by norm_num) y
  rw [show ((1 : ℝ) + 1) / (3 + 2) = 2 / 5 by norm_num] at h
  rw [show gain1321 = fun θ y => (1 : ℝ) * truePositives θ y + 3 * trueNegatives θ y -
      2 * falsePositives θ y - 1 * falseNegatives θ y from rfl, h]
  have hmem : consensus π (2 / 5) ∈ exclusionSpace F :=
    consensus_mem_exclusionSpace π π_nonneg sum_π π_supp (by norm_num) (by norm_num)
  constructor
  · intro hy
    rw [← consensus_twoFifths]
    exact eq_consensus_of_isGammaCentroidEstimator π sum_π (by norm_num) hmem
      marginal_ne_fiveSevenths hy
  · rintro rfl
    rw [← consensus_twoFifths]
    exact isGammaCentroidEstimator_consensus π sum_π (by norm_num) hmem

-- With the swapped ratio `(α₁ + α₃) / (α₂ + α₄) = 3/4` the answer would differ: `(0, 0, 0)` is no
-- `3/4`-centroid estimator, as the only one is `(0, 0, 1)`.
example : ¬IsGammaCentroidEstimator π (3 / 4) (exclusionSpace F) d := by
  intro h
  have hmem : consensus π (3 / 4) ∈ exclusionSpace F :=
    consensus_mem_exclusionSpace π π_nonneg sum_π π_supp (by norm_num) (by norm_num)
  have := congrFun (eq_consensus_of_isGammaCentroidEstimator π sum_π (by norm_num) hmem
    marginal_ne_fourSevenths h) 2
  rw [consensus_threeFourths] at this
  simp [d] at this

/-! ### The characterization on the example -/

-- Item 0: the delta-gain estimator `(0, 1, 1)` maximizes `π` over `exclusionSpace F`.
example : IsMaximumExpectedGainEstimator π (fun θ y => if θ = y then 1 else 0)
    (exclusionSpace F) b := by
  rw [(gammaCentroid_characterization π_nonneg sum_π (exclusionSpace F)).1 b, isMaxOn_iff]
  refine ⟨by simp [mem_exclusionSpace_F, b], fun z _ => ?_⟩
  rw [π_b]
  unfold π
  split_ifs <;> norm_num

-- The Hamming clause: the expected Hamming losses are `23/20` at `(1, 0, 1)` and `29/20` at
-- `(0, 1, 1)`, at Hamming distances `0, 2, 1, 2` and `2, 0, 3, 2` from `a, b, c, d`.
theorem expectedHamming_a : ∑ θ, π θ * (hammingDist θ a : ℝ) = 23 / 20 := by
  rw [sum_eq _ fun θ h => by simp [h], π_a, π_b, π_c, π_d]
  rw [show hammingDist a a = 0 by decide, show hammingDist b a = 2 by decide,
    show hammingDist c a = 1 by decide, show hammingDist d a = 2 by decide]
  norm_num

theorem expectedHamming_b : ∑ θ, π θ * (hammingDist θ b : ℝ) = 29 / 20 := by
  rw [sum_eq _ fun θ h => by simp [h], π_a, π_b, π_c, π_d]
  rw [show hammingDist a b = 2 by decide, show hammingDist b b = 0 by decide,
    show hammingDist c b = 3 by decide, show hammingDist d b = 2 by decide]
  norm_num

-- The `1`-centroid estimator `(1, 0, 1)` minimizes the expected Hamming loss over
-- `exclusionSpace F`.
example : IsMinOn (fun z => ∑ θ, π θ * (hammingDist θ z : ℝ)) (exclusionSpace F) a :=
  (((gammaCentroid_characterization π_nonneg sum_π (exclusionSpace F)).2.2.2.1 a).mp
    isGammaCentroidEstimator_one_a).2

-- Conversely, `(0, 1, 1)` does not minimize it (`29/20 > 23/20`), so it is no `1`-centroid
-- estimator.
example : ¬IsGammaCentroidEstimator π 1 (exclusionSpace F) b := by
  rw [(gammaCentroid_characterization π_nonneg sum_π (exclusionSpace F)).2.2.2.1 b, isMinOn_iff]
  rintro ⟨-, h⟩
  have hle : ∑ θ, π θ * (hammingDist θ b : ℝ) ≤ ∑ θ, π θ * (hammingDist θ a : ℝ) :=
    h a (by simp [mem_exclusionSpace_F, a])
  rw [expectedHamming_a, expectedHamming_b] at hle
  norm_num at hle

-- Item 1 for `α = (1, 3, 2, 1)`.
example : IsMaximumExpectedGainEstimator π gain1321 (exclusionSpace F) d ↔
    IsGammaCentroidEstimator π (2 / 5) (exclusionSpace F) d := by
  have h := (gammaCentroid_characterization π_nonneg sum_π (exclusionSpace F)).2.2.2.2.1
    1 3 2 1 one_pos (by norm_num) (by norm_num) one_pos d
  rwa [show ((1 : ℝ) + 1) / (3 + 2) = 2 / 5 by norm_num] at h

-- Item 2: the marginal formula at `(1, 0, 1)` for `γ = 1`, `(1/10 + 2/5) + 27/20 = 37/20`.
example : expectedGain π (gammaGain 1) a = 37 / 20 := by
  rw [(gammaCentroid_characterization π_nonneg sum_π (exclusionSpace F)).2.2.2.2.2.1 1 a,
    Fin.sum_univ_three, Finset.sum_filter, Fin.sum_univ_three, marginal_zero, marginal_one,
    marginal_two]
  norm_num [a]

-- Item 2, exclusion: every `1`-centroid estimator has `y₁ = 0`, as `p₁ = 2/5 < 1/2`.
example {y : Fin 3 → Bool} (hy : IsGammaCentroidEstimator π 1 (exclusionSpace F) y) :
    y 1 = false :=
  (gammaCentroid_characterization π_nonneg sum_π (exclusionSpace F)).2.2.2.2.2.2.2.1 1 one_pos
    update_mem y hy 1 (by norm_num [marginal_one])

-- Item 3 for `γ = 1`: the consensus estimator `(1, 0, 1)` lies in `exclusionSpace F` and is its
-- only `1`-centroid estimator.
example : a ∈ exclusionSpace F ∧ IsGammaCentroidEstimator π 1 (exclusionSpace F) a ∧
    ∀ y, IsGammaCentroidEstimator π 1 (exclusionSpace F) y → y = a := by
  obtain ⟨hmem, hest, huniq⟩ :=
    (gammaCentroid_characterization π_nonneg sum_π (exclusionSpace F)).2.2.2.2.2.2.2.2 F π_supp
      1 one_pos le_rfl
  rw [consensus_one] at hmem hest huniq
  exact ⟨hmem, hest, huniq marginal_ne_half⟩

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
example : IsGammaCentroidEstimator πhalf 1 Set.univ ![true] ∧
    IsGammaCentroidEstimator πhalf 1 Set.univ ![false] ∧ consensus πhalf 1 = ![false] := by
  have hall (y : Fin 1 → Bool) : IsGammaCentroidEstimator πhalf 1 Set.univ y := by
    rw [isGammaCentroidEstimator_iff_isMaxOn πhalf sum_πhalf _ (by norm_num), isMaxOn_iff]
    refine ⟨Set.mem_univ _, fun z _ => ?_⟩
    rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_one, Fin.sum_univ_one, marginal_πhalf]
    norm_num
  refine ⟨hall _, hall _, ?_⟩
  funext i
  fin_cases i
  norm_num [consensus, marginal_πhalf]

end Cslib.Bioinformatics.GammaCentroid.Test
