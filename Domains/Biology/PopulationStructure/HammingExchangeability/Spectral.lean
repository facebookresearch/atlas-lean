/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationStructure.HammingExchangeability.Moments
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Ring

/-! # Conditional covariance weights and the chi-square mixture -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

@[expose] public section

namespace Domains.Biology.PopulationStructure.HammingExchangeability

/-- Mismatch probability for a given pair when a column with `c` ones is uniformly
shuffled. It is the fixed unordered mismatch count divided by the number of pairs.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, §2.1, fixed-margin law and equation (5)](https://arxiv.org/abs/2109.15261v3). -/
noncomputable def pairProbability (N c : ℕ) : ℝ := (c : ℝ) * ((N : ℝ) - c) / N.choose 2

/-- Probability of one specified bit pattern on `k` distinct rows, with `l` specified
ones. The remaining `c-l` ones can be placed in `N-k` positions. Invalid downward
counts are excluded before evaluating the binomial ratio.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, §2.1, uniform law on fixed-margin fibers](https://arxiv.org/abs/2109.15261v3).

This is the finite counting formula for a marginal of that law. -/
noncomputable def patternProbability (N c k l : ℕ) : ℝ :=
  if k ≤ N ∧ l ≤ k ∧ l ≤ c then ((N - k).choose (c - l) : ℝ) / N.choose c else 0

/-- The three covariance entries of a relabeling-invariant pair vector: a diagonal
entry, an entry sharing one endpoint, and an entry with disjoint endpoints.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, §2.2 and Theorem 2.2](https://arxiv.org/abs/2109.15261v3). -/
structure PairCovariance where
  /-- One pair with itself. -/
  diagonal : ℝ
  /-- Two distinct pairs with one common index. -/
  adjacent : ℝ
  /-- Two disjoint pairs. -/
  disjoint : ℝ

/-- Conditional covariance entries for one binary column. An overlapping pair of
mismatches has patterns `100` and `011`; two disjoint mismatches have four patterns
with two ones. For fewer than four rows the last entry is unused and set to zero.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, §2.1 and Theorem 2.2](https://arxiv.org/abs/2109.15261v3).

The entries follow from the pattern counts under the uniform fixed-margin law. -/
noncomputable def columnCovariance (N c : ℕ) : PairCovariance :=
  let q := pairProbability N c
  ⟨q * (1 - q), patternProbability N c 3 1 + patternProbability N c 3 2 - q ^ 2,
    if 4 ≤ N then 4 * patternProbability N c 4 2 - q ^ 2 else 0⟩

/-- Covariance entries of the centered distance vector at scale `1/sqrt(P)` under
independent column resampling. The entries average over columns, not over rows.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, Theorem 2.2](https://arxiv.org/abs/2109.15261v3).

Independence adds the single-column covariances before division by `P`. -/
noncomputable def featureCovariance {N P : ℕ} (X : Array N P) : PairCovariance :=
  let Q := fun p => columnCovariance N (margins X p)
  ⟨(∑ p, (Q p).diagonal) / P, (∑ p, (Q p).adjacent) / P, (∑ p, (Q p).disjoint) / P⟩

/-- Covariance weight for the centered vertex-sum component of the pair space.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, Theorem 2.2, first chi-square component](https://arxiv.org/abs/2109.15261v3).

This is the covariance action on weights of the form `vᵢ+vⱼ` with zero total vertex weight. -/
def vertexWeight (N : ℕ) (C : PairCovariance) : ℝ :=
  C.diagonal + ((N : ℝ) - 4) * C.adjacent - ((N : ℝ) - 3) * C.disjoint

/-- Covariance weight for the pair component with zero incidence sum at every row.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, Theorem 2.2, second chi-square component](https://arxiv.org/abs/2109.15261v3).

Eliminating the row sums leaves the diagonal minus twice the adjacent entry plus
the disjoint entry. -/
def interactionWeight (C : PairCovariance) : ℝ := C.diagonal - 2 * C.adjacent + C.disjoint

/-- On centered pair weights, the incidence-form action has the advertised vertex
weight: the two endpoint incidence sums contribute `(N-2)` times the pair value.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, Theorem 2.2, covariance weights](https://arxiv.org/abs/2109.15261v3).

This algebraic calculation follows from grouping equal, adjacent and disjoint pairs. -/
theorem vertexWeight_action (N : ℕ) (C : PairCovariance) (x : ℝ) :
    interactionWeight C * x + (C.adjacent - C.disjoint) * ((N : ℝ) - 2) * x =
      vertexWeight N C * x := by
  unfold interactionWeight vertexWeight
  ring

/-- Distribution of the weighted sum of two independent chi-squares, divided by
`N.choose 2`. A chi-square is realized as a sum of independent squared standard
normals. A zero number of degrees of freedom contributes zero (in particular at `N=3`).

Source: Aw, Spence and Song, [arXiv:2109.15261v3, Theorem 2.2](https://arxiv.org/abs/2109.15261v3). -/
noncomputable def chiSquareMixture (N : ℕ) (a b : ℝ) : Measure ℝ :=
  let J := Fin (N - 1) ⊕ Fin ((N - 1).choose 2 - 1)
  Measure.map (fun z : J → ℝ =>
    (a * (∑ i : Fin (N - 1), z (Sum.inl i) ^ 2) +
      b * (∑ j : Fin ((N - 1).choose 2 - 1), z (Sum.inr j) ^ 2)) / N.choose 2)
    (Measure.pi fun _ : J => gaussianReal 0 1)

/-- Usual CDF comparison at a threshold, not total variation distance. The
permutation law has finite support even when the Gaussian approximation is continuous.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, displayed inequality in Theorem 5.1](https://arxiv.org/abs/2109.15261v3). -/
noncomputable def cdfGap (μ ν : Measure ℝ) (t : ℝ) : ℝ :=
  |(μ (Iic t)).toReal - (ν (Iic t)).toReal|

/-- Four rows with one informative feature, carrying a single one, and `p` all-zero
padding features. This family separates weak convergence from uniform CDF convergence.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, equations (4)–(5) and Theorem 5.1](https://arxiv.org/abs/2109.15261v3).

This fixed-margin counterexample family is derived here. -/
def oneMarker (p : ℕ) : Array 4 (p + 1) := fun i j => decide (i = 0 ∧ j = 0)

private theorem oneMarker_margins (p : ℕ) (j : Fin (p + 1)) :
    margins (oneMarker p) j = if j = 0 then 1 else 0 := by
  unfold margins ones
  by_cases h : j = 0
  · subst j
    have he : (Finset.univ.filter (fun i : Fin 4 => oneMarker p i 0 = true)) = {0} := by
      ext i
      simp [oneMarker]
    simp [he]
  · simp [oneMarker, h]

/-- Every shuffle of the singleton marker has the same positive statistic, `1/(4P)`
with `P=p+1`. Padding decreases its magnitude but never gives an atom at zero.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, equations (4)–(5) and Theorem 5.1](https://arxiv.org/abs/2109.15261v3).

The six unordered pairs consist of three mismatches and three matches. -/
theorem oneMarker_statistic (p : ℕ) (σ : Permutations 4 (p + 1)) :
    statistic (shuffle (oneMarker p) σ) = 1 / (4 * (p + 1 : ℝ)) := by
  have hb (i j : Fin 4) : distance (shuffle (oneMarker p) σ) i j = 0 ∨
      distance (shuffle (oneMarker p) σ) i j = 1 := by
    rw [distance_eq_sum, Finset.sum_eq_single 0]
    · unfold mismatch
      split <;> simp
    · intro k _ hk
      simp [shuffle, oneMarker, hk, mismatch]
    · simp
  have hc : center (oneMarker p) = 1 / 2 := by
    rw [center_eq_margins, Finset.sum_eq_single 0]
    · norm_num [oneMarker_margins, show Nat.choose 4 2 = 6 by decide]
    · intro j _ hj
      simp [oneMarker_margins, hj]
    · simp
  rw [statistic_of_binary_distances _ (by decide) hb, center_shuffle, hc]
  push_cast
  have hp : (p : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- The singleton-marker family has zero interaction weight and vertex weight `1/(2P)`.
Both weights tend to zero as monomorphic features are appended.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, Theorems 2.2 and 5.1](https://arxiv.org/abs/2109.15261v3).

Only the singleton column contributes to the empirical covariance entries. -/
theorem oneMarker_weights (p : ℕ) :
    vertexWeight 4 (featureCovariance (oneMarker p)) = (1 / 2) / (p + 1 : ℝ) ∧
      interactionWeight (featureCovariance (oneMarker p)) = 0 := by
  have h (f : PairCovariance → ℝ) (hz : f (columnCovariance 4 0) = 0) :
      (∑ j, f (columnCovariance 4 (margins (oneMarker p) j))) = f (columnCovariance 4 1) := by
    rw [Finset.sum_eq_single 0]
    · simp [oneMarker_margins]
    · intro j _ hj
      simp [oneMarker_margins, hj, hz]
    · simp
  have h0 : columnCovariance 4 0 = ⟨0, 0, 0⟩ := by
    norm_num [columnCovariance, pairProbability, patternProbability]
  have h1 : columnCovariance 4 1 = ⟨1 / 4, 0, -1 / 4⟩ := by
    norm_num [columnCovariance, pairProbability, patternProbability, Nat.choose]
  simp only [vertexWeight, interactionWeight, featureCovariance]
  rw [h PairCovariance.diagonal (by rw [h0]), h PairCovariance.adjacent (by rw [h0]),
    h PairCovariance.disjoint (by rw [h0]), h1]
  push_cast
  constructor <;> ring

/-- At threshold zero the permutation CDF of the singleton marker differs by one
from the CDF of the point mass at zero, however many monomorphic features are appended.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, displayed CDF bound in Theorem 5.1](https://arxiv.org/abs/2109.15261v3).

This is the finite discrepancy in the counterexample to a bound at all thresholds. -/
theorem oneMarker_cdfGap (p : ℕ) :
    cdfGap (permutationLaw (oneMarker p)) (Measure.dirac 0) 0 = 1 := by
  have hp : 0 < 1 / (4 * (p + 1 : ℝ)) := by positivity
  have he (s : Finset (Permutations 4 (p + 1))) :
      (∑ σ ∈ s, Measure.dirac (statistic (shuffle (oneMarker p) σ))) (Iic 0) = 0 := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert σ s hs ih =>
      rw [Finset.sum_insert hs, add_apply, ih, oneMarker_statistic,
        Measure.dirac_apply' _ measurableSet_Iic]
      have hn : (1 / (4 * (p + 1 : ℝ))) ∉ Iic 0 := not_le_of_gt hp
      rw [indicator_of_notMem hn, add_zero]
  unfold cdfGap permutationLaw
  rw [smul_apply, he]
  simp [Measure.dirac_apply' _ measurableSet_Iic]

end Domains.Biology.PopulationStructure.HammingExchangeability
