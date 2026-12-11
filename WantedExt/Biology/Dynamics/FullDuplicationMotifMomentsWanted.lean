/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! # Moments of subnetwork motif counts under full duplication -/

namespace WantedExt.Biology.Dynamics.FullDuplicationMotifMomentsWanted

open scoped BigOperators ENNReal

/-- Add one gene to a family sampled with weight equal to its present number of genes.
The all-zero state, which is unreachable from a nonempty founder population, stays put. -/
private noncomputable def duplicateGene {m : ℕ} (c : Fin m → ℕ) : PMF (Fin m → ℕ) := by
  classical
  by_cases hTotal : (∑ i, c i) = 0
  · exact PMF.pure c
  · let w (i : Fin m) : ℝ≥0∞ := c i
    have hSum : (∑' i, w i) = ((∑ i, c i : ℕ) : ℝ≥0∞) := by
      simp only [tsum_fintype, w, Nat.cast_sum]
    have hNonzero : (∑' i, w i) ≠ 0 := by
      rw [hSum]
      exact_mod_cast hTotal
    have hFinite : (∑' i, w i) ≠ ⊤ := by
      rw [hSum]
      exact ENNReal.natCast_ne_top _
    exact (PMF.normalize w hNonzero hFinite).map (fun i ↦ Function.update c i (c i + 1))

/-- Start with one founder in each family and iterate the single-gene duplication law. -/
private noncomputable def fullDuplicationLaw (m : ℕ) : ℕ → PMF (Fin m → ℕ)
  | 0 => PMF.pure (fun _ ↦ 1)
  | t + 1 => (fullDuplicationLaw m t).bind duplicateGene

/-- Start with one gene in each of `m` families, and repeatedly duplicate a gene chosen
uniformly from those present, adding the duplicate to the same family. After `n - m`
steps, the law of the family-size vector is uniform on the `C(n-1,m-1)` positive
compositions of `n` into `m` parts.

With full inheritance, a motif defined on the first `k` families has one instance for every
choice of one gene from each family. Its instance count `Z` is the product of those sizes.
The first moment is `C(n+k-1,m+k-1) / C(n-1,m-1)`, equivalently the stated Gamma or falling
factorial quotient. If `n ≥ k²`, it lies between `n^k / (m+k-1)_k` and that same value times
`1 + 3k²/(4n)`. The second moment is the binomial sum divided by `C(n-1,m-1)`.
The variance vanishes exactly when `m = 1`, `m = n`, or `k = m = n-1`; in the last case,
the unique part of size two makes the motif count two in every composition.

The assumptions `_hm`, `_hmn` and `_hk` record the ranges from the problem. The type can be
formed without their proofs: the duplication law is defined even for `m = 0`, natural
subtraction is total when `n < m`, and the empty motif product is defined when `k = 0`.
The proof `hkm` is used to embed the `k` motif families into the `m` available families.

Source: A. Scruse, J. Arnold and R. Robinson, “Counting Subnetworks Under Gene Duplication
in Genetic Regulatory Networks”, *Bulletin of Mathematical Biology* 88(3) (2026), 31,
Proposition 1, Theorems 1–2 and Corollaries 1–2, https://doi.org/10.1007/s11538-025-01592-1.
The source does not prove the exact variance-zero classification with the `k = m = n - 1`
case; that classification is stated here for the positive-composition law above. -/
public theorem_wanted fullDuplication_motifMoments (m n : ℕ) (_hm : 1 ≤ m) (_hmn : m ≤ n) :
    let law := fullDuplicationLaw m (n - m)
    let compositions := (Finset.Nat.antidiagonalTuple m n).filter (fun c ↦ ∀ i, 0 < c i)
    let numCompositions := (n - 1).choose (m - 1)
    compositions.card = numCompositions ∧
      (∀ c, law c = if c ∈ compositions then (numCompositions : ℝ≥0∞)⁻¹ else 0) ∧
      (∀ (k : ℕ) (_hk : 1 ≤ k) (hkm : k ≤ m),
        let count (c : Fin m → ℕ) := Fintype.card (∀ i : Fin k, Fin (c (i.castLE hkm)))
        let mean : ℝ := ∑ c ∈ compositions, (law c).toReal * count c
        let second : ℝ := ∑ c ∈ compositions, (law c).toReal * (count c : ℝ) ^ 2
        let variance := second - mean ^ 2
        let fallingDenom : ℝ := (m + k - 1).descFactorial k
        let bound : ℝ := (n : ℝ) ^ k / fallingDenom
        (∀ c, count c = ∏ i : Fin k, c (i.castLE hkm)) ∧
          mean = ((n + k - 1).choose (m + k - 1) : ℝ) / numCompositions ∧
          mean = Real.Gamma ((n : ℝ) + k) * Real.Gamma m /
            (Real.Gamma n * Real.Gamma ((m : ℝ) + k)) ∧
          mean = ((n + k - 1).descFactorial k : ℝ) / fallingDenom ∧
          (k ^ 2 ≤ n → bound ≤ mean ∧ mean ≤ bound * (1 + 3 * (k : ℝ) ^ 2 / (4 * n))) ∧
          second = (∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) * 2 ^ i * (n + k - 1).choose (m + k + i - 1)) / numCompositions ∧
          (variance = 0 ↔ m = 1 ∨ m = n ∨ (k = m ∧ m = n - 1)) ∧
          (k = m → m = n - 1 → ∀ c ∈ compositions,
            (∃! i, c i = 2) ∧ (∀ i, c i ≠ 2 → c i = 1) ∧ count c = 2))

end WantedExt.Biology.Dynamics.FullDuplicationMotifMomentsWanted
