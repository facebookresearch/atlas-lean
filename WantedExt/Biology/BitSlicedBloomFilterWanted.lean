/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.BloomFilterFalsePositive
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # False discoveries of a bit-sliced Bloom filter index -/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.BitSlicedBloomFilterWanted

open Cslib.Algorithms.Lean
open MeasureTheory

/-- The Bloom filters form the columns of the bit matrix. -/
def bitMatrix {α Ω : Type*} {m N : ℕ} (datasets : Fin N → Finset α)
    (hashes : Ω → List (α → Fin m)) (ω : Ω) (i : Fin m) (j : Fin N) : Bool :=
  (BloomFilter.storeSet (hashes ω) (datasets j)).bits[i]

/-- Acceptance of one k-mer in one column. -/
def kmerEvent {α Ω : Type*} {m N : ℕ} (datasets : Fin N → Finset α)
    (hashes : Ω → List (α → Fin m)) (j : Fin N) (x : α) : Set Ω :=
  {ω | (BloomFilter.storeSet (hashes ω) (datasets j)).mayContain x = true}

/-- Exact acceptance requires every distinct query k-mer. -/
def exactQueryEvent {α Ω : Type*} {m N : ℕ} (datasets : Fin N → Finset α)
    (hashes : Ω → List (α → Fin m)) (query : Finset α) (j : Fin N) : Set Ω :=
  {ω | ∀ x ∈ query, ω ∈ kmerEvent datasets hashes j x}

/-- Accepted columns containing none of the query k-mers. -/
noncomputable def falseDiscoveries {α Ω : Type*} {m N : ℕ}
    (datasets : Fin N → Finset α) (hashes : Ω → List (α → Fin m))
    (query : Finset α) (ω : Ω) : ℕ := by
  classical
  exact (Finset.univ.filter fun j =>
    Disjoint (datasets j) query ∧ ω ∈ exactQueryEvent datasets hashes query j).card

/-- BIGSI's exact-query false-discovery bound and parameter choice. The type `α` represents
k-mers (in particular, take `α = Fin k → Σ`), and finite sets count distinct k-mers. All columns
use the same random list of `η` hashes. Measurable acceptance events for absent k-mers have
probability at most the actual single-k-mer rate `p` and are jointly independent across k-mers
and datasets. Only accepted datasets disjoint from the query contribute to `V`.

Then `q = E[V] ≤ N * p^L`, and calibrating `N * p^Lmin = qmax` guarantees the same budget for
every query with at least `Lmin` distinct k-mers. Dataset and bit counts are positive;
`Lmin > 0` and `0 < qmax ≤ N` make the real root and logarithmic parameter formulas meaningful.
The bit and hash sizing formulas concern continuous parameters. Their connection to
`expApprox` uses a positive insertion bound and an exactly representable bit count; no rounding
rule is asserted. This exponential approximation is not an upper bound on the exact finite
uniform-hashing rate, so the probabilistic guarantee retains its separate actual-rate hypothesis.

Source: P. Bradley, H. C. den Bakker, E. P. C. Rocha, G. McVean and Z. Iqbal,
"Ultrafast search of all deposited bacterial and viral genomic data", Nature Biotechnology 37
(2019), 152–159, Online Methods, "BIGSI construction" and "Parameter choices",
https://doi.org/10.1038/s41587-018-0010-1. -/
public theorem_wanted expected_falseDiscoveries_le (α Ω : Type*) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m N η Kmax : ℕ)
    (hm : 0 < m) (hN : 0 < N) (datasets : Fin N → Finset α)
    (hashes : Ω → List (α → Fin m)) (hη : ∀ ω, (hashes ω).length = η)
    (hsize : ∀ j, (datasets j).card ≤ Kmax) (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1)
    (hmeas : ∀ j x, x ∉ datasets j → MeasurableSet (kmerEvent datasets hashes j x))
    (hrate : ∀ j x, x ∉ datasets j → μ.real (kmerEvent datasets hashes j x) ≤ p)
    (hindep : ProbabilityTheory.iIndepSet
      (fun a : {a : Fin N × α // a.2 ∉ datasets a.1} =>
        kmerEvent datasets hashes a.val.1 a.val.2) μ)
    (query : Finset α) :
    let q := ∫ ω, (falseDiscoveries datasets hashes query ω : ℝ) ∂μ
    (∀ ω j x, ω ∈ kmerEvent datasets hashes j x ↔
      ∀ h ∈ hashes ω, bitMatrix datasets hashes ω (h x) j = true) ∧
    (∀ ω j, query ⊆ datasets j → ω ∈ exactQueryEvent datasets hashes query j) ∧
    q ≤ (N : ℝ) * p ^ query.card ∧
    (∀ (Lmin : ℕ) (qmax : ℝ), 0 < Lmin → 0 < qmax → qmax ≤ N →
      (N : ℝ) * p ^ Lmin = qmax →
      p = (qmax / N) ^ (1 / (Lmin : ℝ)) ∧
      (∀ query' : Finset α, Lmin ≤ query'.card →
        (∫ ω, (falseDiscoveries datasets hashes query' ω : ℝ) ∂μ) ≤ qmax) ∧
      (∀ (mReal ηReal : ℝ),
        mReal = -(Kmax : ℝ) * Real.log p / (Real.log 2) ^ 2 →
        ηReal = -Real.log p / Real.log 2 →
        mReal = -(Kmax : ℝ) * Real.log (qmax / N) /
          ((Lmin : ℝ) * (Real.log 2) ^ 2) ∧
        ηReal = -Real.log (qmax / N) / ((Lmin : ℝ) * Real.log 2) ∧
        (0 < Kmax → (m : ℝ) = mReal →
          ηReal = (m : ℝ) / Kmax * Real.log 2 ∧
          BloomFilter.expApprox m Kmax ηReal = p ∧
          BloomFilter.expApprox m Kmax ηReal = (1 / 2 : ℝ) ^ ηReal ∧
          ∀ κ : ℝ, 0 < κ →
            BloomFilter.expApprox m Kmax ηReal ≤ BloomFilter.expApprox m Kmax κ)))

end WantedExt.Biology.BitSlicedBloomFilterWanted
