/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.FounderSampling
public import Mathlib.Data.Finset.Powerset

/-! # Expected richness lost under size-based rarefaction -/

@[expose] public section

namespace WantedExt.Biology.ExpectedRichnessLossWanted

open MathlibExt.Biology.PopulationGenetics.FounderSampling
open scoped BigOperators

/-- Subsets of the individual positions retaining exactly `n - m` individuals. -/
def retainedSubsets (n m : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powersetCard (n - m)

/-- Joint expected richness loss when `n` individuals have independent species labels drawn
from `p`, and `n - m` positions are retained uniformly without replacement, independently of
the labels. For `m ≤ n` and admissible probabilities (`0 ≤ p`, `∑ i, p i = 1`), the inner
average is over a nonempty family of equally likely retained subsets, and `sampleWeight`
gives the probability of each original tuple. Each position is one individual observed at
one survey occasion. -/
noncomputable def expectedRichnessLoss {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → ℝ) (n m : ℕ) : ℝ :=
  ∑ s : Fin n → A, sampleWeight p s *
    ((∑ t ∈ retainedSubsets n m,
      (((retainedAlleles s).card : ℝ) - ((Finset.image s t).card : ℝ))) /
      ((retainedSubsets n m).card : ℝ))

/-- For a finite nonempty community with strictly positive species probabilities summing to
one, reducing an independent sample of `n` individuals by `m ≤ n` through an independent
uniform choice of retained positions loses, in joint expectation,
`∑ i, (1 - (1 - p i) ^ m) * (1 - p i) ^ (n - m)` species. This is also the difference
of the existing independent-draw expected richnesses at sizes `n` and `n - m`.
The loss and the sum vanish when `m = 0`. When `m = n`, only the empty subset is retained
and the expected loss is the original expected richness. Zeroth powers equal one even
for a species of probability one.

Source: H. Shimadzu, "On species richness and rarefaction: size- and coverage-based
techniques quantify different characteristics of richness change in biodiversity",
Journal of Mathematical Biology 77 (2018), 1363–1381, Section 4, Proposition 1,
equation (10), https://doi.org/10.1007/s00285-018-1255-5. -/
public theorem_wanted expectedRichnessLoss_eq
    (A : Type*) [Fintype A] [DecidableEq A] [Nonempty A]
    (p : A → ℝ) (hp : ∀ i, 0 < p i) (hsum : ∑ i, p i = 1)
    (n m : ℕ) (hm : m ≤ n) :
    expectedRichnessLoss p n m =
        ∑ i, (1 - (1 - p i) ^ m) * (1 - p i) ^ (n - m) ∧
      expectedRichnessLoss p n m = expectedRichness p n - expectedRichness p (n - m) ∧
      (expectedRichnessLoss p n 0 = 0 ∧
        (∑ i, (1 - (1 - p i) ^ (0 : ℕ)) * (1 - p i) ^ (n - 0)) = 0) ∧
      (retainedSubsets n n = {∅} ∧ expectedRichnessLoss p n n = expectedRichness p n) ∧
      ∀ i : A, (1 - p i) ^ (0 : ℕ) = 1

end WantedExt.Biology.ExpectedRichnessLossWanted
