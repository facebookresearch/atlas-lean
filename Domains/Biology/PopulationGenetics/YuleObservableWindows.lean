/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.YuleFisherWindows
public import Domains.Biology.PopulationGenetics.YuleSizeCounts
public import MathlibExt.Probability.BranchingProcess.LinearBirthDeath
public import Mathlib.Probability.Moments.Covariance

/-!
# Poisson counts of families observable in disjoint time windows of a Yule process with immigration

In the Yule process with immigration of rate `θ > 0` and unit per-capita birth rate
(`Domains.Biology.PopulationGenetics.YuleImmigration.IsYuleImmigration`), a family is observable in
a time window `(a, b)` if it has a birth there, the arrival of its founding immigrant counting as a
birth. Da Silva, Jamshidpey and Tavaré (2024) show, with the marking theorem for Poisson
processes, that for `0 ≤ a < b` the number `S(a, b)` of families observable in `(a, b)` is Poisson
with mean `θ log (e^b - e^a + 1)` (Corollary 1); that for disjoint windows `(a, b)` and `(c, d)`
with `0 ≤ a < b ≤ c < d`, the numbers of families observable in both windows and in only one of
them are independent Poisson variables, so that the covariance of `S(a, b)` and `S(c, d)` is the
mean of the first (Theorem 1, Corollary 2); and, for the sampling times at which the expected
population equals the cumulative sample sizes, the corresponding statements in Fisher's sequential
sampling problem (Theorem 2, Corollary 3, Section 4.3). The two properties of the model that the
statement recalls, geometric family sizes and independent Poisson family-size counts, are stated
with them.

Sources: P. H. da Silva, A. Jamshidpey, S. Tavaré, "Another view of sequential sampling in the
birth process with immigration", J. Math. Biol. 88 (2024), article 27,
doi:10.1007/s00285-023-02041-0 (Sections 2 and 4.3, Corollaries 1–3, Theorems 1 and 2, numbered
alike in the preprint arXiv:2210.07307v2); S. Karlin, J. McGregor, "The number of mutant forms
maintained in a population", Proc. Fifth Berkeley Symp. Math. Statist. Probab. 4 (1967),
415–438, Theorem 2.1, for the family-size counts.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

namespace WantedExt.Biology.PopulationGenetics.YuleImmigrationWanted

open Domains.Biology.PopulationGenetics.YuleImmigration

/-- **Poisson counts of families observable in disjoint time windows of a Yule process with
immigration** (da Silva, Jamshidpey and Tavaré 2024, Corollaries 1–3 and Theorems 1 and 2).
Let `θ > 0`, and let `T` and `E` drive a Yule process with immigration of rate `θ` under `P`
(`IsYuleImmigration θ T E P`): the interarrival times `T i` of the immigrants are exponential of
rate `θ`, the holding time `E k j` of family `k` (founded by the `(k + 1)`-th immigrant) with
`j + 1` members is exponential of rate `j + 1`, and all of them are independent; so immigrants
arrive at the points of a Poisson process of rate `θ` and each founds a family that grows as a
Yule process with unit birth rate. Family `k` has its `j`-th birth at `birthTime T E k j`, its
founding for `j = 0`, and `familySize T E k t` members at time `t`; `sizeCount T E i t` is the
number `C_i(t)` of families with `i` members at time `t`. A family is observable in `(a, b)`
(`IsObservable`) if it has a birth, the founding included, in `(a, b)`, and
`observableCount T E a b` is the number `S(a, b)` of families observable in `(a, b)`. Then:

* (model) the size of each family `s ≥ 0` time units after its founding has Kendall's law of the
  linear birth–death process with birth rate `1` and death rate `0`,
  `MathlibExt.Probability.LinearBirthDeath.prob 1 0 s`, the geometric law
  `P(size = j) = e^{-s} (1 - e^{-s})^{j - 1}`, `j ≥ 1` (da Silva et al., Section 2); and at each
  time `t ≥ 0`, the counts `C_i(t)`, `i ≥ 1`, are independent Poisson variables with means
  `θ (1 - e^{-t})^i / i` (Karlin and McGregor 1967, Theorem 2.1 and Eq. (2.4); da Silva et al.,
  Section 2);
* (1) for `0 ≤ a < b`, `S(a, b)` is Poisson with mean `θ log (e^b - e^a + 1)` (Corollary 1);
* (2) for `0 ≤ a < b ≤ c < d`, with `I₁ = (a, b)` and `I₂ = (c, d)`, the numbers `K` of families
  observable in both windows, `T₁₂ = T(I₁ \ I₂)` of those observable in `I₁` but not in `I₂`,
  and `T₂₁ = T(I₂ \ I₁)` of those observable in `I₂` but not in `I₁` are independent Poisson
  variables with means `θ log ((e^b - e^a + 1) (e^d - e^c + 1) / (e^d - e^c + e^b - e^a + 1))`,
  `θ log ((e^d - e^c + e^b - e^a + 1) / (e^d - e^c + 1))` and
  `θ log ((e^d - e^c + e^b - e^a + 1) / (e^b - e^a + 1))` (Theorem 1); hence
  `Cov(S(a, b), S(c, d))` equals the mean of `K`, which is positive (Corollary 2);
* (3) Fisher's sampling problem: for positive sample sizes `n 0, n 1, …` with cumulative totals
  `l_i = n 0 + ⋯ + n (i - 1)`, take the times `t_i = log (θ + l_i) - log θ` (`fisherTime θ n i`),
  at which `θ (e^{t_i} - 1) = l_i`, and let `S̃_i = S(t_i, t_{i + 1})` count the families
  observable during the `i`-th sample, counted from `0`. Then `S̃_i` is Poisson with mean
  `θ log ((θ + n i) / θ)`, and `Cov(S̃_i, S̃_j) = θ log ((θ + n i) (θ + n j) / (θ (θ + n i + n j)))`
  for `i ≠ j` (Theorem 2). For `p ≥ 2` samples of equal size `m`, the expected sample variance
  `E Ṽ_p` of `S̃_0, …, S̃_{p - 1}`, `Ṽ_p = (p (p - 1))⁻¹ ∑_{i < j < p} (S̃_i - S̃_j)²`, is
  `θ log ((2 m + θ) / (m + θ))` for `m ≥ 1` (Corollary 3), which tends to `θ log 2` as `m → ∞`
  (Section 4.3), as Fisher (1943) surmised.

The samples are indexed from `0`, while the source indexes them from `1`: the source's `n_i`,
`l_i`, `t_i` and `S̃_i` are `n (i - 1)`, `l_i`, `t_i` and `S̃_{i - 1}` here. The Poisson means are
nonnegative, so `Real.toNNReal` leaves them unchanged. The counts are `Set.ncard`s, whose junk
value `0` on an infinite set concerns only a null event; covariances and expectations are those of
the counts cast to `ℝ`. Karlin and McGregor state the family-size counts at every time `t`, and
da Silva et al. for `t > 0`; at `t = 0` there is almost surely no family yet, and the Poisson law
of mean `0` is the point mass at `0`.

Source: P. H. da Silva, A. Jamshidpey, S. Tavaré, "Another view of sequential sampling in the
birth process with immigration", J. Math. Biol. 88 (2024), article 27,
doi:10.1007/s00285-023-02041-0: Section 2 (the model), Corollary 1 (part 1), Theorem 1 and
Corollary 2 (part 2), Section 4.2 with Theorem 2 and Corollary 3, and Section 4.3 (part 3); the
preprint arXiv:2210.07307v2 numbers these sections and results alike. For the family-size counts:
S. Karlin, J. McGregor, "The number of mutant forms maintained in a population", Proc. Fifth
Berkeley Symp. Math. Statist. Probab. 4 (1967), 415–438, Theorem 2.1 and Eq. (2.4). -/
theorem hasLaw_observableCount {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {θ : ℝ≥0} (hθ : 0 < θ) {T : ℕ → Ω → ℝ} {E : ℕ → ℕ → Ω → ℝ}
    (h : IsYuleImmigration θ T E P) :
    -- The model: geometric family sizes (Kendall's law with `b = 1`, `d = 0`) and independent
    -- Poisson family-size counts.
    (∀ (k : ℕ) (s : ℝ), 0 ≤ s → ∀ j : ℕ,
      P.real {ω | familySize T E k (birthTime T E k 0 ω + s) ω = j} =
        MathlibExt.Probability.LinearBirthDeath.prob 1 0 s j) ∧
    (∀ t : ℝ, 0 ≤ t →
      iIndepFun (fun i : ℕ => sizeCount T E (i + 1) t) P ∧
      ∀ i : ℕ, 1 ≤ i → HasLaw (sizeCount T E i t)
        (poissonMeasure (Real.toNNReal (θ * (1 - Real.exp (-t)) ^ i / i))) P) ∧
    -- Part 1: the number of families observable in one window.
    (∀ a b : ℝ, 0 ≤ a → a < b →
      HasLaw (observableCount T E a b)
        (poissonMeasure (Real.toNNReal (θ * Real.log (Real.exp b - Real.exp a + 1)))) P) ∧
    -- Part 2: two disjoint windows.
    (∀ a b c d : ℝ, 0 ≤ a → a < b → b ≤ c → c < d →
      let K : Ω → ℕ := fun ω =>
        {k | IsObservable T E k a b ω ∧ IsObservable T E k c d ω}.ncard
      let T₁₂ : Ω → ℕ := fun ω =>
        {k | IsObservable T E k a b ω ∧ ¬IsObservable T E k c d ω}.ncard
      let T₂₁ : Ω → ℕ := fun ω =>
        {k | ¬IsObservable T E k a b ω ∧ IsObservable T E k c d ω}.ncard
      iIndepFun ![K, T₁₂, T₂₁] P ∧
      HasLaw K (poissonMeasure (Real.toNNReal (θ * Real.log
        ((Real.exp b - Real.exp a + 1) * (Real.exp d - Real.exp c + 1) /
          (Real.exp d - Real.exp c + Real.exp b - Real.exp a + 1))))) P ∧
      HasLaw T₁₂ (poissonMeasure (Real.toNNReal (θ * Real.log
        ((Real.exp d - Real.exp c + Real.exp b - Real.exp a + 1) /
          (Real.exp d - Real.exp c + 1))))) P ∧
      HasLaw T₂₁ (poissonMeasure (Real.toNNReal (θ * Real.log
        ((Real.exp d - Real.exp c + Real.exp b - Real.exp a + 1) /
          (Real.exp b - Real.exp a + 1))))) P ∧
      cov[fun ω => (observableCount T E a b ω : ℝ), fun ω => (observableCount T E c d ω : ℝ); P] =
        θ * Real.log ((Real.exp b - Real.exp a + 1) * (Real.exp d - Real.exp c + 1) /
          (Real.exp d - Real.exp c + Real.exp b - Real.exp a + 1)) ∧
      0 < cov[fun ω => (observableCount T E a b ω : ℝ),
        fun ω => (observableCount T E c d ω : ℝ); P]) ∧
    -- Part 3: Fisher's sampling problem.
    (∀ n : ℕ → ℕ, (∀ i, 0 < n i) →
      (∀ i : ℕ, HasLaw (observableCount T E (fisherTime θ n i) (fisherTime θ n (i + 1)))
        (poissonMeasure (Real.toNNReal (θ * Real.log (((θ : ℝ) + n i) / θ)))) P) ∧
      ∀ i j : ℕ, i ≠ j →
        cov[fun ω => (observableCount T E (fisherTime θ n i) (fisherTime θ n (i + 1)) ω : ℝ),
          fun ω => (observableCount T E (fisherTime θ n j) (fisherTime θ n (j + 1)) ω : ℝ); P] =
          θ * Real.log (((θ : ℝ) + n i) * (θ + n j) / (θ * (θ + n i + n j)))) ∧
    (∀ p : ℕ, 2 ≤ p →
      let V : ℕ → Ω → ℝ := fun m ω =>
        (∑ i ∈ Finset.range p, ∑ j ∈ Finset.Ioo i p,
          ((observableCount T E (fisherTime θ (fun _ => m) i)
              (fisherTime θ (fun _ => m) (i + 1)) ω : ℝ) -
            observableCount T E (fisherTime θ (fun _ => m) j)
              (fisherTime θ (fun _ => m) (j + 1)) ω) ^ 2) / ((p : ℝ) * (p - 1))
      (∀ m : ℕ, 0 < m → ∫ ω, V m ω ∂P = θ * Real.log ((2 * (m : ℝ) + θ) / (m + θ))) ∧
      Tendsto (fun m : ℕ => ∫ ω, V m ω ∂P) atTop (𝓝 (θ * Real.log 2))) := by
  refine ⟨fun k s hs j ↦ h.prob_familySize hθ k hs j, h.sizeCount_poisson hθ,
    fun a b ha hab ↦ h.hasLaw_observableCount_window hθ ha hab, ?_,
    h.fisher_windows hθ, h.fisher_sample_variance hθ⟩
  intro a b c d ha hab hbc hcd
  have he : Real.exp d - Real.exp c + Real.exp b - Real.exp a + 1 =
      (Real.exp d - Real.exp c) + (Real.exp b - Real.exp a) + 1 := by ring
  simpa only [he] using h.two_windows hθ ha hab hbc hcd

end WantedExt.Biology.PopulationGenetics.YuleImmigrationWanted
