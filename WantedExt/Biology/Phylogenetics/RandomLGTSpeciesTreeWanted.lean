/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.RandomLGTSpeciesTree

/-! # Recovery thresholds for random lateral gene transfer

The sufficient transfer constant is small and the sufficient sample-size constant large.
The lower bound is existential over species trees, but applies to every estimator of the
unrooted extant topology from the observed unrooted gene topologies. -/

@[expose] public section

open Finset Filter
open scoped ENNReal NNReal unitInterval
open Domains.Biology.Phylogenetics.RandomLGT

namespace WantedExt.Biology.Phylogenetics.RandomLGT

/-- Fix positive sampling effort `p ≤ 1`, two rate ratios strictly between zero and one and
a positive finite upper branch duration `D`. For unrestricted contemporaneous donors there
are positive constants `a,b` such that, for every positive error tolerance, eventually in the
number `n` of extant taxa, all bounded-rates phylogenies (any number of extinct taxa and
possibly size-dependent upper transfer rate `L`) have failure probability at most that
tolerance when the extant weight is at most `a n/log n` and at least `b log n` independent
gene topologies are observed. Failure counts ties against recovery of the unrooted topology.

Sources: S. Roch and S. Snir, arXiv:1206.3520, Definitions 3–4, Theorem 1 and its proof
(https://arxiv.org/abs/1206.3520). -/
theorem_wanted boundedRates_recovery (p : I) (hp : 0 < p) (rRate rτ D : ℝ≥0)
    (hrRate : rRate ∈ Set.Ioo 0 1) (hrτ : rτ ∈ Set.Ioo 0 1) (hD : 0 < D) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ (m N : ℕ) (T : SpeciesTree n m) (L : ℝ≥0), T.BoundedRates rRate rτ L D →
        (T.spanWeight (range n) : ℝ) ≤ a * n / Real.log n → b * Real.log n ≤ N →
        T.failure N none p ≤ ENNReal.ofReal ε

/-- Fix positive sampling effort `p ≤ 1` and any positive constant `B` bounding gene count
by `B log n`. For arbitrarily large `n`, two bounded-rates trees with no extinct leaves have
different extant topologies and respective transfer weights between `a n log log n` and
`b n log log n` for fixed positive constants `a,b`. Both share the same rate bounds with
size-dependent upper rate. For every such gene count and every estimator based only on its
unrestricted-transfer gene topologies, its inner probability of error on at least one tree is
at least one quarter: one minus the outer probability of success is bounded below, without
assuming measurability of the success event. The two trees do not depend on the estimator.

Sources: Roch and Snir, arXiv:1206.3520, Theorem 2 and §3.5, coupling of two complete trees
(the one-quarter error follows by taking the coupling disagreement at most one half). -/
theorem_wanted boundedRates_nonrecovery (p : I) (hp : 0 < p) (B : ℝ) (hB : 0 < B) :
    ∃ rRate ∈ Set.Ioo (0 : ℝ≥0) 1, ∃ rτ ∈ Set.Ioo (0 : ℝ≥0) 1, ∃ D > (0 : ℝ≥0),
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ M : ℕ, ∃ n ≥ M, ∃ L : ℝ≥0,
    ∃ T U : SpeciesTree n 0, T.BoundedRates rRate rτ L D ∧ U.BoundedRates rRate rτ L D ∧
      T.extantTopology ≠ U.extantTopology ∧
      (∀ V ∈ [T, U], (V.spanWeight (range n) : ℝ) ∈
        Set.Icc (a * n * Real.log (Real.log n)) (b * n * Real.log (Real.log n))) ∧
      ∀ N : ℕ, (N : ℝ) ≤ B * Real.log n → ∀ estimate : (Fin N → Observation) → Observation,
        (1 / 4 : ℝ≥0∞) ≤ max (T.estimationError p estimate) (U.estimationError p estimate)

/-- In the bounded-rates model with fixed positive `p ≤ 1`, rate ratios strictly between
zero and one and positive upper duration `D`, allow any radius `0 < r < log n` (it may vary
with `n`). With small enough coefficient `a` of `n/r` in the extant transfer-weight bound and
large enough coefficient `b` of `log n` in the number of independent gene topologies, the
quartet procedure's failure probability tends uniformly to zero. The number of extinct taxa
is arbitrary and `L` is allowed to vary with `n`.

Sources: Roch and Snir, arXiv:1206.3520, Theorem 4 and §3.4. -/
theorem_wanted boundedRates_preferential_recovery (p : I) (hp : 0 < p) (rRate rτ D : ℝ≥0)
    (hrRate : rRate ∈ Set.Ioo 0 1) (hrτ : rτ ∈ Set.Ioo 0 1) (hD : 0 < D) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ (m N : ℕ) (T : SpeciesTree n m) (L r : ℝ≥0), T.BoundedRates rRate rτ L D →
        0 < r → (r : ℝ) < Real.log n → (T.spanWeight (range n) : ℝ) ≤ a * n / r →
        b * Real.log n ≤ N → T.failure N (some r) p ≤ ENNReal.ofReal ε

/-- Fix positive `p ≤ 1`, a positive Yule birth rate `ν` and a transfer-rate ratio strictly
between zero and one. For every positive outer error tolerance `δ` there are constants `a,b > 0`
such that, for every positive inner error tolerance `ε` and eventually in `n`, with at least
`1−δ` probability over the dated Yule geometry the conditional failure probability is at most
`ε` given `N ≥ b log n` independent gene topologies. The budget on extant transfer weight is
`a n/log n` with unrestricted donors, and `a n/r` for each finite `0 < r < log n`.
Only transfer rates, not Yule branch durations, are bounded between a fixed ratio of the
upper rate and that upper rate. All `n` tips are extant.

Sources: Roch and Snir, arXiv:1206.3520, §2.2, Theorems 3 and 4, Lemma 4 and §3.4. -/
theorem_wanted yule_recovery (p : I) (hp : 0 < p) (ν rRate : ℝ≥0) (hν : 0 < ν)
    (hrRate : rRate ∈ Set.Ioo 0 1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ N : ℕ, b * Real.log n ≤ N →
        ENNReal.ofReal (1 - δ) ≤ yuleGoodProbability n N ν rRate none p (a * n / Real.log n) ε ∧
        ∀ r : ℝ≥0, 0 < r → (r : ℝ) < Real.log n →
          ENNReal.ofReal (1 - δ) ≤ yuleGoodProbability n N ν rRate (some r) p (a * n / r) ε

end WantedExt.Biology.Phylogenetics.RandomLGT
