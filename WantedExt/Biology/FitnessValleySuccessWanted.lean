/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.FitnessValley
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

@[expose] public section

namespace WantedExt.Biology.FitnessValleySuccessWanted

open Filter
open Domains.Biology.PopulationGenetics.FitnessValley
open scoped Asymptotics Topology BigOperators

/-- **Success probability of a mutant lineage in a fitness valley.** An asexual population
requires `K ≥ 2` mutations in a fixed order, with fitnesses `w₀ = 1`, `wₖ = 1 - δₖ`
(`0 ≤ δₖ < 1`) at intermediate genotypes and `w_K = 1 + s`. In the rare-lineage branching
approximation, individuals independently die at rate `1`, divide at rate `1 - δₖ`, and
produce a next-genotype offspring at rate `μₖ ≥ 0`. Success means producing a descendant
whose final-genotype lineage establishes. We use the source's independent-lineage reduction
already modeled by `successProb`: the probability of producing a successful next mutant is
the killing probability of the corresponding continuous-time birth–death process, defined
from its forward laws, rather than from the radical below. This is the unlimited branching
model appropriate while intermediates remain rare; no finite-population trajectory is asserted.

The exact recursion holds for every intermediate genotype. Along any non-bottom filter,
`≈` means asymptotic equivalence and `≪` means little-o. Small `μₖ pₖ₊₁` gives the quadratic
approximation; `δₖ ≪ 2√(μₖ pₖ₊₁)` and its reverse give the neutral and deleterious formulas.
If `p_K ≈ s`, iterating gives both product formulas, with real fractional exponents in the
neutral case. In particular, the approximate boundary `p_K = s` is an instance. Finally,
the source's haploid establishment convention
`p_K = (1 - exp(-s)) / (1 - exp(-N*s))` gives `p_K ≈ s` when `1/N ≪ s ≪ 1`.
The positivity of `s` and the positive integer population size are source conditions.

Source: D. B. Weissman, M. M. Desai, D. S. Fisher and M. W. Feldman,
"The rate at which asexual populations cross fitness valleys", Theoretical Population
Biology 75 (2009), 286–300, https://doi.org/10.1016/j.tpb.2009.02.006,
PMCID PMC2992471. Section II and Eq. (1) give the model; Sections III–IV give the haploid
establishment convention and Eqs. (12)–(15); Appendix C, Eq. (50), gives first-step analysis. -/
theorem_wanted success_probability (K : ℕ) :
    (∀ (δ μ : ℕ → ℝ) (pK : ℝ), IsFitnessValley K δ μ pK →
      ∀ k : ℕ, 1 ≤ k → k < K →
        let p := successProb K δ μ pK
        p k = (-δ k - μ k * p (k + 1) +
          Real.sqrt ((δ k - μ k * p (k + 1)) ^ 2 + 4 * μ k * p (k + 1))) /
            (2 * (1 - δ k))) ∧
    (∀ {α : Type*} (l : Filter α), l.NeBot →
      ∀ (δ μ : α → ℕ → ℝ) (pK : α → ℝ),
        (∀ᶠ t in l, IsFitnessValley K (δ t) (μ t) (pK t)) →
        let p := fun t => successProb K (δ t) (μ t) (pK t)
        let y := fun t k => μ t k * p t (k + 1)
        (∀ k : ℕ, 1 ≤ k → k < K → (fun t => y t k) =o[l] (fun _ => (1 : ℝ)) →
          ((fun t => p t k) ~[l]
            (fun t => (-δ t k + Real.sqrt ((δ t k) ^ 2 + 4 * y t k)) / 2)) ∧
          ((fun t => δ t k) =o[l] (fun t => 2 * Real.sqrt (y t k)) →
            (fun t => p t k) ~[l] (fun t => Real.sqrt (y t k))) ∧
          ((fun t => 2 * Real.sqrt (y t k)) =o[l] (fun t => δ t k) →
            (fun t => p t k) ~[l] (fun t => y t k / δ t k))) ∧
        (∀ (s : α → ℝ), (∀ᶠ t in l, 0 < s t) → pK ~[l] s →
          (∀ k : ℕ, 1 ≤ k → k < K →
            (fun t => y t k) =o[l] (fun _ => (1 : ℝ)) ∧
            (fun t => δ t k) =o[l] (fun t => 2 * Real.sqrt (y t k))) →
          (fun t => p t 1) ~[l]
            (fun t => (s t) ^ (1 / (2 : ℝ) ^ (K - 1)) *
              ∏ j ∈ Finset.Ico 1 K, (μ t j) ^ (1 / (2 : ℝ) ^ j))) ∧
        (∀ (s : α → ℝ), (∀ᶠ t in l, 0 < s t) → pK ~[l] s →
          (∀ k : ℕ, 1 ≤ k → k < K →
            (fun t => 2 * Real.sqrt (y t k)) =o[l] (fun t => δ t k)) →
          (fun t => p t 1) ~[l]
            (fun t => s t * ∏ j ∈ Finset.Ico 1 K, μ t j / δ t j)) ∧
        (∀ (N : α → ℕ) (s : α → ℝ),
          (∀ᶠ t in l, 1 ≤ N t ∧ 0 < s t ∧
            pK t = (1 - Real.exp (-s t)) / (1 - Real.exp (-((N t : ℝ) * s t)))) →
          (fun t => 1 / (N t : ℝ)) =o[l] s → s =o[l] (fun _ => (1 : ℝ)) →
          (fun t => p t K) ~[l] s))

end WantedExt.Biology.FitnessValleySuccessWanted
