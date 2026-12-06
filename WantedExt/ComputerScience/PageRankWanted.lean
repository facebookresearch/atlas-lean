/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.InformationRetrieval.PageRank

@[expose] public section

open scoped BigOperators
open Finset Matrix Cslib.InformationRetrieval.PageRank

/-- **PageRank existence, uniqueness and power-iteration rate.** Let
`G = googleMatrix P v α` be the Google matrix on a finite node type `S`, with
`P` column-stochastic, `v` a probability vector and damping factor
`0 < α < 1`. Then for probability vectors `x` and `y`,
`l1Norm (G *ᵥ x - G *ᵥ y) ≤ α * l1Norm (x - y)`; more generally the same bound
holds for every zero-sum vector `w` with `∑ j, w j = 0`, but not for all
vectors. Hence `G` has a unique stationary probability vector `π`, and power
iteration from any probability vector `x₀` satisfies
`l1Norm ((G ^ k) *ᵥ x₀ - π) ≤ α ^ k * l1Norm (x₀ - π)` for all `k : ℕ`.

The finite nonempty node type `S` (`[Fintype S] [Nonempty S]`) encodes `n ≥ 1`;
`[DecidableEq S]` is the standard matrix-API hypothesis used by the
`colStochastic` lemmas.

Sources: D. F. Gleich, *PageRank beyond the Web*, SIAM Review 57(3) (2015),
321–363, pp. 2–3 (https://arxiv.org/abs/1407.5107); A. N. Langville and
C. D. Meyer, *Deeper inside PageRank*, Internet Mathematics 1(3) (2004),
Theorem 5.1. -/
theorem_wanted googleMatrix_exists_unique_stationary_pow_rate
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {P : Matrix S S ℝ} {v : S → ℝ} {α : ℝ}
    (hP : P ∈ colStochastic ℝ S)
    (hv : IsProbVec v)
    (hα0 : 0 < α) (hα1 : α < 1) :
    (∀ x y : S → ℝ, IsProbVec x → IsProbVec y →
      l1Norm (googleMatrix P v α *ᵥ x - googleMatrix P v α *ᵥ y) ≤
        α * l1Norm (x - y))
    ∧ (∀ w : S → ℝ, ∑ j, w j = 0 →
      l1Norm (googleMatrix P v α *ᵥ w) ≤ α * l1Norm w)
    ∧ (∃! π : S → ℝ, IsProbVec π ∧ googleMatrix P v α *ᵥ π = π)
    ∧ ∀ π : S → ℝ, IsProbVec π → googleMatrix P v α *ᵥ π = π →
      ∀ x₀ : S → ℝ, IsProbVec x₀ → ∀ k : ℕ,
        l1Norm (((googleMatrix P v α) ^ k) *ᵥ x₀ - π) ≤
          α ^ k * l1Norm (x₀ - π)
