/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Chernoff bound for expander walks with gap-dependent exponent

For a walk with `t` steps from a uniform start on a regular multigraph with absolute spectral
expansion `λ`, the probability that the fraction of visits to a vertex set deviates from its
density by more than `δ` is at most `2 exp (-(1 - λ) δ² (t + 1) / 36)`.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Exponential
public import MathlibExt.Combinatorics.RotationMapExpansion

@[expose] public section

namespace MathlibExt.GraphTheory.ExpanderChernoffGapWanted

/-- **Chernoff bound for expander walks with gap-dependent exponent.** Let `G` be a regular
multigraph on a finite nonempty vertex set `V` with nonempty label set, of spectral expansion
`λ`, and let `B ⊆ V` have density `β = |B| / |V|`. For a walk with `t` steps from a uniform
start, visiting `v₀, …, v_t` (each step following a uniformly random label), and every `δ > 0`,
the probability that the fraction of visits to `B` deviates from `β` by more than `δ` is at
most `2 exp (-(1 - λ) δ² (t + 1) / 36)`, where `λ` is the absolute spectral expansion
`walkLambda G`.

Sources: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, web draft of
2007-01-08 (2007); S. P. Vadhan, *Pseudorandomness*, Foundations and Trends in Theoretical
Computer Science (2012). -/
public theorem_wanted chernoffBoundExpanderWalkGap
    (V L : Type) [Fintype V] [Fintype L] [DecidableEq V] [Nonempty V] [Nonempty L]
    (G : MathlibExt.Combinatorics.RotationMap V L) (B : Finset V) (t : ℕ) (δ : ℝ)
    (hδ : 0 < δ) :
    (∑ w : Fin (t + 1) → V,
      if δ < |(((Finset.univ.filter (fun i : Fin (t + 1) => w i ∈ B)).card : ℝ) /
        (t + 1 : ℝ) - (B.card : ℝ) / Fintype.card V)| then
        (1 / Fintype.card V : ℝ) * ∏ i : Fin t,
          G.adjMatrix (w i.castSucc) (w i.succ) / Fintype.card L
      else 0) ≤
      2 * Real.exp (-((1 - G.walkLambda) * δ ^ 2 * (t + 1 : ℝ) / 36))

end MathlibExt.GraphTheory.ExpanderChernoffGapWanted
