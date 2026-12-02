/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Erdős Problem 753
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.ListColoring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Basic
public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.SimpleGraph.AlonComplementaryListColoring

@[expose] public section

open Real SimpleGraph

namespace MathlibExt.GraphTheory.ErdosProblem753Wanted

/-! Source record `FC-ErdosProblem753`, ported from FormalConjectures
`ErdosProblems/753.lean` (`theorem erdos_753` and its `alon` variant) and
checked against erdosproblems.com/753. `SimpleGraph.IsListColorable` is
MathlibExt's; the list chromatic number is its `sInf`. Status: resolved false
(Alon [Al92]): Alon's `(n log n)^{1/2}` upper bound disproves the
`n^{1/2+c}` lower bound. -/


/-- An `n^{1/2+c}` lower bound holds (disproved). -/
def lowerBoundClaim : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → ∀ G : SimpleGraph (Fin n),
    (n : ℝ) ^ ((1 : ℝ) / 2 + c) <
      (listChromaticNumber G : ℝ) + (listChromaticNumber Gᶜ : ℝ)

/-- Its disproof (companion). -/
def disprovedLowerBound : Prop := ¬ lowerBoundClaim


/-- **Alon's refutation of Erdős Problem 753.** For every real `c > 0`, a sufficiently large
positive integer `n` admits a simple graph `G` on `Fin n` whose list chromatic number plus that
of its complement is at most `n ^ (1/2 + c)`. Alon's bound is of order `√(n log n)`, which grows
more slowly than `n ^ (1/2 + c)` for every such `c`.

Source: N. Alon, *Choice numbers of graphs: a probabilistic approach*, Combinatorics,
Probability and Computing 1 (1992), 107–114, Corollary 1.2; see also
[Erdős Problem 753](https://www.erdosproblems.com/753). -/
public theorem_wanted lowerBoundClaim_refuted : ¬ lowerBoundClaim


end MathlibExt.GraphTheory.ErdosProblem753Wanted
