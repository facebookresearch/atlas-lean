/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Propositional.CNF.ResolutionWidth
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Pairing

/-!
# Resolution length for random functional pigeonhole formulas of logarithmic degree
-/

@[expose] public section

namespace MathlibExt.Logic.RandomFunctionalPigeonholeResolutionWanted

open Filter
open scoped Asymptotics
open Cslib.Logic.LegacyPL

/-- A bipartite graph represented by the distinct holes adjacent to each pigeon. -/
abbrev Graph (m n : ℕ) := Fin m → Finset (Fin n)

open scoped Classical in
/-- The Cartesian product of the allowed neighborhoods. Uniform sampling from this finite
set makes the pigeons' neighborhoods independent and uniform among subsets of the prescribed
size. The degree is capped at `n` only to define sampling at initial infeasible indices;
the wanted result includes eventual feasibility of the uncapped binary ceiling logarithm. -/
noncomputable def sampleGraphs (m n : ℕ) : Finset (Graph m n) :=
  Finset.univ.filter fun G =>
    ∀ p, G p ∈ (Finset.univ : Finset (Fin n)).powersetCard (min n (Nat.clog 2 m))

/-- The functional pigeonhole CNF: at least one edge at each pigeon, at most one edge at
each pigeon, and at most one edge at each hole, in that order. Only graph edges occur as
variables, encoded injectively by `Nat.pair`; there is no onto clause at a hole. -/
noncomputable def functionalPigeonhole (m n : ℕ) (G : Graph m n) : CNF :=
  (List.finRange m).map (fun p =>
    (G p).toList.map fun h => (Nat.pair p.val h.val, true)) ++
  (List.finRange m).flatMap (fun p =>
    (G p).toList.flatMap fun h =>
      ((G p).toList.filter fun k => h < k).map fun k =>
        [(Nat.pair p.val h.val, false), (Nat.pair p.val k.val, false)]) ++
  (List.finRange n).flatMap (fun h =>
    (List.finRange m).flatMap fun p =>
      ((List.finRange m).filter fun q => p < q ∧ h ∈ G p ∧ h ∈ G q).map fun q =>
        [(Nat.pair p.val h.val, false), (Nat.pair q.val h.val, false)])

open scoped Classical in
/-- Probability over the sampled graph that some general resolution refutation has fewer
than `L` clause lines. Input, resolution, and weakening lines all count in `π.length`. -/
noncomputable def shortRefutationProbability (m n : ℕ) (L : ℝ) : ℝ :=
  (((sampleGraphs m n).filter fun G =>
    ∃ π : List CNFClause, CNF.IsResolutionRefutation (functionalPigeonhole m n G) π ∧
      (π.length : ℝ) < L).card : ℝ) / (sampleGraphs m n).card

/-- For every integer sequence `m(n) > n` with `log m(n) = o((log n)^2)`, independently
sample at each pigeon a uniform subset of exactly `⌈log₂ m(n)⌉` distinct holes. This degree
is feasible eventually; capping it at the number of holes defines the irrelevant initial
indices without imposing another hypothesis on the sequence.

Asymptotically almost surely, the minimum general resolution-refutation length of the
functional pigeonhole formula is at least `exp(Ω(n^(1-o(1))))`: there are a constant `c > 0`
and a nonnegative sequence `ε(n) → 0` for which the probability of a refutation shorter than
`exp(c * n^(1-ε(n)))` tends to zero. In particular, for every fixed real `η > 0`, the
probability of a refutation shorter than `exp(n^(1-η))` tends to zero. Probability concerns
the graph, and length counts all clause lines.

Source: S. F. de Rezende, J. Nordström, K. Risse, and D. Sokolov,
*Exponential Resolution Lower Bounds for Weak Pigeonhole Principle and Perfect Matching
Formulas over Sparse Graphs*, CCC 2020, https://doi.org/10.4230/LIPIcs.CCC.2020.28,
Corollary 16, §4.1, p. 28:14; clauses (1a)–(1c), p. 28:2; §2 for sampling and length. -/
public theorem_wanted randomFunctionalPigeonholeResolutionLength
    (m : ℕ → ℕ) (hm : ∀ n, n < m n)
    (hgrowth : (fun n : ℕ => Real.log (m n : ℝ)) =o[atTop]
      (fun n : ℕ => (Real.log (n : ℝ)) ^ 2)) :
    (∀ᶠ n in atTop, Nat.clog 2 (m n) ≤ n) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧
      Tendsto ε atTop (nhds 0) ∧
      Tendsto (fun n : ℕ => shortRefutationProbability (m n) n
        (Real.exp (c * (n : ℝ) ^ (1 - ε n)))) atTop (nhds 0)) ∧
    ∀ η : ℝ, 0 < η →
      Tendsto (fun n : ℕ => shortRefutationProbability (m n) n
        (Real.exp ((n : ℝ) ^ (1 - η)))) atTop (nhds 0)

end MathlibExt.Logic.RandomFunctionalPigeonholeResolutionWanted
