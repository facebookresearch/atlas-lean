/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Propositional.CNF.ResolutionWidth
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Pairing

@[expose] public section

namespace MathlibExt.Logic.RandomFunctionalPigeonholeResolutionWanted

open Cslib.Logic.LegacyPL Filter

/-- Neighbourhoods of `m` pigeons among `n` holes. -/
abbrev Neighbourhoods (m n : ℕ) := Fin m → Finset (Fin n)

/-- The Cartesian product of all `d`-element neighbourhood choices. Uniform counting on this
product makes the pigeons' choices independent and individually uniform. -/
def graphChoices (m n d : ℕ) : Finset (Neighbourhoods m n) :=
  Fintype.piFinset fun _ : Fin m => (Finset.univ : Finset (Fin n)).powersetCard d

/-- An injective encoding of pigeon-hole pairs, restricted to edges in the formula. -/
def edgeVariable (m n : ℕ) (p : Fin m) (h : Fin n) : ℕ :=
  Nat.pair p.val h.val

/-- Functional pigeonhole CNF: pigeon existence, pigeon functionality, and hole injectivity,
respectively. Each unordered pair is enumerated once using the order on `Fin`. -/
noncomputable def functionalPigeonholeCNF (m n : ℕ) (G : Neighbourhoods m n) : CNF := by
  classical
  exact
    ((List.finRange m).map fun p =>
      (G p).toList.map fun h => (edgeVariable m n p h, true)) ++
    ((List.finRange m).flatMap fun p =>
      (G p).toList.flatMap fun h =>
        ((G p).filter fun h' => h < h').toList.map fun h' =>
          [(edgeVariable m n p h, false), (edgeVariable m n p h', false)]) ++
    ((List.finRange m).flatMap fun p =>
      (G p).toList.flatMap fun h =>
        ((List.finRange m).filter fun p' => p < p' ∧ h ∈ G p').map fun p' =>
          [(edgeVariable m n p h, false), (edgeVariable m n p' h, false)])

/-- The proportion of graphs for which every sequence-based resolution refutation has at
least `L` clause lines, including repeated lines and the final empty clause. For `d ≤ n`,
this is the probability under independent uniform neighbourhood choices. An empty sample
space is assigned zero; the finitely many dimensions `n < d` do not affect the limit. -/
noncomputable def longRefutationProbability (m n d : ℕ) (L : ℝ) : ℝ := by
  classical
  exact
    (((graphChoices m n d).filter fun G =>
      ∀ π : List CNFClause, (functionalPigeonholeCNF m n G).IsResolutionRefutation π →
        L ≤ (π.length : ℝ)).card : ℝ) / (graphChoices m n d).card

/-- For a natural number `k` and real `ε`, the left degree is `⌈(16k/ε)²⌉`, with value zero when
`ε = 0`. -/
noncomputable def leftDegree (k : ℕ) (ε : ℝ) : ℕ :=
  ⌈((16 * (k : ℝ)) / ε) ^ (2 : ℕ)⌉₊

/-- For each integer `k ≥ 2` and real `ε > 0`, with `m = n^k` pigeons and left degree
`⌈(16k/ε)^2⌉`, the probability that every resolution refutation of the functional
pigeonhole CNF has at least `exp(c * n^(1-ε))` clause lines tends to one, for some real
`c > 0` independent of `n`. There are no clauses requiring a hole to be selected.
The sample space is nonempty and `m > n` for all sufficiently large `n`.

Source: S. F. de Rezende, J. Nordström, K. Risse and D. Sokolov,
*Exponential Resolution Lower Bounds for Weak Pigeonhole Principle and Perfect Matching
Formulas over Sparse Graphs*, CCC 2020, Corollary 17 and the degree condition of
Corollary 15, §4.1, p. 28:14; clauses (1a)–(1c), p. 28:2; distribution and refutation
length in §2. https://doi.org/10.4230/LIPIcs.CCC.2020.28 -/
public theorem_wanted resolution_length_lower_bound (k : ℕ) (hk : 2 ≤ k)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ =>
        longRefutationProbability (n ^ k) n (leftDegree k ε)
          (Real.exp (c * (n : ℝ) ^ (1 - ε)))) atTop (nhds 1)

end MathlibExt.Logic.RandomFunctionalPigeonholeResolutionWanted
