/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Computability.BinaryNatEncoding
public import WantedExt.Logic.RandomFunctionalPigeonholeResolutionWanted

/-!
# Resolution length for perfect matching formulas

A bipartite graph with left vertices `Fin m` and right vertices `Fin n` is given by the
neighbourhoods `G i` of its left vertices. Its perfect matching formula is its functional
pigeonhole formula `functionalPigeonholeCNF m n G`, with the same edge variables, followed by one
clause for each right vertex saying that at least one of its edges is selected.

A family of such graphs is explicitly constructible when one function, computable in time
polynomial in its input written in unary, outputs each member from its total number of vertices
`m + n`, as the two side sizes and the biadjacency table listed row by row, in the canonical
bitstring encoding.
-/

namespace Cslib.Logic.LegacyPL.PerfectMatching

open MetaMathlibExt
open MathlibExt.Logic.RandomFunctionalPigeonholeResolutionWanted
  (Neighbourhoods edgeVariable functionalPigeonholeCNF)

/-- The perfect matching formula of the bipartite graph with left vertices `Fin m`, right
vertices `Fin n` and left neighbourhoods `G i`: the functional pigeonhole formula
`functionalPigeonholeCNF m n G`, followed by one clause for each right vertex `j`, in increasing
order, made of the positive literals of `edgeVariable m n i j` for the left vertices `i` with
`j ∈ G i`, in increasing order of `i`; this clause is empty when `j` has no neighbour. -/
private noncomputable def formula (m n : ℕ) (G : Neighbourhoods m n) : CNF :=
  functionalPigeonholeCNF m n G ++
    (List.finRange n).map fun j =>
      ((List.finRange m).filter fun i => j ∈ G i).map fun i => (edgeVariable m n i j, true)

/-- **Resolution length for perfect matching on explicit highly unbalanced bipartite graphs.**
Let `κ` and `ε` be real numbers with `0 < κ < 3/2 - √2` and `0 < ε`. Then there are a function
`gen : ℕ → ℕ × ℕ × List (List Bool)` that a multi-stack Turing machine computes in time
polynomial in the length of its input (`ComplexityTheory.IsPolyTimeWithEncoding`), the input
written in unary and the output in the canonical bitstring encoding (binary natural numbers,
self-delimiting pairs and lists), positive real numbers `c`, `C` and `c'`, and a natural number
`n₀`, such that for every `n ≥ n₀` there are a natural number `m` and a bipartite graph `G` with
left vertices `Fin m`, right vertices `Fin n` and left neighbourhoods `G i : Finset (Fin n)`
(`G : Neighbourhoods m n`) with:
* `gen (m + n) = (m, n, rows)`, where row `i` of `rows` lists, for `j = 0, …, n - 1`, whether
  `j ∈ G i`, so that `gen` outputs `G` on input its number of vertices;
* `2 ^ (c * n ^ κ) ≤ m`;
* `(G i).card ≤ C * (log₂ m) ^ (1 / √κ)` for every left vertex `i`, so that the maximum left
  degree of `G` is at most this bound;
* every resolution refutation `π` of the perfect matching formula `PM(G)` of `G` has at least
  `exp (c' * n ^ (1 - 2 * √κ * (2 - √κ) - ε))` lines.

The formula `PM(G)` has the variable `edgeVariable m n i j = Nat.pair i j` for each edge
`{i, j}`. Its clauses are, in this order, the clauses of `functionalPigeonholeCNF m n G`: for
each left vertex the disjunction of the variables of its edges, and for any two distinct edges
that share a left vertex or a right vertex the disjunction of the negations of their two
variables; then, for each right vertex, the disjunction of the variables of its edges. The
disjunction for a vertex without edges is the empty clause. A resolution refutation
(`Cslib.Logic.LegacyPL.CNF.IsResolutionRefutation`) is a list of clauses, each a clause of the
formula, a resolvent of two earlier lines or a weakening of an earlier line, whose last line is
the empty clause; its length counts all its lines. The number `m` of left vertices is bounded
from below only. For `κ = 1/16`, which satisfies the hypotheses, the degree exponent `1 / √κ` is
`4` and the length exponent is `1/8 - ε`.

Source: S. F. de Rezende, J. Nordström, K. Risse and D. Sokolov, *Exponential Resolution Lower
Bounds for Weak Pigeonhole Principle and Perfect Matching Formulas over Sparse Graphs*, CCC 2020,
[doi:10.4230/LIPIcs.CCC.2020.28](https://doi.org/10.4230/LIPIcs.CCC.2020.28). Corollary 27,
§5.1, p. 28:21 (explicit construction and parameter bounds); clauses (1a)–(1d), p. 28:2; §2 for
length. -/
public theorem_wanted exists_explicit_unbalanced_resolution_lower_bound (κ ε : ℝ)
    (hκ_pos : 0 < κ) (hκ_lt : κ < 3 / 2 - Real.sqrt 2) (hε : 0 < ε) :
    ∃ gen : ℕ → ℕ × ℕ × List (List Bool),
      ComplexityTheory.IsPolyTimeWithEncoding Computability.unaryEncodingNat
        (BitstringEncoding.toEncoding (α := ℕ × ℕ × List (List Bool))) gen ∧
      ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∃ c' : ℝ, 0 < c' ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ∃ m : ℕ, ∃ G : Neighbourhoods m n,
          gen (m + n) = (m, n, List.ofFn fun i => List.ofFn fun j => decide (j ∈ G i)) ∧
          (2 : ℝ) ^ (c * (n : ℝ) ^ κ) ≤ (m : ℝ) ∧
          (∀ i : Fin m, ((G i).card : ℝ) ≤ C * Real.logb 2 m ^ (1 / Real.sqrt κ)) ∧
          ∀ π : List CNFClause, CNF.IsResolutionRefutation (formula m n G) π →
            Real.exp (c' * (n : ℝ) ^ (1 - 2 * Real.sqrt κ * (2 - Real.sqrt κ) - ε)) ≤
              (π.length : ℝ)

end Cslib.Logic.LegacyPL.PerfectMatching
