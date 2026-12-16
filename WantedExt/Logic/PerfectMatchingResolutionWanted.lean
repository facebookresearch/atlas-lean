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
Let $\kappa$ and $\varepsilon$ be real numbers with $0 < \kappa < 3/2 - \sqrt{2}$ and
$0 < \varepsilon$. Then there are a function $\mathrm{gen}$, sending each natural number to two
natural numbers and a list of lists of bits, that a multi-stack Turing machine computes in time
polynomial in the length of its input, the input written in unary and the output in the canonical
bitstring encoding (binary natural numbers, self-delimiting pairs and lists), positive real numbers
$c$, $C''$, $C$ and $c'$, and a natural number $n_0$, such that for every $n \ge n_0$ there are a
natural number $m$ and a bipartite graph $G$ with left vertices $0, \dots, m - 1$, right vertices
$0, \dots, n - 1$ and a neighbourhood $N(i) \subseteq \{0, \dots, n - 1\}$ of each left vertex $i$,
with:
* $\mathrm{gen}(m + n) = (m, n, R)$, where row $i$ of $R$ lists, for $j = 0, \dots, n - 1$, whether
  $j \in N(i)$, so that $\mathrm{gen}$ outputs $G$ on input its number of vertices;
* $2^{c n^{\kappa}} \le m \le 2^{C'' n^{\kappa}}$;
* $|N(i)| \le C (\log_2 m)^{1/\sqrt{\kappa}}$ for every left vertex $i$, so that the maximum left
  degree of $G$ is at most this bound;
* every resolution refutation of the perfect matching formula $\mathrm{PM}(G)$ of $G$ has at least
  $\exp\bigl(c' n^{1 - 2\sqrt{\kappa}(2 - \sqrt{\kappa}) - \varepsilon}\bigr)$ lines.

The formula $\mathrm{PM}(G)$ has one variable for each edge $\{i, j\}$, numbered $j^2 + i$ when
$i < j$ and $i^2 + i + j$ otherwise. Its clauses are, in this order: for each left vertex, the
disjunction of the variables of its edges; for any two distinct edges that share a left vertex, the
disjunction of the negations of their two variables; the same for any two distinct edges that share
a right vertex (together, the functional pigeonhole formula of $G$); then, for each right vertex,
the disjunction of the variables of its edges. The disjunction for a vertex without edges is the
empty clause. A resolution refutation is a list of clauses, each a clause of the formula, a
resolvent of two earlier lines or a weakening of an earlier line, whose last line is the empty
clause; its length counts all its lines. For $\kappa = 1/16$, which satisfies the hypotheses, the
degree exponent $1/\sqrt{\kappa}$ is $4$ and the length exponent is $1/8 - \varepsilon$.

The source does not define when a family of graphs is explicitly constructible; the
polynomial-time generator above is the reading used here.

Sources:
- S. F. de Rezende, J. Nordström, K. Risse and D. Sokolov, *Exponential Resolution Lower Bounds
  for Weak Pigeonhole Principle and Perfect Matching Formulas over Sparse Graphs*, CCC 2020,
  [doi:10.4230/LIPIcs.CCC.2020.28](https://doi.org/10.4230/LIPIcs.CCC.2020.28). Corollary 27,
  §5.1, p. 28:21 (explicit construction, lower bound on $m$, degree and length bounds); Theorem 2
  (informal), p. 28:5 ($n$ right vertices, and $m = \exp(O(n^{1/16}))$ when $\kappa = 1/16$);
  clauses (1a)–(1d), p. 28:2; §2, p. 28:8, for length.
- S. F. de Rezende, J. Nordström, K. Risse and D. Sokolov, *Exponential Resolution Lower Bounds
  for Weak Pigeonhole Principle and Perfect Matching Formulas over Sparse Graphs*, TheoretiCS 4
  (2025), Article 9, [doi:10.46298/theoretics.25.9](https://doi.org/10.46298/theoretics.25.9),
  read as arXiv:1912.00534v2. Upper bound on $m$ for every $\kappa$: the proof of Corollary 5.7
  (p. 30), the journal form of Corollary 27, adds edges to the graphs of Corollary 2.4, whose
  proof (p. 12) builds them with $m = 2^{\varepsilon' n^{\kappa}}$ for a small constant
  $\varepsilon' > 0$. -/
public theorem_wanted exists_explicit_unbalanced_resolution_lower_bound (κ ε : ℝ)
    (hκ_pos : 0 < κ) (hκ_lt : κ < 3 / 2 - Real.sqrt 2) (hε : 0 < ε) :
    ∃ gen : ℕ → ℕ × ℕ × List (List Bool),
      ComplexityTheory.IsPolyTimeWithEncoding Computability.unaryEncodingNat
        (BitstringEncoding.toEncoding (α := ℕ × ℕ × List (List Bool))) gen ∧
      ∃ c : ℝ, 0 < c ∧ ∃ C'' : ℝ, 0 < C'' ∧ ∃ C : ℝ, 0 < C ∧ ∃ c' : ℝ, 0 < c' ∧
      ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ∃ m : ℕ, ∃ G : Neighbourhoods m n,
          gen (m + n) = (m, n, List.ofFn fun i => List.ofFn fun j => decide (j ∈ G i)) ∧
          (2 : ℝ) ^ (c * (n : ℝ) ^ κ) ≤ (m : ℝ) ∧ (m : ℝ) ≤ (2 : ℝ) ^ (C'' * (n : ℝ) ^ κ) ∧
          (∀ i : Fin m, ((G i).card : ℝ) ≤ C * Real.logb 2 m ^ (1 / Real.sqrt κ)) ∧
          ∀ π : List CNFClause, CNF.IsResolutionRefutation (formula m n G) π →
            Real.exp (c' * (n : ℝ) ^ (1 - 2 * Real.sqrt κ * (2 - Real.sqrt κ) - ε)) ≤
              (π.length : ℝ)

end Cslib.Logic.LegacyPL.PerfectMatching
