/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.SimpleGraph.EdgeColoring
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Acyclic chromatic index conjecture

Records the Fiamčík (1978) / Alon–Sudakov–Zaks (2001) acyclic chromatic index conjecture
$\chi_a'(G) \le \Delta(G) + 2$ (optimization constant `55a`, implying $C_{55} = 1$) as a
`theorem_wanted` target reusing `IsProperEdgeColoring` and `SimpleGraph.IsAcyclic`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SimpleGraph.AcyclicChromaticIndexConjectureWanted

open MathlibExt.Combinatorics.SimpleGraph.EdgeColoringWanted

/-- **Acyclic edge coloring.** Let $G$ be a simple graph on $V$ and let $C$ be an edge labeling of
$G$ with colors in $K$. The labeling $C$ is an acyclic edge coloring when $C$ is a proper edge
coloring (`IsProperEdgeColoring C`, no two incident edges share a color) and, for every pair of
colors $c_1, c_2 \in K$, the subgraph of $G$ spanned by the edges colored $c_1$ or $c_2$ is
acyclic (`SimpleGraph.IsAcyclic`, containing no cycle). -/
def IsAcyclicEdgeColoring {V K : Type*} {G : _root_.SimpleGraph V}
    (C : G.EdgeLabeling K) : Prop :=
  IsProperEdgeColoring C ∧
    ∀ c₁ c₂ : K,
      (_root_.SimpleGraph.fromEdgeSet
        {e : Sym2 V | ∃ h : e ∈ G.edgeSet, C ⟨e, h⟩ = c₁ ∨ C ⟨e, h⟩ = c₂}).IsAcyclic

/-- **Acyclic chromatic index conjecture.** Every finite simple graph $G$ on $\{0, \dots, n - 1\}$
admits an acyclic edge coloring (`IsAcyclicEdgeColoring`) using at most $\Delta(G) + 2$ colors,
where $\Delta(G)$ is the maximum vertex degree `G.maxDegree`.

This conjecture of Fiamčík (1978) and Alon, Sudakov and Zaks (2001) implies that the asymptotic
coefficient $C_{55} = \inf \{c : \chi_a'(G) \le c \Delta(G) + o(\Delta(G))\}$ equals $1$.
As of 13 December 2026, *Optimization Constants in Mathematics* (constant 55a, commit
`e43a740f04d2439fee8818e1def909ad3f679ae9`) records the established lower bound
$1$ and upper bounds down to $3.569$ (Fialho, de Lima and Procacci, 2020) and 2026 preprints down
to $3.047766084$, while the conjecture remains open; this `theorem_wanted` target neither proves
nor assumes it.

Source: J. Fiamčík, *The acyclic chromatic class of a graph*, Math. Slovaca **28** (1978),
139–145; N. Alon, B. Sudakov and A. Zaks, *Acyclic edge colorings of graphs*, J. Graph Theory
**37**(3) (2001), 157–167; D. Davis, P. Ivanisvili, T. Tao and contributors, *Optimization
Constants in Mathematics* (2026), constant 55a at commit
`e43a740f04d2439fee8818e1def909ad3f679ae9`,
https://github.com/teorth/optimizationproblems/blob/e43a740f04d2439fee8818e1def909ad3f679ae9/constants/55a.md. -/
public theorem_wanted acyclicChromaticIndexConjecture {n : ℕ}
    (G : _root_.SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∃ C : G.EdgeLabeling (Fin (G.maxDegree + 2)), IsAcyclicEdgeColoring C

end MathlibExt.Combinatorics.SimpleGraph.AcyclicChromaticIndexConjectureWanted
