/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import MathlibExt.Combinatorics.SimpleGraph.AlonBoppana

namespace WantedExt.GraphTheory.Ramanujan

/-- The Ramanujan and bipartite Ramanujan predicates for finite nonempty simple graphs.
The first predicate requires connectivity, degree `d`, and the bound
`|λ| ≤ 2 * sqrt(d - 1)` for every adjacency eigenvalue other than `d` and `-d`.
The second requires degree `d`, bipartiteness, and this bound on all interior entries
of the decreasing adjacency spectrum, counted with multiplicity. It does not impose
connectivity: only the first and last entries are removed. The spectrum of a regular
bipartite graph is symmetric, with endpoints `d` and `-d`.

`Fintype V` and `Nonempty V` make the finite adjacency spectrum and its endpoints
well-defined. Mathlib's `eigenvalues₀` uses zero-based indices, so the page's
`2 ≤ i ≤ N - 1` becomes `0 < i.val` and `i.val + 1 < Fintype.card V`.

Sources: A. Lubotzky, R. Phillips and P. Sarnak, "Ramanujan graphs",
Combinatorica 8(3) (1988); A. W. Marcus, D. A. Spielman and N. Srivastava,
"Interlacing families I: bipartite Ramanujan graphs of all degrees",
Annals of Mathematics 182(1) (2015), https://arxiv.org/abs/1304.4132.
The asymptotic motivation is the existing Alon-Boppana bound
`MathlibExt.GraphTheory.SpectralExpanderWanted.alon_boppana`, stated using
`MathlibExt.Combinatorics.SpectralExpander.IsSpectralExpander`. -/
def_wanted ramanujanGraphs (V : Type*) [Fintype V] [Nonempty V] [DecidableEq V] :
    { predicates : (SimpleGraph V → ℕ → Prop) × (SimpleGraph V → ℕ → Prop) //
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
        let ev := (G.isHermitian_adjMatrix (R := ℝ)).eigenvalues₀
        (predicates.1 G d ↔
          G.Connected ∧ G.IsRegularOfDegree d ∧
            ∀ i : Fin (Fintype.card V), ev i ≠ (d : ℝ) → ev i ≠ -(d : ℝ) →
              |ev i| ≤ 2 * Real.sqrt ((d : ℝ) - 1)) ∧
        (predicates.2 G d ↔
          G.IsRegularOfDegree d ∧ G.Colorable 2 ∧
            ∀ i : Fin (Fintype.card V), 0 < i.val → i.val + 1 < Fintype.card V →
              |ev i| ≤ 2 * Real.sqrt ((d : ℝ) - 1)) ∧
        (G.IsRegularOfDegree d →
          ∀ i : Fin (Fintype.card V), i.val = 0 → ev i = (d : ℝ)) ∧
        (G.IsRegularOfDegree d → G.Colorable 2 →
          (∀ i : Fin (Fintype.card V), ev i.rev = -ev i) ∧
          ∀ i : Fin (Fintype.card V), i.val + 1 = Fintype.card V → ev i = -(d : ℝ)) }

end WantedExt.GraphTheory.Ramanujan
