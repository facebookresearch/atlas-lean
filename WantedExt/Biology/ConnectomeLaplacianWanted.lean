/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Graph.LaplacianScore
public import MathlibExt.Combinatorics.EndpointMapMultigraph.OrientedIncidence
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-!
# Zero-eigenvalue multiplicity and bipartiteness of the normalized connectome Laplacian

For a weighted undirected structural connectome with positive nodal strengths, the
zero-eigenvalue multiplicity of its symmetric normalized Laplacian equals the number of
connected components, and the top eigenvalue hits `2` if and only if some component is
bipartite.
-/

namespace Connectome

open Matrix

/-- The positive-weight connectome graph: the simple graph on the regions whose edges join
distinct regions of strictly positive weight. -/
def posWeightGraph {V : Type*} [Fintype V] [DecidableEq V] (W : Matrix V V ℝ) :
    SimpleGraph V :=
  EndpointMapMultigraph.underlyingGraph (fun p : { p : V × V // 0 < W p.1 p.2 } => p.val.1)
    fun p => p.val.2

/-- A connected component of the positive-weight connectome graph is bipartite when its
regions split into two nonempty disjoint sets covering exactly the component, with every
positive-weight pair running strictly between the two sets. -/
def IsBipartiteComponent {V : Type*} [Fintype V] [DecidableEq V] (W : Matrix V V ℝ)
    (c : (posWeightGraph W).ConnectedComponent) : Prop :=
  ∃ A B : Set V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
    (∀ v, v ∈ A ∨ v ∈ B ↔ (posWeightGraph W).connectedComponentMk v = c) ∧
    ∀ u v, 0 < W u v → (u ∈ A → v ∈ B) ∧ (u ∈ B → v ∈ A)

/-- Zero-eigenvalue multiplicity and bipartiteness of the normalized connectome Laplacian.

On a finite vertex type with at least two regions, for symmetric nonnegative weights with
zero diagonal and strictly positive nodal strengths, the kernel dimension of the symmetric
normalized Laplacian `𝓛 = D⁻¹ᐟ²(D - W)D⁻¹ᐟ²` equals the number of connected components of
the positive-weight connectome graph; the second-smallest eigenvalue is positive iff the
graph is connected, in which case `D¹ᐟ² 1 / ‖D¹ᐟ² 1‖` spans the kernel; and the largest
eigenvalue equals `2` iff some connected component is bipartite. Eigenvalues are indexed
in decreasing order, so the second-smallest is at index `N - 2` and the largest at `0`.

Source: F. R. K. Chung, *Spectral Graph Theory*, CBMS 92, AMS, 1997, Ch. 1, §1.2–1.4,
Lemma 1.7. <https://doi.org/10.1090/cbms/092> -/
theorem_wanted normalizedLaplacian_spectrum {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (hW : W.IsSymm) (hw : ∀ u v, 0 ≤ W u v)
    (hdiag : ∀ i, W i i = 0) (hd : ∀ v, 0 < WeightedGraphSignal.degree W v)
    (hN : 2 ≤ Fintype.card V) :
    Module.finrank ℝ (WeightedGraphSignal.normalized W).mulVecLin.ker =
        Nat.card (posWeightGraph W).ConnectedComponent
      ∧ (0 < (WeightedGraphSignal.normalized_symmetric W hW).eigenvalues
          finrank_euclideanSpace
          ⟨Fintype.card V - 2, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hN) Nat.zero_lt_two⟩ ↔
          (posWeightGraph W).Connected)
      ∧ ((posWeightGraph W).Connected →
          ∀ x : V → ℝ, (WeightedGraphSignal.normalized W) *ᵥ x = 0 ↔
            ∃ c : ℝ, x = c • (‖WeightedGraphSignal.scaled W 1‖⁻¹ •
              ⇑(WeightedGraphSignal.scaled W 1)))
      ∧ ((WeightedGraphSignal.normalized_symmetric W hW).eigenvalues
            finrank_euclideanSpace ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hN⟩ = 2 ↔
          ∃ c : (posWeightGraph W).ConnectedComponent, IsBipartiteComponent W c)

end Connectome
