/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.ModEq

@[expose] public section

namespace MathlibExt.GraphTheory.TutteDeficiencyWanted

/-- The Tutte deficiency of a vertex set `X` in a finite simple graph `G` is the number of
odd connected components after deleting `X`, minus the cardinality of `X`, in the integers. -/
noncomputable def vertexSetDeficiency {V : Type*} [Finite V] (G : SimpleGraph V)
    (X : Set V) : ℤ :=
  ((((⊤ : G.Subgraph).deleteVerts X).coe).oddComponents.ncard : ℤ) - (X.ncard : ℤ)

/-- The Tutte deficiency of a finite simple graph is the maximum of its vertex-set deficiencies
over all vertex subsets, including the empty set. -/
noncomputable def tutteDeficiency {V : Type*} [Finite V] (G : SimpleGraph V) : ℤ := by
  classical
  letI := Fintype.ofFinite V
  exact (Finset.univ.image (vertexSetDeficiency G)).max' (by simp)

/-- For a finite simple graph `G`, its Tutte deficiency is at least its number of odd connected
components, which is nonnegative. Every vertex-set deficiency is congruent to the number of
vertices modulo two. The empty graph is allowed.

Sources: W. T. Tutte, "The factorization of linear graphs", Journal of the London Mathematical
Society 22 (1947); C. Berge, "Sur le couplage maximum d'un graphe", Comptes Rendus de l'Academie
des Sciences Paris 247 (1958); L. Lovasz and M. D. Plummer, *Matching Theory*, Annals of Discrete
Mathematics 29, North-Holland (1986). -/
theorem_wanted tutte_deficiency_properties {V : Type*} [Finite V] (G : SimpleGraph V) :
    (G.oddComponents.ncard : ℤ) ≤ tutteDeficiency G ∧
    0 ≤ (G.oddComponents.ncard : ℤ) ∧
    ∀ X : Set V, vertexSetDeficiency G X ≡ (Nat.card V : ℤ) [ZMOD 2]

end MathlibExt.GraphTheory.TutteDeficiencyWanted
