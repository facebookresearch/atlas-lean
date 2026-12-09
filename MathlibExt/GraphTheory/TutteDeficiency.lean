/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.ModEq

import Mathlib.Algebra.Ring.Parity
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Equiv.Basic

/-!
# Tutte deficiency properties

The Tutte deficiency of a vertex set and of a finite simple graph, with its basic properties:
the deficiency is at least the number of odd connected components, which is nonnegative, and
every vertex-set deficiency is congruent to the number of vertices modulo two.

## References

* W. T. Tutte, "The factorization of linear graphs", Journal of the London Mathematical
  Society 22 (1947).
* C. Berge, "Sur le couplage maximum d'un graphe", Comptes Rendus de l'Academie des Sciences
  Paris 247 (1958).
* L. Lovasz and M. D. Plummer, *Matching Theory*, Annals of Discrete Mathematics 29,
  North-Holland (1986).
-/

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

/-- The top subgraph has as many odd connected components as the graph itself, through the
canonical isomorphism, which preserves the vertex count of each component. -/
private theorem oddComponents_ncard_top_coe {V : Type*} [Finite V] (G : SimpleGraph V) :
    ((⊤ : G.Subgraph).coe.oddComponents.ncard = G.oddComponents.ncard) := by
  let e : (⊤ : G.Subgraph).coe.ConnectedComponent ≃ G.ConnectedComponent :=
    SimpleGraph.Subgraph.topIso.connectedComponentEquiv
  have hmem : ∀ c : (⊤ : G.Subgraph).coe.ConnectedComponent,
      c ∈ (⊤ : G.Subgraph).coe.oddComponents ↔ e c ∈ G.oddComponents := by
    intro c
    change Odd c.supp.ncard ↔ Odd (e c).supp.ncard
    have hcard : (e c).supp.ncard = c.supp.ncard :=
      Set.ncard_congr' (SimpleGraph.ConnectedComponent.isoEquivSupp
        SimpleGraph.Subgraph.topIso c).symm
    rw [hcard]
  exact Set.ncard_congr' (e.subtypeEquiv hmem)

/-- Every vertex-set deficiency is congruent to the number of vertices modulo two: the
number of odd components of the graph with `X` deleted has the parity of the remaining
vertices, and the deleted vertices together with the remaining ones are all the vertices. -/
private theorem vertexSetDeficiency_modEq_card {V : Type*} [Finite V] (G : SimpleGraph V)
    (X : Set V) : vertexSetDeficiency G X ≡ (Nat.card V : ℤ) [ZMOD 2] := by
  have hparity := SimpleGraph.odd_ncard_oddComponents
    ((((⊤ : G.Subgraph).deleteVerts X).coe))
  simp only [Nat.card_coe_set_eq, SimpleGraph.Subgraph.deleteVerts_verts,
    SimpleGraph.Subgraph.verts_top] at hparity
  have hsplit := Set.ncard_sdiff_add_ncard_of_subset (Set.subset_univ X) Set.finite_univ
  rw [Set.ncard_univ] at hsplit
  have hmod : ((⊤ : G.Subgraph).deleteVerts X).coe.oddComponents.ncard % 2 =
      (Set.univ \ X).ncard % 2 := by
    by_cases ho : Odd ((⊤ : G.Subgraph).deleteVerts X).coe.oddComponents.ncard
    · have hh := hparity.mp ho
      rw [Nat.odd_iff] at ho hh
      rw [ho, hh]
    · have hh : ¬ Odd (Set.univ \ X).ncard := fun hh => ho (hparity.mpr hh)
      rw [Nat.not_odd_iff] at ho hh
      rw [ho, hh]
  rw [Int.modEq_iff_dvd]
  simp only [vertexSetDeficiency]
  omega

/-- For a finite simple graph `G`, its Tutte deficiency is at least its number of odd connected
components, which is nonnegative. Every vertex-set deficiency is congruent to the number of
vertices modulo two. The empty graph is allowed.

Sources: W. T. Tutte, "The factorization of linear graphs", Journal of the London Mathematical
Society 22 (1947); C. Berge, "Sur le couplage maximum d'un graphe", Comptes Rendus de l'Academie
des Sciences Paris 247 (1958); L. Lovasz and M. D. Plummer, *Matching Theory*, Annals of Discrete
Mathematics 29, North-Holland (1986). -/
public theorem tutte_deficiency_properties {V : Type*} [Finite V] (G : SimpleGraph V) :
    (G.oddComponents.ncard : ℤ) ≤ tutteDeficiency G ∧
    0 ≤ (G.oddComponents.ncard : ℤ) ∧
    ∀ X : Set V, vertexSetDeficiency G X ≡ (Nat.card V : ℤ) [ZMOD 2] := by
  refine ⟨?_, ?_, ?_⟩
  · have hle : vertexSetDeficiency G ∅ ≤ tutteDeficiency G := by
      classical
      let hV := Fintype.ofFinite V
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have hempty : vertexSetDeficiency G ∅ = (G.oddComponents.ncard : ℤ) := by
      have h := oddComponents_ncard_top_coe G
      have hde : (⊤ : G.Subgraph).deleteVerts ∅ = ⊤ :=
        SimpleGraph.Subgraph.deleteVerts_empty
      simp only [vertexSetDeficiency, Set.ncard_empty, Nat.cast_zero, sub_zero]
      rw [hde, h]
    rw [← hempty]
    exact hle
  · exact Int.natCast_nonneg _
  · exact fun X => vertexSetDeficiency_modEq_card G X

end MathlibExt.GraphTheory.TutteDeficiencyWanted
