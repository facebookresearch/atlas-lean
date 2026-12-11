/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RationalSimplicialHomologyShared
public import MathlibExt.Topology.TDA.RipsCech
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Data.Finset.Preimage

/-!
# First homology births in finite flag filtrations

Use rational simplicial chains. A face on `Fin n` is labelled by its natural-number
vertices to use the existing oriented boundary matrices. In degree one, reduced and
ordinary homology agree. The empty face in the augmented chain model does not affect it.
-/

@[expose] public section

open MathlibExt.Combinatorics.RationalSimplicialHomologyShared

namespace MathlibExt.Topology.TDA

open scoped Classical in
/-- All cliques, including the empty face, as subsets of the vertex labels `0, …, n-1`. -/
noncomputable def flagFaces {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Finset ℕ) :=
  ((Finset.univ : Finset (Finset (Fin n))).filter
    (fun s : Finset (Fin n) => G.IsClique (s : Set (Fin n)))).image
      (fun s => s.map Fin.valEmbedding)

theorem mem_flagFaces_map_val_iff {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) :
    s.map Fin.valEmbedding ∈ flagFaces G ↔ G.IsClique (s : Set (Fin n)) := by
  classical
  constructor
  · intro hs
    obtain ⟨t, ht, eqn⟩ := Finset.mem_image.mp hs
    obtain rfl : t = s := Finset.map_injective _ eqn
    exact (Finset.mem_filter.mp ht).2
  · intro h
    exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

theorem exists_lt_of_flagEdge {n : ℕ} {G : SimpleGraph (Fin n)} (e : facesOfCard (flagFaces G) 2) :
    ∃ i j : Fin n, i < j ∧ e.val = ({i, j} : Finset (Fin n)).map Fin.valEmbedding := by
  obtain ⟨hm, hc⟩ := Finset.mem_filter.mp e.2
  obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hm
  rw [← hs, Finset.card_map] at hc
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hc
  rcases hij.lt_or_gt with h | h
  · exact ⟨i, j, h, hs.symm⟩
  · exact ⟨j, i, h, by rw [Finset.pair_comm]; exact hs.symm⟩

/-- Downward closure: if `σ ∈ flagFaces G` and `τ ⊆ σ`, then `τ ∈ flagFaces G`,
including when `τ` is empty. -/
theorem flagFaces_isSimplicialComplex {n : ℕ} (G : SimpleGraph (Fin n)) :
    IsSimplicialComplex (flagFaces G) := by
  classical
  intro σ hσ τ hτσ
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hσ
  obtain ⟨t, hts, rfl⟩ := Finset.subset_map_iff.mp hτσ
  exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    SimpleGraph.IsClique.subset (Finset.coe_subset.mpr hts) (Finset.mem_filter.mp hs).2⟩, rfl⟩

/-- Inclusion of graphs induces inclusion of their finite flag complexes. -/
theorem flagFaces_mono {n : ℕ} {G H : SimpleGraph (Fin n)} (h : G ≤ H) :
    flagFaces G ⊆ flagFaces H := by
  classical
  intro σ hσ
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hσ
  exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    SimpleGraph.IsClique.mono h (Finset.mem_filter.mp hs).2⟩, rfl⟩

/-- Rational first Betti number of the flag complex; its degree-one chains are on edges. -/
noncomputable def flagBettiOne {n : ℕ} (G : SimpleGraph (Fin n)) : ℤ :=
  reducedBetti (flagFaces G) 2

/-- The number of degree-one classes born at the inclusion `K ⊆ J`. In the edge coordinates
of `J`, let `Z` be its cycle space. Divide it by the sum of the old cycles (cycles supported
on edges of `K`) and the boundaries of triangles of `J`. For nested simplicial complexes,
the homological interpretation of this quotient dimension is the dimension of the cokernel
of `H₁(K; ℚ) → H₁(J; ℚ)`; that identification is not a separate theorem here. -/
noncomputable def oneBirthMultiplicity (K J : Finset (Finset ℕ)) : ℕ :=
  let Z := LinearMap.ker (boundaryMatrix J 1).mulVecLin
  let old : Submodule ℚ Z := ⨅ (e : facesOfCard J 2) (_ : e.val ∉ K),
    LinearMap.ker ((LinearMap.proj e : (_ → ℚ) →ₗ[ℚ] ℚ).comp Z.subtype)
  let boundaries := (LinearMap.range (boundaryMatrix J 2).mulVecLin).comap Z.subtype
  Module.finrank ℚ (Z ⧸ (old ⊔ boundaries))

/-- The additive integer expression `⌊n/2⌋⌈n/2⌉ − (n−1)` used for positive `n`. -/
def flagPairBound (n : ℕ) : ℤ :=
  ((n / 2 : ℕ) : ℤ) * (((n + 1) / 2 : ℕ) : ℤ) - ((n : ℤ) - 1)

/-- The balanced complete bipartite graph on the first `⌊n/2⌋` and remaining `⌈n/2⌉`
vertices. It is the pullback of the complete graph on two colors along the part map. -/
def balancedFlagGraph (n : ℕ) : SimpleGraph (Fin n) :=
  (⊤ : SimpleGraph Bool).comap (fun i : Fin n => decide (i.val < n / 2))

/-- The open Rips graph on the labelled points: the stage just before distance `r`. -/
def strictRipsGraph {X : Type*} [PseudoMetricSpace X] {n : ℕ} (p : Fin n → X) (r : ℝ) :
    SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ dist (p i) (p j) < r
  symm := ⟨fun i j h => ⟨h.1.symm, (dist_comm (p j) (p i)).trans_lt h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- For an injectively labelled cloud, the open and closed graphs at the same scale give
nested flag complexes, so they determine a map on first homology. -/
theorem strictFlagFaces_subset_rips {X : Type*} [MetricSpace X] {n : ℕ}
    (p : Fin n ↪ X) (r : ℝ) : flagFaces (strictRipsGraph p r) ⊆
      flagFaces ((ripsGraph r : SimpleGraph X).comap p) := by
  apply flagFaces_mono
  exact fun _ _ h => ⟨p.injective.ne h.1, h.2.le⟩

open scoped Classical in
/-- Sum of `oneBirthMultiplicity` from the open to the closed Rips stage at each distinct
critical distance. Its barcode interpretation is the number of positive-length degree-one
bars with multiplicity: a birth and death at the same scale do not count, and the final
simplex has no essential degree-one class. The definition uses the stage sum; it does not
assert a separate barcode decomposition theorem. -/
noncomputable def ripsOnePairCount {X : Type*} [MetricSpace X] {n : ℕ} (p : Fin n ↪ X) : ℕ :=
  let pairs := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2)
  ∑ r ∈ pairs.image (fun e => dist (p e.1) (p e.2)),
    oneBirthMultiplicity (flagFaces (strictRipsGraph p r))
      (flagFaces ((ripsGraph r : SimpleGraph X).comap p))

/-- An empty vertex set has no degree-one homology. -/
theorem flagBettiOne_empty (G : SimpleGraph (Fin 0)) : flagBettiOne G = 0 := by
  have hf : flagFaces G = {∅} := by
    classical
    ext s
    simp only [flagFaces, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨t, _, rfl⟩
      rw [Subsingleton.elim t ∅, Finset.map_empty]
    · rintro rfl
      exact ⟨∅, by simp, Finset.map_empty _⟩
  have h2 : facesOfCard ({∅} : Finset (Finset ℕ)) 2 = ∅ := by simp [facesOfCard]
  have h1r := (boundaryMatrix ({∅} : Finset (Finset ℕ)) 1).rank_le_card_width
  have h2r := (boundaryMatrix ({∅} : Finset (Finset ℕ)) 2).rank_le_card_height
  rw [flagBettiOne, hf, reducedBetti]
  simp [h2] at h1r h2r ⊢
  omega

/-- A cloud with no points has no critical distances and hence no degree-one pairs. -/
theorem ripsOnePairCount_empty {X : Type*} [MetricSpace X] (p : Fin 0 ↪ X) :
    ripsOnePairCount p = 0 := by
  classical
  simp [ripsOnePairCount]

end MathlibExt.Topology.TDA
