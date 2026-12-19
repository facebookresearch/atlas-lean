/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.LinearAlgebra.GeneralPosition

/-!
# Five-point circuits and fixed-vertex tetrahedral flips
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Geometry.FivePointTetrahedralFlipsWanted

abbrev E3 := EuclideanSpace ℝ (Fin 3)

def hull (s : Finset E3) : Set E3 := convexHull ℝ (s : Set E3)

open Classical in
def vertices (T : Finset (Finset E3)) : Finset E3 := T.biUnion id

def IsTetrahedralization (A : Finset E3) (T : Finset (Finset E3)) : Prop :=
  vertices T = A ∧ (∀ σ ∈ T, σ.card = 4) ∧
    ∃ K : Geometry.SimplicialComplex ℝ E3,
      K.facets = (T : Set (Finset E3)) ∧
      (∀ σ ∈ K.faces, ∃ τ ∈ T, σ ⊆ τ) ∧ K.space = hull A

def IsCircuit (C : Finset E3) : Prop :=
  ¬ AffineIndependent ℝ ((↑) : C → E3) ∧
    ∀ s : Finset E3, s ⊂ C → AffineIndependent ℝ ((↑) : s → E3)

open Classical in
def IsRadonPartition (C P Q : Finset E3) : Prop :=
  P.Nonempty ∧ Q.Nonempty ∧ Disjoint P Q ∧ P ∪ Q = C ∧
    (hull P ∩ hull Q).Nonempty

open Classical in
def localFamily (C P : Finset E3) : Finset (Finset E3) := P.image (C.erase ·)

open Classical in
def replace (T : Finset (Finset E3)) (C P Q : Finset E3) : Finset (Finset E3) :=
  (T \ localFamily C P) ∪ localFamily C Q

def IsLocalTriangulation (C P : Finset E3) : Prop :=
  IsTetrahedralization (vertices (localFamily C P)) (localFamily C P) ∧
    hull (vertices (localFamily C P)) = hull C ∧ (localFamily C P).card = P.card

open Classical in
/-- **Five-point circuits and fixed-vertex tetrahedral flips.** A geometric tetrahedralization
is represented by its maximal tetrahedra's vertex sets: they have four vertices and are exactly
the facets of a Mathlib geometric simplicial complex, every face lies in a facet, the realization
is the convex hull, and the union of the tetrahedra's vertices is the prescribed site set.
A circuit is minimally affinely dependent; a Radon partition has disjoint nonempty sides whose
union is the circuit and whose convex hulls intersect.

For a five-point circuit in a finite full-dimensional site set in general position, the families
`localFamily C P = {C.erase p | p ∈ P}` and `localFamily C Q` triangulate `conv C`, with one
maximal tetrahedron per omitted point. Either complete family of a 2/3 partition contained in
`T` can be replaced by the other, retaining a geometric tetrahedralization with exactly the
same sites. Both orientations are quantified below.

For a 1/4 partition with singleton `{p}`, the one-tetrahedron family omits `p` and the
four-tetrahedron family uses every circuit site. The former cannot occur in `T`, which uses
all of `A`. Replacing the latter by the former deletes `p`, giving a tetrahedralization with
site set `A.erase p`; the reverse replacement in a tetrahedralization of `A.erase p` inserts
`p` and gives one with site set `A`. Thus these are vertex insertion/deletion moves.
Full dimensionality is expressed by nonempty interior in real Euclidean three-space, and
general position uses the subtype of the actual sites, so distinct indices are distinct points.

Sources: L. Pournin and T. M. Liebling, *Constrained paths in the flip-graph of regular
triangulations*, Computational Geometry 37(2) (2007), 134–140, §2, Figure 1(d), Theorem 3 and
Definition 4, https://doi.org/10.1016/j.comgeo.2006.07.001; F. Santos, *Geometric bistellar flips:
the setting, the context and a construction*, Proceedings of the International Congress of
Mathematicians, Madrid (2006), §1.2, https://arxiv.org/abs/math/0601746v1. -/
public theorem_wanted five_point_circuits_and_fixed_vertex_tetrahedral_flips
    (A : Finset E3) (T : Finset (Finset E3))
    (hfull : (interior (hull A)).Nonempty)
    (hgeneral : IsGeneralPosition ℝ 3 ((↑) : A → E3))
    (hT : IsTetrahedralization A T)
    (C : Finset E3) (hCA : C ⊆ A) (hfive : C.card = 5) (hcircuit : IsCircuit C)
    (P Q : Finset E3) (hpartition : IsRadonPartition C P Q) :
    (IsLocalTriangulation C P ∧ IsLocalTriangulation C Q) ∧
    (∀ R S : Finset E3, (R = P ∧ S = Q) ∨ (R = Q ∧ S = P) →
      ((R.card = 2 ∧ S.card = 3) ∨ (R.card = 3 ∧ S.card = 2)) →
      localFamily C R ⊆ T →
      IsTetrahedralization A (replace T C R S) ∧ vertices (replace T C R S) = A) ∧
    (∀ (R S : Finset E3) (p : E3), (R = P ∧ S = Q) ∨ (R = Q ∧ S = P) →
      R = {p} → S.card = 4 →
      vertices (localFamily C R) = C.erase p ∧ vertices (localFamily C S) = C ∧
      ¬ localFamily C R ⊆ T ∧
      (localFamily C S ⊆ T →
        IsTetrahedralization (A.erase p) (replace T C S R) ∧
        vertices (replace T C S R) = A.erase p ∧ p ∉ vertices (replace T C S R)) ∧
      (∀ U : Finset (Finset E3), IsTetrahedralization (A.erase p) U →
        localFamily C R ⊆ U →
        IsTetrahedralization A (replace U C R S) ∧
        vertices (replace U C R S) = A ∧ p ∉ vertices U ∧ p ∈ vertices (replace U C R S)))

end MathlibExt.Geometry.FivePointTetrahedralFlipsWanted
