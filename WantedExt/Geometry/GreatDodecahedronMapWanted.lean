/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib
public import CSLibExt.Algorithms.Lean.Geometry.SurfaceMesh

@[expose] public section

open Cslib.Algorithms.Lean.Geometry.SurfaceMesh

namespace MathlibExt.Geometry.GreatDodecahedronMapWanted

def icosahedron : Mesh (Fin 12) :=
  ⟨[[0, 2, 8], [0, 2, 10], [0, 4, 6], [0, 4, 8], [0, 6, 10],
    [1, 3, 9], [1, 3, 11], [1, 4, 6], [1, 4, 9], [1, 6, 11],
    [2, 5, 7], [2, 5, 8], [2, 7, 10], [3, 5, 7], [3, 5, 9],
    [3, 7, 11], [4, 8, 9], [5, 8, 9], [6, 10, 11], [7, 10, 11]]⟩

def pentagonOf : Fin 12 → List (Fin 12) :=
  ![[2, 8, 4, 6, 10], [3, 9, 4, 6, 11], [0, 8, 5, 7, 10],
    [1, 9, 5, 7, 11], [0, 6, 1, 9, 8], [2, 7, 3, 9, 8],
    [0, 4, 1, 11, 10], [2, 5, 3, 11, 10], [0, 2, 5, 9, 4],
    [1, 3, 5, 8, 4], [0, 2, 7, 11, 6], [1, 3, 7, 10, 6]]

def greatDodecahedron : Mesh (Fin 12) :=
  ⟨List.ofFn pentagonOf⟩

/-- **Pentagon attachments and vertex links of the great dodecahedron.** Let `icosahedron` be the
triangular closed surface with 12 vertices, 30 edges and 20 faces, and for each vertex `x` let
`pentagonOf x` be the 5-cycle of its link. The abstract great dodecahedral map `greatDodecahedron`,
with faces `pentagonOf x`, is a closed surface with 12 vertices, 30 edges and 12 pentagonal faces on
the same edge graph, and at every vertex its link is a 5-cycle whose edges join second neighbours
of the icosahedral link (stepping two at a time).

Source: A. J. Breda d'Azevedo and G. A. Jones, "Platonic Hypermaps", Beiträge zur Algebra und
Geometrie 42 (2001), no. 1, 1–37, §3, Table 2 and pp. 6–7, Figure 3.4 and the rotation-doubling
operation (https://www.maths.tcd.ie/EMIS/journals/BAG/vol.42/no.1/b42h1br2.pdf). -/
theorem_wanted great_dodecahedron_map :
    ClosedSurface icosahedron ∧
    (vertices icosahedron).card = 12 ∧
    (edges icosahedron).card = 30 ∧
    icosahedron.faces.length = 20 ∧
    (∀ f ∈ icosahedron.faces, f.length = 3) ∧
    ClosedSurface greatDodecahedron ∧
    (vertices greatDodecahedron).card = 12 ∧
    (edges greatDodecahedron).card = 30 ∧
    greatDodecahedron.faces.length = 12 ∧
    (∀ f ∈ greatDodecahedron.faces, f.length = 5) ∧
    vertices greatDodecahedron = vertices icosahedron ∧
    edges greatDodecahedron = edges icosahedron ∧
    (∀ x : Fin 12,
      (pentagonOf x).toFinset = linkVerts icosahedron x ∧
      ((directedEdgesOfFace (pentagonOf x)).map
        (fun p => Sym2.mk p.1 p.2)).toFinset = linkEdges icosahedron x) ∧
    (∀ v : Fin 12, (linkVerts greatDodecahedron v).card = 5) ∧
    ∀ v a b : Fin 12,
      Sym2.mk a b ∈ linkEdges greatDodecahedron v ↔
        (a ≠ b ∧ a ∈ linkVerts icosahedron v ∧ b ∈ linkVerts icosahedron v ∧
          ∃ c, Sym2.mk a c ∈ linkEdges icosahedron v ∧
            Sym2.mk c b ∈ linkEdges icosahedron v ∧
            Sym2.mk a b ∉ linkEdges icosahedron v)

end MathlibExt.Geometry.GreatDodecahedronMapWanted
