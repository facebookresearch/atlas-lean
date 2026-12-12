/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.HVectorInversion
public import MathlibExt.Combinatorics.SimplicialSphereVertexScheme

/-!
# Vertex counts and face-number bounds for finite simplicial spheres

For a geometric simplicial complex `K` with finitely many faces, the members of its vertex scheme
`MathlibExt.Combinatorics.VertexScheme.vertexScheme K` with one element, and the union of all its
members, count the vertices of `K` (`card_facesOfCard_vertexScheme_one`,
`card_biUnion_vertexScheme`). For a finite simplicial sphere `X` this gives
`faceCount X 0 = X.K.vertices.ncard`, and the comparison of h-vectors in
`MathlibExt/Combinatorics/HVectorInversion.lean` turns bounds on the h-vector of `X` into the
face-number bounds of the upper bound theorem
(`faceCount_le_cyclicPolytopeFaceCount_of_hVector_le`), in particular the Euler relations of its
vertex scheme together with the bounds `h_j ≤ C(n-d-1+j, j)`
(`faceCount_le_cyclicPolytopeFaceCount_of_isEulerian`).
-/

@[expose] public section

open Finset MathlibExt.Combinatorics.RationalSimplicialHomologyShared
  MathlibExt.Combinatorics.SimplicialSphereShared
open MathlibExt.Combinatorics.UpperBoundSimplicialSpheresWanted.Combinatorics
  UpperBoundSimplicialSpheresProblem
open Geometry.SimplicialComplex (vertices_finite)

namespace MathlibExt.Combinatorics.VertexScheme

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  {K : Geometry.SimplicialComplex 𝕜 E}

/-- For $K$ with finitely many faces, the number of members of `vertexScheme K` with one element
is the number of vertices of $K$. -/
theorem card_facesOfCard_vertexScheme_one (hK : K.faces.Finite) :
    (facesOfCard (vertexScheme K) 1).card = K.vertices.ncard := by
  rw [card_facesOfCard_vertexScheme_succ hK 0,
    ← Set.ncard_image_of_injective K.vertices Finset.singleton_injective]
  congr 1
  ext s
  simp only [Set.mem_ofPred_eq, zero_add, card_eq_one, Set.mem_image,
    Geometry.SimplicialComplex.mem_vertices]
  constructor
  · rintro ⟨hs, x, rfl⟩
    exact ⟨x, hs, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, x, rfl⟩

/-- For $K$ with finitely many faces, the union of the members of `vertexScheme K` is the image of
the vertex set of $K$ under `vertexLabel K`. -/
theorem biUnion_vertexScheme (hK : K.faces.Finite) :
    (vertexScheme K).biUnion id = (vertices_finite hK).toFinset.image (vertexLabel K) := by
  ext a
  simp only [mem_biUnion, id, mem_image, Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨τ, hτ, ha⟩
    rcases (mem_vertexScheme hK).1 hτ with rfl | ⟨s, hs, rfl⟩
    · simp at ha
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
      exact ⟨x, coe_subset_vertices hs hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, image_mem_vertexScheme hK hx, mem_image_of_mem _ (mem_singleton_self x)⟩

/-- For $K$ with finitely many faces, the union of the members of `vertexScheme K` has as many
elements as $K$ has vertices. -/
theorem card_biUnion_vertexScheme (hK : K.faces.Finite) :
    ((vertexScheme K).biUnion id).card = K.vertices.ncard := by
  rw [biUnion_vertexScheme hK, card_image_of_injOn (by
      rw [Set.Finite.coe_toFinset]; exact vertexLabel_injOn (vertices_finite hK).countable),
    Set.ncard_eq_toFinset_card _ (vertices_finite hK)]

variable {d : ℕ} (X : FiniteSimplicialSphere d)

/-- For a finite simplicial $(d-1)$-sphere $X$, the face number $f_0(X)$ is the number of
vertices of $X$. -/
theorem faceCount_zero_eq_ncard_vertices : faceCount X 0 = X.K.vertices.ncard := by
  rw [faceCount_eq_card_facesOfCard, card_facesOfCard_vertexScheme_one X.finite_faces]

/-- For a finite simplicial $(d-1)$-sphere $X$ and $n, k \in \mathbb{N}$, if
$h_j(X) \le$ `cyclicH n d j` for every $j \le k + 1$, then $f_k(X) \le$
`cyclicPolytopeFaceCount n d k`. -/
theorem faceCount_le_cyclicPolytopeFaceCount_of_hVector_le {n k : ℕ}
    (hh : ∀ j ≤ k + 1, hVector X j ≤ cyclicH n d j) :
    faceCount X k ≤ cyclicPolytopeFaceCount n d k := by
  rw [faceCount_eq_card_facesOfCard]
  exact EulerianComplex.card_facesOfCard_le_cyclicPolytopeFaceCount fun j hj => by
    rw [← hVector_eq_hVector_vertexScheme]
    exact hh j hj

/-- **Upper bound theorem from the Euler relations and the h-vector bounds.** Let $X$ be a finite
simplicial $(d-1)$-sphere whose vertex scheme is Eulerian of rank $d + 1$
(`EulerianComplex.IsEulerian (vertexScheme X.K) d`), and let $n, k \in \mathbb{N}$ with $k < d$.
If $h_j(X) \le \binom{n-d-1+j}{j}$ for every $j \le d$ (subtraction truncated at $0$), then
$f_k(X) \le$ `cyclicPolytopeFaceCount n d k`. -/
theorem faceCount_le_cyclicPolytopeFaceCount_of_isEulerian {n k : ℕ}
    (hE : EulerianComplex.IsEulerian (vertexScheme X.K) d)
    (hle : ∀ j ≤ d, hVector X j ≤ ((n - d - 1 + j).choose j : ℤ)) (hk : k < d) :
    faceCount X k ≤ cyclicPolytopeFaceCount n d k :=
  faceCount_le_cyclicPolytopeFaceCount_of_hVector_le X fun j hj =>
    EulerianComplex.le_cyclicH_of_symm (h := hVector X)
      (fun j hj => hVector_eq_hVector_sub_of_isEulerian X hE hj) hle (by omega)

end MathlibExt.Combinatorics.VertexScheme
