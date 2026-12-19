/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`LeanEval/Combinatorics/DehnSommerville.lean` (leanprover/lean-eval, revision
38361be884302c7edce1908c4aef8296eb2cb27e, problem `dehn_sommerville`), for the statement of
`dehn_sommerville`.
Copyright 2026 Lean FRO, LLC.
Authors: Kim Morrison (lean-eval submissions).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import MathlibExt.Analysis.Convex.SimplicialComplex.EulerCharacteristic
public import MathlibExt.Combinatorics.SimplicialSphereVertexScheme

/-!
# The Dehn–Sommerville equations for simplicial spheres

`dehn_sommerville`: the h-vector of a finite simplicial `(d-1)`-sphere is symmetric,
`h_j = h_{d-j}`.

The proof checks the Euler relations of the vertex scheme of the sphere
(`MathlibExt.Combinatorics.DehnSommerville.isEulerian_vertexScheme`) and then applies the
Dehn–Sommerville equations for Eulerian complexes
(`MathlibExt.Combinatorics.VertexScheme.hVector_eq_hVector_sub_of_isEulerian`). With
coefficients in `ℤ/2`:

* every facet `σ` has `d` vertices: at its barycenter the open simplex of `σ` is a Euclidean
  chart of dimension `#σ - 1` and the sphere has a chart of dimension `d - 1`, and invariance of
  dimension identifies them (`AlgebraicTopology.HasEuclideanChartAt.dim_eq`);
* the Euler–Poincaré formula
  (`Geometry.SimplicialComplex.zmodTwo_singularEulerChar_space`) and $\chi(S^{d-1}) = 1 - (-1)^d$
  give $1 + \sum_t (-1)^{\#t} = (-1)^d$, the sum running over the faces of `X`;
* for a face `s` with barycenter `p`,
  $-\sum_{t \supseteq s} (-1)^{\#t} = \chi(X, X \setminus \{p\}) = -(-1)^d$
  (`Geometry.SimplicialComplex.zmodTwo_relativeSingularEulerChar_compl_centroid` and
  `AlgebraicTopology.zmodTwo_localEulerChar_of_homeomorph_sphere'`).

## Implementation notes

The statement keeps the full name it had in the former wanted module, so the namespace still reads
`DehnSommervilleWanted` and repeats `Combinatorics`; the `dupNamespace` linter is turned off for
this declaration only.
-/

@[expose] public section

open MathlibExt.Combinatorics.SimplicialSphereShared
open Geometry.SimplicialComplex AlgebraicTopology

namespace MathlibExt.Combinatorics.DehnSommerville

/-- For natural numbers `b ≤ a`, $(-1)^{a - b} = (-1)^a (-1)^b$. -/
private theorem neg_one_pow_sub_eq_mul {a b : ℕ} (h : b ≤ a) :
    (-1 : ℤ) ^ (a - b) = (-1) ^ a * (-1) ^ b := by
  conv_rhs => rw [← Nat.sub_add_cancel h, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

/-- **Euler relations for simplicial spheres.** For a finite simplicial $m$-sphere $X$ (a finite
geometric simplicial complex in $\mathbb{R}^{m+1}$ whose underlying space is homeomorphic to the
unit sphere), the vertex scheme of $X$ is Eulerian of rank $m + 2$: every facet of $X$ has
$m + 1$ vertices, and for every face $F$ of the vertex scheme (the empty face included),
$\sum_{G \supseteq F} (-1)^{\#G - \#F} = (-1)^{m + 1 - \#F}$. -/
theorem isEulerian_vertexScheme {m : ℕ} (X : FiniteSimplicialSphere (m + 1)) :
    MathlibExt.Combinatorics.EulerianComplex.IsEulerian
      (MathlibExt.Combinatorics.VertexScheme.vertexScheme X.K) (m + 1) := by
  classical
  obtain ⟨h⟩ := X.sphere_homeomorph
  have hK := X.finite_faces
  have hne : X.K.faces.Nonempty := by
    obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin (m + 1))))
      (r := 1)).2 zero_le_one
    obtain ⟨s, hs, -⟩ := mem_space_iff.1 (h.symm ⟨x, hx⟩).2
    exact ⟨s, hs⟩
  have hfacet : ∀ σ ∈ X.K.facets, σ.card = m + 1 := by
    intro σ hσ
    have hc : HasEuclideanChartAt (σ.card - 1)
        (⟨σ.centroid ℝ id, centroid_mem_space (facets_subset hσ)⟩ : X.K.space) := by
      obtain ⟨U, V, hU, hV, hxU, he⟩ := exists_isOpen_homeomorph_of_mem_facets hK hσ
      exact ⟨U, V, hU, hxU, hV, he⟩
    have hdim := hc.dim_eq (hasEuclideanChartAt_of_homeomorph_sphere h _)
    have := Finset.card_pos.2 (X.K.nonempty_of_mem_faces (facets_subset hσ))
    omega
  rw [MathlibExt.Combinatorics.VertexScheme.isEulerian_vertexScheme_iff hK hne]
  refine ⟨hfacet, ?_, fun s hs => ?_⟩
  · obtain ⟨-, hχ⟩ := zmodTwo_singularEulerChar_space hK
    obtain ⟨-, hχs⟩ := zmodTwo_singularEulerChar_of_homeomorph_sphere' h
    have := hχ.symm.trans hχs
    linarith
  · obtain ⟨-, hloc⟩ := zmodTwo_relativeSingularEulerChar_compl_centroid hK hs
    obtain ⟨-, hlocs⟩ := zmodTwo_localEulerChar_of_homeomorph_sphere' h
      ⟨s.centroid ℝ id, centroid_mem_space hs⟩
    have key : ∑ t ∈ hK.toFinset with s ⊆ t, (-1 : ℤ) ^ t.card = (-1) ^ (m + 1) := by
      have := hloc.symm.trans hlocs
      linarith
    obtain ⟨σ, hσ, hsσ⟩ := exists_mem_facets_superset hK hs
    have hle : s.card ≤ m + 1 := by
      have := Finset.card_le_card hsσ
      rwa [hfacet σ hσ] at this
    rw [neg_one_pow_sub_eq_mul hle, ← key, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t ht => ?_
    exact neg_one_pow_sub_eq_mul (Finset.card_le_card (Finset.mem_filter.1 ht).2)

end MathlibExt.Combinatorics.DehnSommerville

namespace MathlibExt.Combinatorics.DehnSommervilleWanted
namespace Combinatorics.DehnSommerville

set_option linter.dupNamespace false in
/-- **Dehn–Sommerville equations.** Let $X$ be a finite simplicial $(d-1)$-sphere, that is, a
finite geometric simplicial complex in $\mathbb{R}^d$ whose underlying space is homeomorphic to
the unit sphere of $\mathbb{R}^d$. Then for every natural number $j \le d$, the h-vector of $X$
satisfies $h_j = h_{d-j}$. Here $h_j = \sum_{i=0}^{j} (-1)^{j-i} \binom{d-i}{j-i} f_{i-1}$,
where $f_{-1} = 1$ and $f_k$ is the number of $k$-dimensional faces of $X$.

Source: M. Dehn (1905); D. M. Y. Sommerville (1927); see Stanley, *Combinatorics and Commutative
Algebra*. Knill, *Some fundamental theorems in mathematics*, §142. Via leanprover/lean-eval@38361be,
problem `dehn_sommerville`. -/
public theorem dehn_sommerville
    {d j : ℕ} (X : FiniteSimplicialSphere d) (hj : j ≤ d) :
    hVector X j = hVector X (d - j) := by
  cases d with
  | zero =>
    obtain rfl : j = 0 := Nat.le_zero.1 hj
    rfl
  | succ m =>
    exact MathlibExt.Combinatorics.VertexScheme.hVector_eq_hVector_sub_of_isEulerian X
      (MathlibExt.Combinatorics.DehnSommerville.isEulerian_vertexScheme X) hj

end Combinatorics.DehnSommerville

end MathlibExt.Combinatorics.DehnSommervilleWanted
