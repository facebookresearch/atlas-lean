/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`LeanEval/Combinatorics/UpperBoundSimplicialSpheres.lean` (leanprover/lean-eval, revision
38361be884302c7edce1908c4aef8296eb2cb27e, problem `upper_bound_simplicial_spheres`), for the
statement of `upper_bound_theorem_simplicial_spheres`.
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

public import MathlibExt.AlgebraicTopology.SimplicialComplex.SingularComparisonCohenMacaulay
public import MathlibExt.Combinatorics.CyclicPolytopeFaceCount
public import MathlibExt.Combinatorics.DehnSommerville
public import MathlibExt.Combinatorics.SimplicialSphereFaceCountBounds
public import MathlibExt.Combinatorics.StanleyReisner.HilbertFunction
public import MathlibExt.Combinatorics.StanleyReisner.Reisner

/-!
# Upper bound theorem for simplicial spheres

`upper_bound_theorem_simplicial_spheres` (Stanley 1975): every face number `f_k` of a finite
simplicial `(d-1)`-sphere with `n` vertices is at most the face number of the cyclic polytope
`C(n, d)`.

The proof follows Stanley's, on the vertex scheme `K` of the sphere `X`
(`MathlibExt.Combinatorics.VertexScheme.vertexScheme`):

* `K` is Eulerian of rank `d + 1`
  (`MathlibExt.Combinatorics.DehnSommerville.isEulerian_vertexScheme`), so it is pure with facets
  of `d` elements and its h-vector is symmetric, `h_j = h_{d-j}`;
* `K` is Cohen–Macaulay over `ℚ`
  (`MathlibExt.AlgebraicTopology.SimplicialComplex.isCohenMacaulayOverRat_vertexScheme`), so by
  Reisner's criterion its face ring has a regular sequence of `d` linear forms
  (`StanleyReisner.exists_isLinearRegularSequence_of_isCohenMacaulayOverRat`);
* the Hilbert function of the quotient by that sequence gives `h_j ≤ C(n - d + j - 1, j)`
  (`MathlibExt.Combinatorics.StanleyReisner.hVector_le_choose_of_isLinearRegularSequence`), at
  most `C(n - d - 1 + j, j)` with truncated subtraction;
* with the symmetry this is `h_j ≤ cyclicH n d j`, and the face numbers are nonnegative
  combinations of the entries of the h-vector
  (`MathlibExt.Combinatorics.VertexScheme.faceCount_le_cyclicPolytopeFaceCount_of_isEulerian`).

## Implementation notes

The statement keeps the full name it had in the former wanted module, so the namespace still reads
`UpperBoundSimplicialSpheresWanted` and repeats `Combinatorics`; the `dupNamespace` linter is
turned off for the two declarations kept from that module only.
-/

@[expose] public section

open MathlibExt.Combinatorics.SimplicialSphereShared
open MathlibExt.Combinatorics.VertexScheme

namespace MathlibExt.Combinatorics.UpperBoundSimplicialSpheresWanted
namespace Combinatorics
namespace UpperBoundSimplicialSpheresProblem

set_option linter.dupNamespace false in
/-- **Euclidean space $\mathbb{R}^d$.** For a natural number $d$, the real Euclidean space
$\mathbb{R}^d$ of dimension $d$ with its standard inner product; it is the ambient space of a
$(d-1)$-dimensional sphere. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

set_option linter.dupNamespace false in
/-- **Upper bound theorem for simplicial spheres.** Let $d$, $n$ and $k$ be natural numbers
with $k < d$, and let $X$ be a finite simplicial $(d-1)$-sphere, that is, a finite geometric
simplicial complex in $\mathbb{R}^d$ whose underlying space is homeomorphic to the unit sphere
of $\mathbb{R}^d$. If $X$ has $n$ vertices, then the number of $k$-dimensional faces of $X$
(faces with $k + 1$ vertices) is at most
$$
\sum_{j=0}^{k+1} \binom{d-j}{k+1-j} \binom{n-d-1+m_j}{m_j}, \qquad m_j = \min(j, d-j),
$$
with subtraction truncated at $0$; for $n \ge d + 1$ this is the number of $k$-dimensional
faces of the cyclic polytope $C(n, d)$.

Source: R.P. Stanley, 'The upper bound conjecture and Cohen–Macaulay rings', Studies in Appl. Math.
54 (1975) 135–142. Conjecture: T.S. Motzkin (1957); polytope case: P. McMullen, 'The maximum numbers
of faces of a convex polytope', Mathematika 17 (1970) 179–184. §142 in O. Knill, *Some Fundamental
Theorems in Mathematics*
(https://people.math.harvard.edu/~knill/graphgeometry/papers/fundamental.pdf). Via
leanprover/lean-eval@38361be, problem `upper_bound_simplicial_spheres`. -/
theorem upper_bound_theorem_simplicial_spheres
    {d n k : ℕ} (X : FiniteSimplicialSphere d)
    (_hn : faceCount X 0 = n) (_hk : k < d) :
    faceCount X k ≤ cyclicPolytopeFaceCount n d k := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hE := DehnSommerville.isEulerian_vertexScheme X
  have hS := isSimplicialComplex_vertexScheme X.finite_faces
  have hpure : ∀ σ ∈ X.K.facets, σ.card = m + 1 := fun σ hσ =>
    MathlibExt.AlgebraicTopology.SimplicialComplex.card_eq_of_mem_facets X hσ
  obtain ⟨ℓ, hlen, hℓ⟩ := StanleyReisner.exists_isLinearRegularSequence_of_isCohenMacaulayOverRat hS
    (MathlibExt.AlgebraicTopology.SimplicialComplex.isCohenMacaulayOverRat_vertexScheme X) hE.1
  have hcard : (StanleyReisner.vertexSet (vertexScheme X.K)).card = n := by
    rw [StanleyReisner.vertexSet, Finset.sup_eq_biUnion, card_biUnion_vertexScheme X.finite_faces,
      ← faceCount_zero_eq_ncard_vertices, _hn]
  refine faceCount_le_cyclicPolytopeFaceCount_of_isEulerian X hE (fun j _ => ?_) _hk
  rw [hVector_eq_hVector_vertexScheme, ← hcard]
  refine (StanleyReisner.hVector_le_choose_of_isLinearRegularSequence hS
    (fun σ hσ => MathlibExt.AlgebraicTopology.SimplicialComplex.card_le_of_mem_vertexScheme
      X.finite_faces hpure hσ) hℓ hlen j).trans ?_
  exact_mod_cast Nat.choose_le_choose j (by omega)

end UpperBoundSimplicialSpheresProblem
end Combinatorics

end MathlibExt.Combinatorics.UpperBoundSimplicialSpheresWanted
