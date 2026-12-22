/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.SimplicialSet.BoundaryVertexReadback

/-!
# Client: the base point of a based simplex of degree `1`

A based `1`-simplex `s : X.PtSimplex 1 x` satisfies the relative boundary equation
`∂Δ[1].ι ≫ s.map = const ⟨x, _⟩ ≫ (ofSimplex x).ι`, the vertex `0` of `Δ[1]` lies in `∂Δ[1]`,
and `s.map` sends it to `x`. In degree `0` there is no such constraint: `∂Δ[0] = ⊥`, and based
`0`-simplices at `x` correspond to all vertices of `X`.
-/

open CategoryTheory Simplicial

namespace BoundaryVertexReadbackClient

open SSet

variable {X : SSet.{0}} {x : X _⦋0⦌}

/-- The vertex `0` of `Δ[1]` lies in `∂Δ[1]`. -/
example : stdSimplex.obj₀Equiv.symm (0 : Fin 2) ∈ (boundary.{0} 1).obj (Opposite.op ⦋0⦌) :=
  vertex_zero_mem_boundary 0

/-- Degree `1`: the relative boundary equation and the base-point readback at the vertex `0`. -/
example (s : X.PtSimplex 1 x) :
    (boundary.{0} 1).ι ≫ s.map =
        SSet.const (X := (boundary.{0} 1 : SSet.{0})) (Y := (Subcomplex.ofSimplex x : SSet.{0}))
          ⟨x, Subcomplex.mem_ofSimplex_obj x⟩ ≫ (Subcomplex.ofSimplex x).ι ∧
      s.map.app (Opposite.op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x :=
  ⟨s.comm, s.map_app_vertex_zero⟩

/-- The constant endomorphism of `⦋0⦌` is the identity. -/
example : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := simplexCategory_const_zero_zero

/-- Degree `0` control (stock names only): the boundary of `Δ[0]` is empty, and every vertex `y`
of `X` is the value of a based `0`-simplex at `x`, so no base-point readback holds in degree `0`. -/
example (y : X _⦋0⦌) :
    boundary.{0} 0 = ⊥ ∧ PtSimplex.equiv₀ x ((PtSimplex.equiv₀ x).symm y) = y :=
  ⟨boundary_zero, Equiv.apply_symm_apply _ _⟩

end BoundaryVertexReadbackClient
