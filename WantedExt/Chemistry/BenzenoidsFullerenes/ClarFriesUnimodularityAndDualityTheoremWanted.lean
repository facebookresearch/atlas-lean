/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Domains.Chemistry.BenzenoidsFullerenes.BenzenoidFullereneModels

/-!
# Abeledo–Atkinson Clar–Fries LP integrality and duality theorem

The Clar number of a Kekuléan benzenoid equals the optimum of the linear-programming
relaxation of the Hansen–Zheng integer program, because its constraint matrix is unimodular;
LP duality gives a min–max formula, and the Clar number never exceeds the Fries number.

The constraint matrix `𝐀` has rows indexed by the vertices of `B` and columns by the disjoint
union of the hexagons and the edges of `B`; a column vector `z = (x, y)` lists a value for each
hexagon (`x`) and for each edge (`y`).

Source: H. Abeledo and G. W. Atkinson, *Unimodularity of the Clar number problem*, Linear
Algebra and its Applications 420 (2007), 441–448, https://doi.org/10.1016/j.laa.2006.07.026.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace WantedExt.Chemistry.BenzenoidsFullerenes

open Domains.Chemistry.BenzenoidsFullerenes

/-- The Hansen–Zheng constraint matrix `𝐀` of a benzenoid system, of shape
`V × (𝓗 ⊔ E)`: `𝐀 v s = 1` if `v` is a vertex of the hexagon `s`, `𝐀 v e = 1` if `v` is an end
of the edge `e`, and all other entries are `0`.

Source: H. Abeledo and G. W. Atkinson, Linear Algebra and its Applications 420 (2007), 441–448,
https://doi.org/10.1016/j.laa.2006.07.026. -/
def clarFriesMatrix (B : BenzenoidSystem) : Matrix B.Vertex (B.Hexagon ⊕ B.graph.edgeSet) ℤ :=
  Matrix.of fun v =>
    Sum.elim (fun s => if v.1 ∈ hexagonVertices s.1 then 1 else 0)
      (fun e => if v ∈ (e : Sym2 B.Vertex) then 1 else 0)

/-- Clar–Fries, part 1: for a Kekuléan benzenoid the optimum of the Hansen–Zheng integer
program `max {∑_s x_s : 𝐀 (x, y) = 1, x, y ∈ {0, 1}}` is the Clar number.

Source: H. Abeledo and G. W. Atkinson, Linear Algebra and its Applications 420 (2007), 441–448,
https://doi.org/10.1016/j.laa.2006.07.026. -/
public theorem_wanted clarFries_integerProgram (B : BenzenoidSystem) [DecidableRel B.graph.Adj]
    (hK : 0 < kekuleCount B.graph) :
    IsGreatest {n : ℤ | ∃ z : B.Hexagon ⊕ B.graph.edgeSet → ℤ, (∀ c, z c = 0 ∨ z c = 1) ∧
      (clarFriesMatrix B).mulVec z = (fun _ => 1) ∧ ∑ s : B.Hexagon, z (Sum.inl s) = n}
      (B.clarNumber : ℤ)

/-- Clar–Fries, part 2 (unimodularity): for a Kekuléan benzenoid, `𝐀` has rank `|V| - 1` over
`ℚ`, and for every row `r` the matrix `𝐀'` obtained by deleting row `r` has full row rank
`|V| - 1`, and every nonsingular square submatrix of `𝐀'` of maximal size `|V| - 1` (a basis)
has determinant `±1`.

Source: H. Abeledo and G. W. Atkinson, Linear Algebra and its Applications 420 (2007), 441–448,
https://doi.org/10.1016/j.laa.2006.07.026. -/
public theorem_wanted clarFries_unimodular (B : BenzenoidSystem) [DecidableRel B.graph.Adj]
    (hK : 0 < kekuleCount B.graph) :
    ((clarFriesMatrix B).map (Int.cast : ℤ → ℚ)).rank = B.vertices.card - 1 ∧
      ∀ r : B.Vertex,
        (((clarFriesMatrix B).submatrix (fun v : {v : B.Vertex // v ≠ r} => v.1) id).map
          (Int.cast : ℤ → ℚ)).rank = B.vertices.card - 1 ∧
        ∀ c : {v : B.Vertex // v ≠ r} → B.Hexagon ⊕ B.graph.edgeSet,
          ((clarFriesMatrix B).submatrix (fun v : {v : B.Vertex // v ≠ r} => v.1) c).det ≠ 0 →
            ((clarFriesMatrix B).submatrix (fun v : {v : B.Vertex // v ≠ r} => v.1) c).det = 1 ∨
              ((clarFriesMatrix B).submatrix (fun v : {v : B.Vertex // v ≠ r} => v.1) c).det = -1

/-- Clar–Fries, part 2 (integrality): for a Kekuléan benzenoid every vertex (extreme point) of
the polytope `{z ≥ 0 : 𝐀 z = 1}` is a `0/1` vector, and the linear-programming relaxation
`max {∑_s x_s : 𝐀 (x, y) = 1, x, y ≥ 0}` has optimum `Cl(B)`.

Source: H. Abeledo and G. W. Atkinson, Linear Algebra and its Applications 420 (2007), 441–448,
https://doi.org/10.1016/j.laa.2006.07.026. -/
public theorem_wanted clarFries_relaxation (B : BenzenoidSystem) [DecidableRel B.graph.Adj]
    (hK : 0 < kekuleCount B.graph) :
    (∀ z ∈ Set.extremePoints ℝ {z : B.Hexagon ⊕ B.graph.edgeSet → ℝ |
        0 ≤ z ∧ ((clarFriesMatrix B).map (Int.cast : ℤ → ℝ)).mulVec z = fun _ => 1},
      ∀ c, z c = 0 ∨ z c = 1) ∧
    IsGreatest {a : ℝ | ∃ z : B.Hexagon ⊕ B.graph.edgeSet → ℝ, 0 ≤ z ∧
      ((clarFriesMatrix B).map (Int.cast : ℤ → ℝ)).mulVec z = (fun _ => 1) ∧
      ∑ s : B.Hexagon, z (Sum.inl s) = a} (B.clarNumber : ℝ)

/-- Clar–Fries, part 3 (duality): for a Kekuléan benzenoid,
`Cl(B) = min {∑_v w_v : w ∈ ℝ^V, ∑_{v ∈ V(s)} w_v ≥ 1 for every hexagon s,
w_u + w_v ≥ 0 for every edge uv}`.

Source: H. Abeledo and G. W. Atkinson, Linear Algebra and its Applications 420 (2007), 441–448,
https://doi.org/10.1016/j.laa.2006.07.026. -/
public theorem_wanted clarFries_duality (B : BenzenoidSystem) (hK : 0 < kekuleCount B.graph) :
    IsLeast {a : ℝ | ∃ w : B.Vertex → ℝ,
      (∀ s : B.Hexagon,
        1 ≤ ∑ v ∈ Finset.univ.filter (fun v : B.Vertex => v.1 ∈ hexagonVertices s.1), w v) ∧
      (∀ u v : B.Vertex, B.graph.Adj u v → 0 ≤ w u + w v) ∧ ∑ v, w v = a} (B.clarNumber : ℝ)

/-- Clar–Fries, part 4: for a Kekuléan benzenoid, `Cl(B) ≤ Fr(B)`.

Source: H. Abeledo and G. W. Atkinson, Linear Algebra and its Applications 420 (2007), 441–448,
https://doi.org/10.1016/j.laa.2006.07.026. -/
public theorem_wanted clarNumber_le_friesNumber (B : BenzenoidSystem)
    (hK : 0 < kekuleCount B.graph) : B.clarNumber ≤ B.friesNumber

/-- Without a Kekulé structure the Hansen–Zheng program is infeasible, since every hexagon has a
perfect matching.

Source: H. Abeledo and G. W. Atkinson, Linear Algebra and its Applications 420 (2007), 441–448,
https://doi.org/10.1016/j.laa.2006.07.026. -/
public theorem_wanted clarFries_infeasible (B : BenzenoidSystem) [DecidableRel B.graph.Adj]
    (hK : kekuleCount B.graph = 0) :
    ¬ ∃ z : B.Hexagon ⊕ B.graph.edgeSet → ℤ, (∀ c, z c = 0 ∨ z c = 1) ∧
      (clarFriesMatrix B).mulVec z = fun _ => 1

end WantedExt.Chemistry.BenzenoidsFullerenes
