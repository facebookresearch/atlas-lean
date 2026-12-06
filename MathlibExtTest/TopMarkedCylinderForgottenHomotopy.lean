/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.AlgebraicTopology.SimplicialSet.Marked.TopMarkedCylinder
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

/-!
# The endpoint homotopy of the forgotten top-marked cylinder

The whole product arm, not either endpoint section, gives a simplicial homotopy
between the two forgotten endpoint sections on `Δ[1]`. Its interval coordinate
varies along the diagonal edge. Composing with the original marked contraction
forgets that coordinate and gives the constant homotopy of the identity.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory
open scoped Simplicial

universe u

namespace MathlibExtTest.TopMarkedCylinderForgottenHomotopy

open SSet.Marked

private abbrev X : SSet.{u} := Δ[1]
private abbrev A := min X.{u}
private abbrev C := topMarkedCylinder A.{u}
private abbrev D := SSet.Marked.forget.obj C.{u}

private def bottom : X.{u} ⟶ D.{u} :=
  SSet.Marked.forget.map (markedCylinderBottom A.{u} ≫ topMarkedCylinderInl A.{u})

private def top : X.{u} ⟶ D.{u} := SSet.Marked.forget.map (topMarkedCylinderInr A.{u})

private def endpointHomotopy : SSet.Homotopy bottom.{u} top.{u} := by
  unfold SSet.Homotopy
  refine
    { h := SSet.Marked.forget.map (topMarkedCylinderInl A.{u})
      h₀ := rfl
      h₁ := ?_
      rel := ?_ }
  · change (SSet.ι₁ : X.{u} ⟶ D.{u}) ≫ 𝟙 D.{u} = SSet.ι₁
    exact Category.comp_id _
  · ext degree : 1
    apply TypeCat.homEquiv.injective
    funext simplex
    exact (show False from simplex.1.property).elim

private def markedContraction : C.{u} ⟶ max X.{u} :=
  topMarkedCylinderDesc (toMax (prodFst A.{u} A.{u}).hom) (𝟙 _) (by
    apply Hom.ext
    change (SSet.ι₁ : X.{u} ⟶ D.{u}) ≫ fst X.{u} X.{u} = 𝟙 X.{u} ≫ 𝟙 X.{u}
    exact (SSet.ι₁_fst X.{u}).trans (Category.id_comp _).symm)

private def diagonalEdge : (X.{u} ⊗ X.{u}) _⦋1⦌ :=
  let edge : X.{u} _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  (edge, edge)

/-- The diagonal retains the interval edge before contraction; the whole composite loses it. -/
private theorem forgotten_homotopy_comparison :
    (let time : (Δ[1] : SSet.{u}) _⦋1⦌ :=
       (endpointHomotopy.{u}.h.app (Opposite.op ⦋1⦌) diagonalEdge.{u}).2
     (time (0 : Fin 2), time (1 : Fin 2)) = (0, 1)) ∧
    endpointHomotopy.{u}.h ≫ SSet.Marked.forget.map markedContraction.{u} = fst X.{u} X.{u} := by
  refine ⟨rfl, ?_⟩
  change 𝟙 D.{u} ≫ fst X.{u} X.{u} = fst X.{u} X.{u}
  exact Category.id_comp _

end MathlibExtTest.TopMarkedCylinderForgottenHomotopy
