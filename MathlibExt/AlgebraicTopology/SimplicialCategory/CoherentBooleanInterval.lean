/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentHomObjects

/-!
# The two paths in the coherent two-simplex

The interval from 0 to 2 in the three-element ordinal has an endpoint-only path and a path
through 1. Their inclusion gives a noninvertible arrow in the path poset and a one-simplex
between distinct vertices of its nerve. The standard-simplex Hom isomorphism transports these
vertices and their two faces to coherent realization.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial

namespace CategoryTheory.CoherentRealization.BooleanInterval

/-- The poset of endpoint-containing paths from 0 to 2 in ULift (Fin 3). -/
abbrev Path02 := SimplicialThickening.Path (ULift.up.{u} (0 : Fin 3)) (ULift.up.{u} (2 : Fin 3))

/-- The path with vertex set {0, 2}. -/
def direct : Path02.{u} where
  I := {ULift.up 0, ULift.up 2}
  left := by simp
  right := by simp
  left_le k _ := by change (0 : Fin 3) ≤ k.down; exact Fin.zero_le _
  le_right k _ := by change k.down ≤ (2 : Fin 3); exact Fin.le_last _

/-- The path with vertex set {0, 1, 2}. -/
def through : Path02.{u} where
  I := Set.univ
  left_le k _ := by change (0 : Fin 3) ≤ k.down; exact Fin.zero_le _
  le_right k _ := by change k.down ≤ (2 : Fin 3); exact Fin.le_last _

/-- In `ULift.{u} (Fin 3)`, the endpoint-only path from `ULift.up 0` to `ULift.up 2` differs from
the path containing all three vertices. -/
theorem direct_ne_through : direct.{u} ≠ through := by
  intro h
  have hm : ULift.up (1 : Fin 3) ∈ direct.{u}.I := by rw [h]; trivial
  simp [direct] at hm

/-- The inclusion of the endpoint-only path in the path through vertex 1. -/
def alpha : direct.{u} ⟶ through := ⟨⟨⟨Set.subset_univ _⟩⟩⟩

/-- The inclusion direct ⟶ through is not an isomorphism of the path poset. -/
theorem alpha_not_isIso : ¬ IsIso alpha.{u} := by
  intro h
  let _ : IsIso alpha.{u} := h
  have hm : ULift.up (1 : Fin 3) ∈ direct.{u}.I :=
    (inv alpha).hom.down.down (Set.mem_univ _)
  simp [direct] at hm

/-- The vertex of the path nerve represented by direct. -/
def directVertex : (nerve Path02.{u}) _⦋0⦌ := ComposableArrows.mk₀ direct

/-- The vertex of the path nerve represented by through. -/
def throughVertex : (nerve Path02.{u}) _⦋0⦌ := ComposableArrows.mk₀ through

/-- The nerve one-simplex represented by the inclusion direct ⟶ through. -/
def alphaCell : (nerve Path02.{u}) _⦋1⦌ := ComposableArrows.mk₁ alpha

/-- The nerve vertices represented by direct and through are distinct. -/
theorem directVertex_ne_throughVertex : directVertex.{u} ≠ throughVertex := by
  intro h
  exact direct_ne_through (congrArg (fun p : ComposableArrows Path02.{u} 0 => p.obj 0) h)

/-- The source face δ₁ of alphaCell is directVertex. -/
theorem alphaCell_source : (nerve Path02.{u}).δ 1 alphaCell = directVertex :=
  ComposableArrows.ext₀ rfl

/-- The target face δ₀ of alphaCell is throughVertex. -/
theorem alphaCell_target : (nerve Path02.{u}).δ 0 alphaCell = throughVertex :=
  ComposableArrows.ext₀ rfl

/-- The Hom simplicial set from vertex 0 to vertex 2 in the coherent realization of Δ[2]. -/
abbrev realizedHom :=
  hom (SSet.stdSimplex.{u}.obj ⦋2⦌)
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0))
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2))

/-- The coherent-realization vertex corresponding to the endpoint-only path. -/
def realizedDirect : realizedHom.{u} _⦋0⦌ := (simplexHomIso ⦋2⦌ 0 2).inv.app (op ⦋0⦌) directVertex

/-- The coherent-realization vertex corresponding to the path through 1. -/
def realizedThrough : realizedHom.{u} _⦋0⦌ := (simplexHomIso ⦋2⦌ 0 2).inv.app (op ⦋0⦌) throughVertex

/-- The coherent-realization one-simplex corresponding to direct ⟶ through. -/
def realizedAlpha : realizedHom.{u} _⦋1⦌ := (simplexHomIso ⦋2⦌ 0 2).inv.app (op ⦋1⦌) alphaCell

/-- The standard-simplex Hom isomorphism sends realizedDirect to directVertex. -/
theorem read_realizedDirect : (simplexHomIso.{u} ⦋2⦌ 0 2).hom.app (op ⦋0⦌)
  realizedDirect = directVertex :=
  congr($((simplexHomIso ⦋2⦌ 0 2).inv_hom_id).app (op ⦋0⦌) directVertex)

/-- The standard-simplex Hom isomorphism sends realizedThrough to throughVertex. -/
theorem read_realizedThrough : (simplexHomIso.{u} ⦋2⦌ 0 2).hom.app (op ⦋0⦌)
  realizedThrough = throughVertex :=
  congr($((simplexHomIso ⦋2⦌ 0 2).inv_hom_id).app (op ⦋0⦌) throughVertex)

/-- The standard-simplex Hom isomorphism sends realizedAlpha to alphaCell. -/
theorem read_realizedAlpha : (simplexHomIso.{u} ⦋2⦌ 0 2).hom.app (op ⦋1⦌)
  realizedAlpha = alphaCell :=
  congr($((simplexHomIso ⦋2⦌ 0 2).inv_hom_id).app (op ⦋1⦌) alphaCell)

/-- The two path vertices are distinct in the realized Hom simplicial set. -/
theorem realizedDirect_ne_realizedThrough : realizedDirect.{u} ≠ realizedThrough := by
  intro h
  exact directVertex_ne_throughVertex (read_realizedDirect.symm.trans
    ((congrArg (fun a => (simplexHomIso.{u} ⦋2⦌ 0 2).hom.app (op ⦋0⦌) a) h).trans
      read_realizedThrough))

/-- The source face δ₁ of realizedAlpha is realizedDirect. -/
theorem realizedAlpha_source : realizedHom.{u}.δ 1 realizedAlpha = realizedDirect := by
  have h := congr($((simplexHomIso.{u} ⦋2⦌ 0 2).inv.naturality (SimplexCategory.δ 1).op) alphaCell)
  exact h.symm.trans (congrArg (fun a => (simplexHomIso.{u} ⦋2⦌ 0 2).inv.app (op
    ⦋0⦌) a) alphaCell_source)

/-- The target face δ₀ of realizedAlpha is realizedThrough. -/
theorem realizedAlpha_target : realizedHom.{u}.δ 0 realizedAlpha = realizedThrough := by
  have h := congr($((simplexHomIso.{u} ⦋2⦌ 0 2).inv.naturality (SimplexCategory.δ 0).op) alphaCell)
  exact h.symm.trans (congrArg (fun a => (simplexHomIso.{u} ⦋2⦌ 0 2).inv.app (op
    ⦋0⦌) a) alphaCell_target)

end CategoryTheory.CoherentRealization.BooleanInterval
