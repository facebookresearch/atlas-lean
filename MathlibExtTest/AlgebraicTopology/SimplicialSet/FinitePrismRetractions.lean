/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-! The two codegeneracies retract the middle-face attachment in the arrow category. -/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory Limits
open scoped Simplicial

namespace FinitePrismRetractions

/-- The middle face of the standard two-simplex. -/
abbrev face : (Δ[1] : SSet.{u}) ⟶ Δ[2] :=
  SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 3))

/-- The codegeneracy taking the middle vertex to zero. -/
abbrev backZero : (Δ[2] : SSet.{u}) ⟶ Δ[1] :=
  SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2))

/-- The codegeneracy taking the middle vertex to one. -/
abbrev backOne : (Δ[2] : SSet.{u}) ⟶ Δ[1] :=
  SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2))

theorem face_backZero : face.{u} ≫ backZero.{u} = 𝟙 _ := by
  change SSet.stdSimplex.{u}.map (SimplexCategory.δ (Fin.succ (0 : Fin 2))) ≫
    SSet.stdSimplex.{u}.map (SimplexCategory.σ (0 : Fin 2)) = 𝟙 _
  rw [← Functor.map_comp, SimplexCategory.δ_comp_σ_succ, CategoryTheory.Functor.map_id]

theorem face_backOne : face.{u} ≫ backOne.{u} = 𝟙 _ := by
  change SSet.stdSimplex.{u}.map (SimplexCategory.δ (Fin.castSucc (1 : Fin 2))) ≫
    SSet.stdSimplex.{u}.map (SimplexCategory.σ (1 : Fin 2)) = 𝟙 _
  rw [← Functor.map_comp, SimplexCategory.δ_comp_σ_self, CategoryTheory.Functor.map_id]

variable {P₀ P₁ : SSet.{u}}
  {t : (Δ[1] : SSet.{u}) ⟶ P₀} {s : P₀ ⟶ P₁} {b : (Δ[2] : SSet.{u}) ⟶ P₁}
  (square : IsPushout t face s b)

/-- The arrow from the marked input to the attached simplex in the caller's square. -/
def attach : Arrow.mk t ⟶ Arrow.mk b :=
  Arrow.homMk' face s square.w.symm

include square in
/-- Descend the identity on the old stage and the specified face retraction followed by `t`. -/
theorem endpoint_exists (back : (Δ[2] : SSet.{u}) ⟶ Δ[1])
    (section_eq : face.{u} ≫ back = 𝟙 _) :
    ∃ h : P₁ ⟶ P₀, s ≫ h = 𝟙 P₀ ∧ b ≫ h = back ≫ t :=
  square.exists_desc (𝟙 P₀) (back ≫ t) (by
    rw [Category.comp_id, ← Category.assoc, section_eq, Category.id_comp])

/-- The right component selected from the universal property of the supplied pushout. -/
def endpoint (back : (Δ[2] : SSet.{u}) ⟶ Δ[1])
    (section_eq : face.{u} ≫ back = 𝟙 _) : P₁ ⟶ P₀ :=
  (endpoint_exists square back section_eq).choose

theorem endpoint_legs (back : (Δ[2] : SSet.{u}) ⟶ Δ[1])
    (section_eq : face.{u} ≫ back = 𝟙 _) :
    s ≫ endpoint square back section_eq = 𝟙 P₀ ∧
      b ≫ endpoint square back section_eq = back ≫ t :=
  (endpoint_exists square back section_eq).choose_spec

/-- The whole retraction using codegeneracy zero and the corresponding endpoint descent. -/
def retractZero : Arrow.mk b ⟶ Arrow.mk t :=
  Arrow.homMk' backZero (endpoint square backZero face_backZero)
    (endpoint_legs square backZero face_backZero).2.symm

/-- The whole retraction using codegeneracy one and the corresponding endpoint descent. -/
def retractOne : Arrow.mk b ⟶ Arrow.mk t :=
  Arrow.homMk' backOne (endpoint square backOne face_backOne)
    (endpoint_legs square backOne face_backOne).2.symm

theorem retractZero_legs :
    s ≫ (retractZero square).right = 𝟙 P₀ ∧ b ≫ (retractZero square).right = backZero ≫ t :=
  endpoint_legs square backZero face_backZero

theorem retractOne_legs :
    s ≫ (retractOne square).right = 𝟙 P₀ ∧ b ≫ (retractOne square).right = backOne ≫ t :=
  endpoint_legs square backOne face_backOne

theorem attach_retractZero : attach square ≫ retractZero square = 𝟙 (Arrow.mk t) :=
  Arrow.hom_ext _ _ face_backZero (retractZero_legs square).1

theorem attach_retractOne : attach square ≫ retractOne square = 𝟙 (Arrow.mk t) :=
  Arrow.hom_ext _ _ face_backOne (retractOne_legs square).1

/-- The whole retractions are distinct: their left legs differ at the middle vertex. -/
theorem retractZero_ne_retractOne : retractZero square ≠ retractOne square := by
  intro equal
  have leftEq : backZero.{u} = backOne.{u} := congrArg (fun arrow => arrow.left) equal
  have ordinalEq : SimplexCategory.σ (0 : Fin 2) = SimplexCategory.σ (1 : Fin 2) :=
    (SSet.stdSimplex.{u}).map_injective leftEq
  have middleEq := congrArg (fun g : (⦋2⦌ : SimplexCategory) ⟶ ⦋1⦌ => g (1 : Fin 3)) ordinalEq
  simp only [SimplexCategory.σ_apply] at middleEq
  exact (by decide : (0 : Fin 2).predAbove (1 : Fin 3) ≠ (1 : Fin 2).predAbove (1 : Fin 3))
    middleEq

end FinitePrismRetractions
