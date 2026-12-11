/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ArrowVertexModels
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction

meta import Mathlib.Tactic.FinCases

/-!
# Exact target-vertex inflation

The target-supported arrow diagram is left adjoint to target evaluation.
It preserves finite limits by actual pointwise evaluation and preserves
colimits by the adjunction. The identity-arrow functor is also left
adjoint to source evaluation. These adjunctions compute the coefficient
Ext groups needed for Yoneda composition with the vertex extension.

Place: CategoryTheory/homological-algebra/resolutions-and-derived-functors |
  Ext groups and their computation by resolutions
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits ComposableArrows Abelian
open scoped ZeroObject

universe u v e e' w w'

namespace CategoryTheory.ArrowVertex

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- The target vertex is left adjoint to evaluation at the target. -/
def targetEvalAdjunction : target C ⊣ evalTarget C :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A B =>
        { toFun := fun f => f.app 1
          invFun := fun f => ComposableArrows.homMk₁ 0 f (by
            change (0 : 0 ⟶ A) ≫ f = (0 : 0 ⟶ B.obj' 0) ≫ B.map' 0 1
            simp)
          left_inv := by
            intro f
            apply ComposableArrows.hom_ext₁
            · change (0 : 0 ⟶ B.obj' 0) = f.app 0
              exact (isZero_zero C).eq_of_src _ _
            · rfl
          right_inv := by intro f; rfl }
      homEquiv_naturality_left_symm := by
        intro A A' B f g
        apply ComposableArrows.hom_ext₁
        · change (0 : 0 ⟶ B.obj' 0) = (0 : 0 ⟶ 0) ≫ (0 : 0 ⟶ B.obj' 0)
          simp
        · rfl
      homEquiv_naturality_right := by intros; rfl }

instance : (target C).IsLeftAdjoint := ⟨evalTarget C, ⟨targetEvalAdjunction C⟩⟩

/-- The identity-arrow diagram is left adjoint to source evaluation. -/
def diagonalSourceAdjunction : diagonal C ⊣ evalSource C :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A B =>
        { toFun := fun f => f.app 0
          invFun := fun f => ComposableArrows.homMk₁ f (f ≫ B.map' 0 1) (by simp)
          left_inv := by
            intro f
            apply ComposableArrows.hom_ext₁
            · rfl
            · change f.app 0 ≫ B.map' 0 1 = f.app 1
              have h := f.naturality (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
              change 𝟙 A ≫ f.app 1 = f.app 0 ≫ B.map' 0 1 at h
              exact h.symm.trans (Category.id_comp _)
          right_inv := by intro f; rfl }
      homEquiv_naturality_left_symm := by
        intro A A' B f g
        apply ComposableArrows.hom_ext₁
        · rfl
        · exact Category.assoc _ _ _
      homEquiv_naturality_right := by intros; rfl }

private abbrev zeroEndofunctor : C ⥤ C := (Functor.const C).obj (0 : C)

private instance : PreservesLimitsOfSize.{w', w} (zeroEndofunctor C) where
  preservesLimitsOfShape := fun {_} _ =>
    { preservesLimit := fun {_} =>
        { preserves := fun {_} _ =>
            ⟨{ lift := fun _ => 0
               fac := fun _ _ => (isZero_zero C).eq_of_tgt _ _
               uniq := fun _ _ _ => (isZero_zero C).eq_of_tgt _ _ }⟩ } }

private def targetEvalSourceIso : target C ⋙ evalSource C ≅ zeroEndofunctor C :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro A B f
    change (0 : (0 : C) ⟶ 0) ≫ 𝟙 (0 : C) = 𝟙 (0 : C) ≫ 𝟙 (0 : C)
    exact (isZero_zero C).eq_of_tgt _ _)

private def targetEvalTargetIso : target C ⋙ evalTarget C ≅ 𝟭 C :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro A B f
    change f ≫ 𝟙 B = 𝟙 A ≫ f
    simp)

instance target_preservesLimits : PreservesLimitsOfSize.{w', w} (target C) := by
  apply preservesLimits_of_evaluation
  intro i
  fin_cases i
  · exact preservesLimits_of_natIso (targetEvalSourceIso C).symm
  · exact preservesLimits_of_natIso (targetEvalTargetIso C).symm

variable {C} [HasExt.{e} C] [HasExt.{e'} (Diagrams C)]

private theorem targetAdjunction_identity (A : C) :
    (targetEvalAdjunction C).extEquiv
      (Ext.mk₀ (𝟙 ((target C).obj A))) = Ext.mk₀ (𝟙 A) := by
  rw [Adjunction.extEquiv_mk₀]
  simp only [targetEvalAdjunction, Adjunction.mkOfHomEquiv_homEquiv]

/-- The native target-vertex Ext map is inverted by the exact evaluation adjunction. -/
theorem targetAdjunction_mapExactFunctor (A B : C) (n : ℕ) (β : Ext.{e} A B n) :
    (targetEvalAdjunction C).extEquiv (β.mapExactFunctor (target C)) = β := by
  have h := (targetEvalAdjunction C).extEquiv_naturality_left β
    (Ext.mk₀ (𝟙 ((target C).obj B))) (add_zero n)
  simpa only [Ext.comp_mk₀_id, targetAdjunction_identity, Ext.comp_mk₀_id] using h

/-- Target-vertex inflation preserves every Ext group, without a premise that
the functor preserves injective objects. -/
theorem target_mapExtAddHom_bijective (A B : C) (n : ℕ) :
    Function.Bijective ((target C).mapExtAddHom A B n) := by
  let E : Ext.{e'} ((target C).obj A) ((target C).obj B) n ≃+ Ext.{e} A B n :=
    (targetEvalAdjunction C).extEquiv
  constructor
  · intro β γ h
    have he := congrArg E h
    simpa only [Functor.mapExtAddHom_apply, targetAdjunction_mapExactFunctor] using he
  · intro z
    refine ⟨E z, ?_⟩
    apply E.injective
    exact targetAdjunction_mapExactFunctor A B n (E z)

end CategoryTheory.ArrowVertex
