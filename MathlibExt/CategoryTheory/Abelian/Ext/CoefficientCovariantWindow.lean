/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.FunctorImageCokernelCoefficientFamily
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# Coefficient cospans on covariant Ext quotient windows

An actual short exact sequence supplies the native Ext class used in the
connecting map. Exact additive coefficient functors map that class to the
class of the actual mapped sequence. Their image cokernels and mixed
coefficient cokernels therefore have covariant five-arrow windows, with a
natural coefficient cospan between them.

This constructs the quotient windows and their commuting maps. Exactness of
the source and target Ext windows alone does not assert exactness of their
termwise quotients. The projective-source and snake hypotheses used to earn
such conclusions are stated separately.

Place: CategoryTheory/homological-algebra/resolutions-and-derived-functors |
  Ext groups in abelian categories
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian ComposableArrows

universe uC vC uD vD eC eD

namespace CategoryTheory.Abelian.Ext.FunctorImageCokernel

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{eC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{eD} D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {S : ShortComplex C} (hS : S.ShortExact) (X : C)

/-- The five-arrow covariant window of actual Ext-image cokernels. The middle arrow uses the class of the supplied short exact sequence. -/
def covariantCokernelWindow (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (n m : ℕ) (h : n + 1 = m) : ComposableArrows AddCommGrpCat.{eD} 5 :=
  mk₅ (AddCommGrpCat.ofHom (postFromSource F (X := X) (Ext.mk₀ S.f) (add_zero n)))
    (AddCommGrpCat.ofHom (postFromSource F (X := X) (Ext.mk₀ S.g) (add_zero n)))
    (AddCommGrpCat.ofHom (postFromSource F (X := X) hS.extClass h))
    (AddCommGrpCat.ofHom (postFromSource F (X := X) (Ext.mk₀ S.f) (add_zero m)))
    (AddCommGrpCat.ofHom (postFromSource F (X := X) (Ext.mk₀ S.g) (add_zero m)))

/-- The actual mixed coefficient quotient window. Its right endpoint uses `G` at each term of the supplied sequence. -/
def covariantMixedWindow (α : F ⟶ G) (n m : ℕ) (h : n + 1 = m) :
    ComposableArrows AddCommGrpCat.{eD} 5 :=
  mk₅ (AddCommGrpCat.ofHom (postFromSourceMixed α (X := X) (Ext.mk₀ S.f) (add_zero n)))
    (AddCommGrpCat.ofHom (postFromSourceMixed α (X := X) (Ext.mk₀ S.g) (add_zero n)))
    (AddCommGrpCat.ofHom (postFromSourceMixed α (X := X) hS.extClass h))
    (AddCommGrpCat.ofHom (postFromSourceMixed α (X := X) (Ext.mk₀ S.f) (add_zero m)))
    (AddCommGrpCat.ofHom (postFromSourceMixed α (X := X) (Ext.mk₀ S.g) (add_zero m)))

/-- The quotient connecting map is represented by the native boundary for the actual `F`-mapped sequence. -/
theorem covariantCokernelBoundary_mk (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (n m : ℕ) (h : n + 1 = m) (z : Ext.{eD} (F.obj X) (F.obj S.X₃) n) :
    postFromSource F (X := X) hS.extClass h (z : Cokernel F X S.X₃ n) =
      (z.comp (hS.map_of_exact F).extClass h : Cokernel F X S.X₁ m) := by
  rw [postFromSource_mk, Ext.mapExactFunctor_extClass]

/-- The mixed quotient boundary is the native boundary for the actual `G`-mapped sequence, at the fixed first endpoint `F X`. -/
theorem covariantMixedBoundary_mk (α : F ⟶ G) (n m : ℕ) (h : n + 1 = m)
    (z : Ext.{eD} (F.obj X) (G.obj S.X₃) n) :
    postFromSourceMixed α (X := X) hS.extClass h (z : MixedCokernel α X S.X₃ n) =
      (z.comp (hS.map_of_exact G).extClass h : MixedCokernel α X S.X₁ m) := by
  rw [postFromSourceMixed_mk, Ext.mapExactFunctor_extClass]

private theorem left_window_square (α : F ⟶ G) {Y Z : C} {n d m : ℕ}
    (γ : Ext.{eC} Y Z d) (h : n + d = m) :
    AddCommGrpCat.ofHom (postFromSource F (X := X) γ h) ≫
        AddCommGrpCat.ofHom (fromLeft α X Z m) =
      AddCommGrpCat.ofHom (fromLeft α X Y n) ≫
        AddCommGrpCat.ofHom (postFromSourceMixed α (X := X) γ h) := by
  apply AddCommGrpCat.Hom.ext
  exact fromLeft_postFromSource α (X := X) γ h

private theorem right_window_square (α : F ⟶ G) {Y Z : C} {n d m : ℕ}
    (γ : Ext.{eC} Y Z d) (h : n + d = m) :
    AddCommGrpCat.ofHom (postFromSource G (X := X) γ h) ≫
        AddCommGrpCat.ofHom (fromRight α X Z m) =
      AddCommGrpCat.ofHom (fromRight α X Y n) ≫
        AddCommGrpCat.ofHom (postFromSourceMixed α (X := X) γ h) := by
  apply AddCommGrpCat.Hom.ext
  exact fromRight_postFromSource α (X := X) γ h

/-- The left coefficient leg is an actual morphism of five-arrow windows, including the supplied sequence's connecting map. -/
def covariantWindowFromLeft (α : F ⟶ G) (n m : ℕ) (h : n + 1 = m) :
    covariantCokernelWindow hS X F n m h ⟶ covariantMixedWindow hS X α n m h :=
  homMk₅ (AddCommGrpCat.ofHom (fromLeft α X S.X₁ n))
    (AddCommGrpCat.ofHom (fromLeft α X S.X₂ n))
    (AddCommGrpCat.ofHom (fromLeft α X S.X₃ n))
    (AddCommGrpCat.ofHom (fromLeft α X S.X₁ m))
    (AddCommGrpCat.ofHom (fromLeft α X S.X₂ m))
    (AddCommGrpCat.ofHom (fromLeft α X S.X₃ m))
    (left_window_square X α (Ext.mk₀ S.f) (add_zero n))
    (left_window_square X α (Ext.mk₀ S.g) (add_zero n))
    (left_window_square X α hS.extClass h)
    (left_window_square X α (Ext.mk₀ S.f) (add_zero m))
    (left_window_square X α (Ext.mk₀ S.g) (add_zero m))

/-- The right coefficient leg supplies the other morphism into the mixed covariant window. No inverse of the coefficient map is used. -/
def covariantWindowFromRight (α : F ⟶ G) (n m : ℕ) (h : n + 1 = m) :
    covariantCokernelWindow hS X G n m h ⟶ covariantMixedWindow hS X α n m h :=
  homMk₅ (AddCommGrpCat.ofHom (fromRight α X S.X₁ n))
    (AddCommGrpCat.ofHom (fromRight α X S.X₂ n))
    (AddCommGrpCat.ofHom (fromRight α X S.X₃ n))
    (AddCommGrpCat.ofHom (fromRight α X S.X₁ m))
    (AddCommGrpCat.ofHom (fromRight α X S.X₂ m))
    (AddCommGrpCat.ofHom (fromRight α X S.X₃ m))
    (right_window_square X α (Ext.mk₀ S.f) (add_zero n))
    (right_window_square X α (Ext.mk₀ S.g) (add_zero n))
    (right_window_square X α hS.extClass h)
    (right_window_square X α (Ext.mk₀ S.f) (add_zero m))
    (right_window_square X α (Ext.mk₀ S.g) (add_zero m))

end CategoryTheory.Abelian.Ext.FunctorImageCokernel
