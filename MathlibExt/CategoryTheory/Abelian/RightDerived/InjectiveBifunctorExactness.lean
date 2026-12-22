/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.LeftDerived.ProjectiveBifunctorBalanceNaturality
public import MathlibExt.CategoryTheory.Abelian.RightDerived.OpDuality
public import MathlibExt.CategoryTheory.Functor.Opposite
public import Mathlib.CategoryTheory.Limits.Preserves.Opposites
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Injective-input exactness and opposite bifunctors

For a biadditive functor between abelian categories, preservation of homology
by its partial functors at injective inputs becomes projective-partial
exactness for the opposite bifunctor. Injective resolutions supply the
projective resolutions on the opposite categories through the existing
resolution-op construction.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u₁ v₁ u₂ v₂ uE vE

namespace CategoryTheory.Functor

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (F : C₁ ⥤ C₂ ⥤ E) [F.Additive] [∀ X : C₁, (F.obj X).Additive]

/-- Exactness of the two partial functors at injective inputs. -/
class InjectivePartialExact : Prop where
  second (I : C₁) [Injective I] : (F.obj I).PreservesHomology
  first (J : C₂) [Injective J] : (F.flip.obj J).PreservesHomology

private theorem preservesHomology_op_of_exact
    {A : Type*} [Category* A] [Abelian A]
    {B : Type*} [Category* B] [Abelian B]
    (G : A ⥤ B) [G.Additive] [G.PreservesHomology] : G.op.PreservesHomology := by
  letI : PreservesFiniteLimits G := G.preservesFiniteLimits_of_preservesHomology
  letI : PreservesFiniteColimits G := G.preservesFiniteColimits_of_preservesHomology
  letI : PreservesFiniteLimits G.op := preservesFiniteLimits_op G
  letI : PreservesFiniteColimits G.op := preservesFiniteColimits_op G
  infer_instance

/-- The native opposite-functor construction remains additive in the first variable. -/
instance oppositeBifunctor_additive : (F.op ⋙ Functor.opHom C₂ E).Additive where
  map_add {X X'} f g := by
    ext Y
    change ((F.map (f + g).unop).app Y.unop).op =
      ((F.map f.unop).app Y.unop).op + ((F.map g.unop).app Y.unop).op
    simp only [unop_add, F.map_add, NatTrans.app_add, op_add]

/-- Its partial functors remain additive in the second variable. -/
instance oppositeBifunctor_obj_additive (X : C₁ᵒᵖ) :
    ((F.op ⋙ Functor.opHom C₂ E).obj X).Additive where
  map_add {Y Y'} f g := by
    change ((F.obj X.unop).map (f + g).unop).op =
      ((F.obj X.unop).map f.unop).op + ((F.obj X.unop).map g.unop).op
    simp only [unop_add, Functor.map_add, op_add]

/-- The opposite partial functor is the native opposite of the original partial functor. -/
theorem oppositeBifunctor_obj (X : C₁ᵒᵖ) :
    (F.op ⋙ Functor.opHom C₂ E).obj X = (F.obj X.unop).op := rfl

/-- Fixing the second input gives the opposite of the original first partial functor. -/
theorem oppositeBifunctor_flip_obj (Y : C₂ᵒᵖ) :
    (F.op ⋙ Functor.opHom C₂ E).flip.obj Y = (F.flip.obj Y.unop).op := rfl

/-- Standard injective-partial exactness supplies the hypotheses of the existing
projective balance theorem on the opposite categories. -/
instance oppositeBifunctor_projectivePartialExact [InjectivePartialExact F] :
    ProjectivePartialExact (F.op ⋙ Functor.opHom C₂ E) where
  second P := by
    letI : Injective P.unop := (injective_iff_projective_op).2 inferInstance
    letI : (F.obj P.unop).PreservesHomology := InjectivePartialExact.second (F := F) P.unop
    change (F.obj P.unop).op.PreservesHomology
    exact preservesHomology_op_of_exact _
  first Q := by
    letI : Injective Q.unop := (injective_iff_projective_op).2 inferInstance
    letI : (F.flip.obj Q.unop).PreservesHomology := InjectivePartialExact.first (F := F) Q.unop
    change (F.flip.obj Q.unop).op.PreservesHomology
    exact preservesHomology_op_of_exact _

end CategoryTheory.Functor

namespace CategoryTheory

variable {C : Type*} [Category* C] [Abelian C] [HasInjectiveResolutions C]

/-- Existing injective resolutions give resolution availability on the opposite category. -/
instance hasProjectiveResolutions_op_of_injective : HasProjectiveResolutions Cᵒᵖ where
  out X :=
    { out := ⟨injectiveResolutionOpProj (injectiveResolution X.unop)⟩ }

end CategoryTheory
