/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.LocalHopfNatIso

/-!
# Composition of actual local Hopf natural-transformation components

Identity and composition of the original monoidal natural
transformations are retained by the actual native bimonoid and
Hopf image components. The equalities use native forgetful
faithfulness and the original actual component equations.

For monoidal natural isomorphisms, successive support transfer
retains the original source object and morphism as well.
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal

universe uC vC uD vD

namespace CategoryTheory.Bimon.LocalImage

variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type uD} [Category.{vD} D] [MonoidalCategory D] [BraidedCategory D]
  (F G H : C ⥤ D) [F.LaxMonoidal] [G.LaxMonoidal] [H.LaxMonoidal]
  [F.LaxBraided] [G.LaxBraided] [H.LaxBraided]
  [IsIso (ε F)] [IsIso (ε G)] [IsIso (ε H)]
  (τ : F ⟶ G) (σ : G ⟶ H) [NatTrans.IsMonoidal τ] [NatTrans.IsMonoidal σ]
  (A : Bimon C)
  [IsIso (μ F A.X.X A.X.X)] [IsIso (μ F A.X.X (A.X.X ⊗ A.X.X))]
  [IsIso (μ G A.X.X A.X.X)] [IsIso (μ G A.X.X (A.X.X ⊗ A.X.X))]
  [IsIso (μ H A.X.X A.X.X)] [IsIso (μ H A.X.X (A.X.X ⊗ A.X.X))]

/-- Actual composition of original monoidal components is actual native bimonoid composition. -/
theorem component_comp :
    component F H (τ ≫ σ) A = component F G τ A ≫ component G H σ A := by
  apply Bimon.ext
  rfl

/-- The original identity component is the actual identity of the constructed bimonoid. -/
theorem component_id :
    component F F (𝟙 F) A = 𝟙 (object F A) := by
  apply Bimon.ext
  rfl

end CategoryTheory.Bimon.LocalImage

namespace CategoryTheory.Hopf.LocalImage

variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type uD} [Category.{vD} D] [MonoidalCategory D] [BraidedCategory D]
  (F G H : C ⥤ D) [F.LaxMonoidal] [G.LaxMonoidal] [H.LaxMonoidal]
  [F.LaxBraided] [G.LaxBraided] [H.LaxBraided]
  [IsIso (ε F)] [IsIso (ε G)] [IsIso (ε H)]
  (τ : F ⟶ G) (σ : G ⟶ H) [NatTrans.IsMonoidal τ] [NatTrans.IsMonoidal σ]
  (A : Hopf C)
  [IsIso (μ F A.X A.X)] [IsIso (μ F A.X (A.X ⊗ A.X))]
  [IsIso (μ G A.X A.X)] [IsIso (μ G A.X (A.X ⊗ A.X))]
  [IsIso (μ H A.X A.X)] [IsIso (μ H A.X (A.X ⊗ A.X))]

/-- Actual composition of original components is the actual composition of native Hopf images. -/
theorem component_comp :
    component F H (τ ≫ σ) A = component F G τ A ≫ component G H σ A := by
  apply InducedCategory.hom_ext
  apply Bimon.ext
  rfl

/-- The original identity component is the actual identity native Hopf morphism. -/
theorem component_id :
    component F F (𝟙 F) A = 𝟙 (object F A.X) := by
  apply InducedCategory.hom_ext
  apply Bimon.ext
  rfl

variable (e : F ≅ G) (k : G ≅ H)
  [NatTrans.IsMonoidal e.hom] [NatTrans.IsMonoidal k.hom]

/-- Actual successive support transfer retains exactly the original source object. -/
@[simp] theorem supportFunctor_comp_obj (A : Supported F) :
    ((supportFunctor F G e ⋙ supportFunctor G H k).obj A).obj =
      ((supportFunctor F H (e ≪≫ k)).obj A).obj := rfl

/-- Actual successive support transfer retains exactly the original source Hopf morphism. -/
@[simp] theorem supportFunctor_comp_map {A B : Supported F} (h : A ⟶ B) :
    ((supportFunctor F G e ⋙ supportFunctor G H k).map h).hom =
      ((supportFunctor F H (e ≪≫ k)).map h).hom := rfl

end CategoryTheory.Hopf.LocalImage
