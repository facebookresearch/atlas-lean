/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberMapCoordinates

@[expose] public section
set_option autoImplicit false
noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits
open HomologicalComplex.homotopyCofiber

namespace HomotopyCofiberMapCoordinatesTests

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
variable {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
variable {F G F' G' : HomologicalComplex C c} {φ : F ⟶ G} {ψ : F' ⟶ G'}
variable (h : ∀ j, ∃ i, c.Rel i j) (a : Arrow.mk φ ⟶ Arrow.mk ψ)
variable (i j : ι) (hji : c.Rel j i)

example : (XIsoBiprod φ j i hji).inv ≫ (mapArrowHom φ ψ h a).f j ≫
    (XIsoBiprod ψ j i hji).hom = biprod.map (a.left.f i) (a.right.f j) :=
  XIsoBiprod_inv_mapArrowHom_hom h a i j hji

example [Mono (a.left.f i)] [Mono (a.right.f j)] : Mono ((mapArrowHom φ ψ h a).f j) :=
  mono_mapArrowHom_f h a i j hji

example (r : F'.X i ⟶ F.X i) (s : G'.X j ⟶ G.X j)
    (hr : a.left.f i ≫ r = 𝟙 (F.X i)) (hs : a.right.f j ≫ s = 𝟙 (G.X j)) :
    (mapArrowHom φ ψ h a).f j ≫ mapArrowHomTermRetraction i j hji r s =
      𝟙 ((HomologicalComplex.homotopyCofiber φ).X j) :=
  mapArrowHom_f_retraction h a i j hji r s hr hs

example [IsSplitMono (a.left.f i)] [IsSplitMono (a.right.f j)] :
    IsSplitMono ((mapArrowHom φ ψ h a).f j) :=
  isSplitMono_mapArrowHom_f h a i j hji

end HomotopyCofiberMapCoordinatesTests

end
