/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.ShortComplex.CyclesImage

/-!
# Homology, opcycles and the outgoing image

The outgoing map of a short complex factors through its opcycles and its abelian image. The
kernel of this induced map is homology, giving a natural short exact sequence of homology,
opcycles and outgoing image.

Projective homology and outgoing image imply projective opcycles by splitting this sequence.
The image–cycles–homology sequence similarly gives projective cycles from a projective
incoming image and homology.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C] [Abelian C] (S : ShortComplex C)

/-- The outgoing map, factored through the opcycle quotient and the abelian image. -/
def opcyclesToOutgoingImage : S.opcycles ⟶ Abelian.image S.g :=
  S.descOpcycles (Abelian.factorThruImage S.g) (by
    apply zero_of_comp_mono (Abelian.image.ι S.g)
    rw [assoc, Abelian.image.fac]
    exact S.zero)

@[reassoc (attr := simp)]
theorem pOpcycles_opcyclesToOutgoingImage :
    S.pOpcycles ≫ S.opcyclesToOutgoingImage = Abelian.factorThruImage S.g :=
  S.p_descOpcycles _ _

@[reassoc (attr := simp)]
theorem opcyclesToOutgoingImage_ι :
    S.opcyclesToOutgoingImage ≫ Abelian.image.ι S.g = S.fromOpcycles := by
  rw [← cancel_epi S.pOpcycles]
  simp only [← assoc, pOpcycles_opcyclesToOutgoingImage, Abelian.image.fac, p_fromOpcycles]

theorem homologyι_opcyclesToOutgoingImage :
    S.homologyι ≫ S.opcyclesToOutgoingImage = 0 := by
  apply zero_of_comp_mono (Abelian.image.ι S.g)
  rw [assoc, opcyclesToOutgoingImage_ι]
  exact S.homologyι_comp_fromOpcycles

instance opcyclesToOutgoingImage_epi : Epi S.opcyclesToOutgoingImage := by
  apply Preadditive.epi_of_cancel_zero
  intro Z f hf
  apply (cancel_epi (Abelian.factorThruImage S.g)).mp
  rw [← S.pOpcycles_opcyclesToOutgoingImage, assoc, hf, comp_zero, comp_zero]

/-- The short exact sequence of homology, opcycles and the outgoing differential image. -/
def homologyOpcyclesImageSES : ShortComplex C :=
  ShortComplex.mk S.homologyι S.opcyclesToOutgoingImage
    S.homologyι_opcyclesToOutgoingImage

theorem homologyOpcyclesImageSES_shortExact : (S.homologyOpcyclesImageSES).ShortExact := by
  have hker : IsLimit (KernelFork.ofι S.homologyι
      S.homologyι_opcyclesToOutgoingImage) := by
    apply KernelFork.IsLimit.ofι'
    intro X f hf
    have hf' : f ≫ S.fromOpcycles = 0 := by
      rw [← S.opcyclesToOutgoingImage_ι, ← assoc, hf, zero_comp]
    exact ⟨S.liftHomology f hf', S.liftHomology_ι f hf'⟩
  exact ShortComplex.ShortExact.mk'
    ((S.homologyOpcyclesImageSES).exact_of_f_is_kernel hker) inferInstance inferInstance

variable {S} {T : ShortComplex C} (φ : S ⟶ T)

/-- The map from opcycles to the outgoing image is natural in short-complex morphisms. -/
@[reassoc]
theorem opcyclesToOutgoingImage_naturality :
    opcyclesMap φ ≫ T.opcyclesToOutgoingImage =
      S.opcyclesToOutgoingImage ≫ (Abelian.im (C := C)).map ((gFunctor (C := C)).map φ) := by
  rw [← cancel_epi S.pOpcycles]
  simp only [assoc, p_opcyclesMap_assoc, pOpcycles_opcyclesToOutgoingImage,
    pOpcycles_opcyclesToOutgoingImage_assoc]
  exact (Abelian.factorThruImageNatTrans (C := C)).naturality ((gFunctor (C := C)).map φ)

/-- A short-complex morphism induces a morphism of the homology–opcycles–image sequences. -/
def homologyOpcyclesImageSESMap : S.homologyOpcyclesImageSES ⟶ T.homologyOpcyclesImageSES where
  τ₁ := homologyMap φ
  τ₂ := opcyclesMap φ
  τ₃ := (Abelian.im (C := C)).map ((gFunctor (C := C)).map φ)
  comm₁₂ := homologyι_naturality φ
  comm₂₃ := opcyclesToOutgoingImage_naturality φ

variable (S)

/-- The cycle object is projective when the incoming image and homology are projective. -/
theorem projective_cycles_of_projective_incomingImage_homology
    [Projective (Abelian.image S.f)] [Projective S.homology] : Projective S.cycles := by
  let s := (imageCyclesHomologySES_shortExact S).splittingOfProjective
  exact Projective.of_iso s.isoBinaryBiproduct.symm inferInstance

/-- The opcycle object is projective when homology and the outgoing image are projective. -/
theorem projective_opcycles_of_projective_homology_outgoingImage
    [Projective S.homology] [Projective (Abelian.image S.g)] : Projective S.opcycles := by
  let s := S.homologyOpcyclesImageSES_shortExact.splittingOfProjective
  exact Projective.of_iso s.isoBinaryBiproduct.symm inferInstance

end CategoryTheory.ShortComplex
