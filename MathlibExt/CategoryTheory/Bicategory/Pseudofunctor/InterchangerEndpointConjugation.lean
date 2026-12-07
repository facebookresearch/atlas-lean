/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.InterchangerEndpointComparison

/-!
# Conjugating the existing complete endpoint interchanger square

The original endpoint-comparison producer supplies the full proved
square. Its two complete endpoint images conjugate the original
interchanger to the interchanger of the compared endpoint. The same
whole modifications and every source one-cell naturality are retained.
-/
@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe uA vA wA uB vB wB uC vC wC

open CategoryTheory Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.InterchangerEndpointConjugation

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]
  {F G : A ⥤ᵖ B} {R S : B ⥤ᵖ C}
  (η : F ⟶ G) {θ θ' : R ⟶ S} (ν : θ ≅ θ')

/-- The same original whole endpoint-comparison data. -/
abbrev data := InterchangerEndpointComparison.ofIso η ν

/-- The original first horizontal order uses its full existing endpoint image. -/
def source := whiskerLeftIso (pfWhiskerRight η R)
  (InterchangerEndpointComparison.secondImage (data η ν))

/-- The opposite order retains the other whole original endpoint image. -/
def target := whiskerRightIso (InterchangerEndpointComparison.firstImage (data η ν))
  (pfWhiskerRight η S)

/-- Conjugate the original interchanger with its two complete existing endpoint images. -/
def square := (source η ν).symm ≪≫ interchanger η θ ≪≫ target η ν

/-- The existing complete proved endpoint square gives the same new-endpoint interchanger. -/
theorem whole : square η ν = interchanger η θ' := by
  apply Iso.ext
  apply (cancel_epi (source η ν).hom).mp
  simp only [square, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]
  have h : source η ν ≪≫ interchanger η θ' = interchanger η θ ≪≫ target η ν :=
    (InterchangerEndpointComparison.realize (data η ν)).square
  have hh := congrArg Iso.hom h
  change (source η ν).hom ≫ (interchanger η θ').hom =
    (interchanger η θ).hom ≫ (target η ν).hom at hh
  change (interchanger η θ).hom ≫ (target η ν).hom =
    (source η ν).hom ≫ (interchanger η θ').hom
  exact hh.symm

end CategoryTheory.Pseudofunctor.InterchangerEndpointConjugation
