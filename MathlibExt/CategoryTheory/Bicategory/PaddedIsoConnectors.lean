/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
import MathlibExt.CategoryTheory.Bicategory.PaddedIsoWords

/-! # Complete four-Iso connectors with their actual chosen bicategorical coherences -/

noncomputable section

namespace CategoryTheory

open Bicategory

universe u v w

variable {B : Type u} [Bicategory.{w, v} B]

/-- Two whole equality Isos and all three actual chosen equality connectors retain
the complete original four-Iso pasting, including its two actual reflexive end caps. -/
theorem isEqualityTransport_bicategoricalConnector {a b : B}
    {src tgt f₀ g₀ f₁ g₁ : a ⟶ b}
    [K₀ : BicategoricalCoherence src f₀] [K₁ : BicategoricalCoherence g₀ f₁]
    [K₂ : BicategoricalCoherence g₁ tgt] (E₀ : f₀ ≅ g₀) (E₁ : f₁ ≅ g₁)
    (hK₀ : IsEqualityTransport K₀.iso) (hK₁ : IsEqualityTransport K₁.iso)
    (hK₂ : IsEqualityTransport K₂.iso) (hE₀ : IsEqualityTransport E₀)
    (hE₁ : IsEqualityTransport E₁) :
    IsEqualityTransport (Iso.refl src ≪⊗≫ E₀ ≪⊗≫ E₁ ≪⊗≫ Iso.refl tgt) :=
  isEqualityTransport_bicategoricalIsoComp (Iso.refl src)
    (E₀ ≪⊗≫ E₁ ≪⊗≫ Iso.refl tgt) hK₀ (isEqualityTransport_refl src)
    (isEqualityTransport_bicategoricalIsoComp E₀ (E₁ ≪⊗≫ Iso.refl tgt) hK₁ hE₀
      (isEqualityTransport_bicategoricalIsoComp E₁ (Iso.refl tgt) hK₂ hE₁
        (isEqualityTransport_refl tgt)))

end CategoryTheory
