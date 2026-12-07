/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
import MathlibExt.CategoryTheory.Transport.IsoWords
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EqualityTransport.Isos
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# Complete Iso words with chosen bicategorical connectors

A connector contributes an empty word only when its actual chosen Iso is
certified to be an equality transport. The constructor lemmas below keep
the complete supplied coherence instance; strictness certifies its actual
associators and unitors, while its inner connector remains an explicit input.
-/

noncomputable section

namespace CategoryTheory

open Bicategory

universe u v w

section Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- Bicategorical composition retains both words through its actual chosen connector. -/
theorem isTransportedIsoWord_bicategoricalIsoComp {a b : B}
    {f g h i : a ⟶ b} [K : BicategoricalCoherence g h]
    (E : f ≅ g) (U : h ≅ i) {Rs Ss : List (IsoWordRegion (a ⟶ b))}
    (hK : IsEqualityTransport K.iso) (hE : IsTransportedIsoWord E Rs)
    (hU : IsTransportedIsoWord U Ss) :
    IsTransportedIsoWord (E ≪⊗≫ U) (Rs ++ Ss) :=
  isTransportedIsoWord_padded E K.iso U hE hK hU

/-- Two complete equality Isos and their actual chosen connector remain an equality Iso. -/
theorem isEqualityTransport_bicategoricalIsoComp {a b : B}
    {f g h i : a ⟶ b} [K : BicategoricalCoherence g h]
    (E : f ≅ g) (U : h ≅ i) (hK : IsEqualityTransport K.iso)
    (hE : IsEqualityTransport E) (hU : IsEqualityTransport U) :
    IsEqualityTransport (E ≪⊗≫ U) :=
  isEqualityTransport_trans hE (isEqualityTransport_trans hK hU)

/-- A whole bicategorical pasting retains its complete middle word when the two
entire outside connectors are equality Isos. Every chosen coherence instance
in the original seven-Iso pasting is kept, including the two original end caps. -/
theorem isTransportedIsoWord_bicategoricalSandwich {a b : B}
    {src tgt f₀ g₀ f₁ g₁ f₂ g₂ f₃ g₃ f₄ g₄ : a ⟶ b}
    [K₀ : BicategoricalCoherence src f₀] [K₁ : BicategoricalCoherence g₀ f₁]
    [K₂ : BicategoricalCoherence g₁ f₂] [K₃ : BicategoricalCoherence g₂ f₃]
    [K₄ : BicategoricalCoherence g₃ f₄] [K₅ : BicategoricalCoherence g₄ tgt]
    (E₀ : f₀ ≅ g₀) (E₁ : f₁ ≅ g₁) (K : f₂ ≅ g₂) (E₃ : f₃ ≅ g₃) (E₄ : f₄ ≅ g₄)
    {Rs : List (IsoWordRegion (a ⟶ b))}
    (hBefore : IsEqualityTransport
      (Iso.refl src ≪⊗≫ E₀ ≪⊗≫ E₁ ≪⊗≫ Iso.refl f₂))
    (hK : IsTransportedIsoWord K Rs)
    (hAfter : IsEqualityTransport
      (Iso.refl g₂ ≪⊗≫ E₃ ≪⊗≫ E₄ ≪⊗≫ Iso.refl tgt)) :
    IsTransportedIsoWord
      (Iso.refl src ≪⊗≫ E₀ ≪⊗≫ E₁ ≪⊗≫ K ≪⊗≫ E₃ ≪⊗≫ E₄ ≪⊗≫ Iso.refl tgt) Rs := by
  have h := isTransportedIsoWord_sandwich
    (Iso.refl src ≪⊗≫ E₀ ≪⊗≫ E₁ ≪⊗≫ Iso.refl f₂) K
    (Iso.refl g₂ ≪⊗≫ E₃ ≪⊗≫ E₄ ≪⊗≫ Iso.refl tgt) hBefore hK hAfter
  simpa only [bicategoricalIsoComp, Iso.trans_assoc, Iso.refl_trans, Iso.trans_refl] using h

/-- The full chosen reflexive connector is its reflexive equality Iso. -/
theorem isEqualityTransport_coherenceRefl {a b : B} (f : a ⟶ b) :
    IsEqualityTransport (BicategoricalCoherence.refl f).iso :=
  isEqualityTransport_refl f

/-- The complete chosen left-whiskered connector preserves its actual inner transport. -/
theorem isEqualityTransport_coherenceWhiskerLeft {a b c : B}
    (f : a ⟶ b) (g h : b ⟶ c) (K : BicategoricalCoherence g h)
    (hK : IsEqualityTransport K.iso) :
    IsEqualityTransport (@BicategoricalCoherence.whiskerLeft B _ a b c f g h K).iso :=
  isEqualityTransport_whiskerLeft f hK

/-- The complete chosen right-whiskered connector preserves its actual inner transport. -/
theorem isEqualityTransport_coherenceWhiskerRight {a b c : B}
    (f g : a ⟶ b) (h : b ⟶ c) (K : BicategoricalCoherence f g)
    (hK : IsEqualityTransport K.iso) :
    IsEqualityTransport (@BicategoricalCoherence.whiskerRight B _ a b c f g h K).iso :=
  isEqualityTransport_whiskerRight hK h

variable [Bicategory.Strict B]

/-- The chosen right insertion keeps the actual inverse unitor and supplied inner connector. -/
theorem isEqualityTransport_coherenceTensorRight {a b : B}
    (f : a ⟶ b) (g : b ⟶ b) (K : BicategoricalCoherence (𝟙 b) g)
    (hK : IsEqualityTransport K.iso) :
    IsEqualityTransport (@BicategoricalCoherence.tensorRight B _ a b f g K).iso :=
  isEqualityTransport_trans (isEqualityTransport_symm (isEqualityTransport_rightUnitor f))
    (isEqualityTransport_whiskerLeft f hK)

/-- The chosen right contraction keeps the supplied inner connector and actual right unitor. -/
theorem isEqualityTransport_coherenceTensorRight' {a b : B}
    (f : a ⟶ b) (g : b ⟶ b) (K : BicategoricalCoherence g (𝟙 b))
    (hK : IsEqualityTransport K.iso) :
    IsEqualityTransport (@BicategoricalCoherence.tensorRight' B _ a b f g K).iso :=
  isEqualityTransport_trans (isEqualityTransport_whiskerLeft f hK)
    (isEqualityTransport_rightUnitor f)

/-- The complete chosen left contraction keeps its actual left unitor and inner connector. -/
theorem isEqualityTransport_coherenceLeft {a b : B}
    (f g : a ⟶ b) (K : BicategoricalCoherence f g) (hK : IsEqualityTransport K.iso) :
    IsEqualityTransport (@BicategoricalCoherence.left B _ a b f g K).iso :=
  isEqualityTransport_trans (isEqualityTransport_leftUnitor f) hK

/-- The complete chosen left insertion keeps its inner connector and actual inverse unitor. -/
theorem isEqualityTransport_coherenceLeft' {a b : B}
    (f g : a ⟶ b) (K : BicategoricalCoherence f g) (hK : IsEqualityTransport K.iso) :
    IsEqualityTransport (@BicategoricalCoherence.left' B _ a b f g K).iso :=
  isEqualityTransport_trans hK (isEqualityTransport_symm (isEqualityTransport_leftUnitor g))

/-- The complete chosen right contraction keeps its actual right unitor and inner connector. -/
theorem isEqualityTransport_coherenceRight {a b : B}
    (f g : a ⟶ b) (K : BicategoricalCoherence f g) (hK : IsEqualityTransport K.iso) :
    IsEqualityTransport (@BicategoricalCoherence.right B _ a b f g K).iso :=
  isEqualityTransport_trans (isEqualityTransport_rightUnitor f) hK

/-- The complete chosen right insertion keeps its inner connector and actual inverse unitor. -/
theorem isEqualityTransport_coherenceRight' {a b : B}
    (f g : a ⟶ b) (K : BicategoricalCoherence f g) (hK : IsEqualityTransport K.iso) :
    IsEqualityTransport (@BicategoricalCoherence.right' B _ a b f g K).iso :=
  isEqualityTransport_trans hK (isEqualityTransport_symm (isEqualityTransport_rightUnitor g))

/-- The chosen forward association keeps the actual associator and supplied inner connector. -/
theorem isEqualityTransport_coherenceAssoc {a b c d : B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : a ⟶ d)
    (K : BicategoricalCoherence (f ≫ g ≫ h) i) (hK : IsEqualityTransport K.iso) :
    IsEqualityTransport (@BicategoricalCoherence.assoc B _ a b c d f g h i K).iso :=
  isEqualityTransport_trans (isEqualityTransport_associator f g h) hK

/-- The chosen reverse association keeps the supplied connector and actual inverse associator. -/
theorem isEqualityTransport_coherenceAssoc' {a b c d : B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : a ⟶ d)
    (K : BicategoricalCoherence i (f ≫ g ≫ h)) (hK : IsEqualityTransport K.iso) :
    IsEqualityTransport (@BicategoricalCoherence.assoc' B _ a b c d f g h i K).iso :=
  isEqualityTransport_trans hK
    (isEqualityTransport_symm (isEqualityTransport_associator f g h))

end Bicategory

end CategoryTheory
