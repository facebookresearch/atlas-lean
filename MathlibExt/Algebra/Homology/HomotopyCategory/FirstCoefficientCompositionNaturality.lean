/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.FirstCoefficientCompositionNaturality
public import Mathlib.Algebra.Homology.HomotopyCategory.Plus

/-!
# First-coefficient composition squares on homotopy categories

The native complex composition square descends through the actual
homotopy quotient. The bounded-below square uses the native fully
faithful inclusion and the same original comparison maps.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Functor

namespace CategoryTheory.Functor

universe uC vC uD vD uE vE w

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {E : Type uE} [Category.{vE} E] [Preadditive E]
  {F F' : C ⥤ D} [F.Additive] [F'.Additive]
  (G : D ⥤ E) [G.Additive] {ι : Type w} (c : ComplexShape ι)

/-- **First-coefficient inverse homotopy-composition square.** Let \(C,D,E\) be preadditive
categories, \(F,F':C\to D\) and \(G:D\to E\) additive, and \(\alpha:F\to F'\). For a complex
shape \(c\), let \(\mathrm K_c(C)\) denote the actual homotopy quotient, and
\(c_F^h(K):G_h(F_hK)\cong(GF)_hK\) its native composition comparison. Here \(GF=G\circ F\), and
\(\alpha G:GF\to GF'\) is postcomposition, with component \(G(\alpha_Z)\) at \(Z\in C\).

For \(K\in\mathrm K_c(C)\), the coefficient \(\alpha_h(K):F_hK\to F'_hK\) is induced by the
original complex map.

\((\alpha G)_h(K)\gg c_{F'}^h(K)^{-1}=c_F^h(K)^{-1}\gg G_h(\alpha_h(K)).\)

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
@[reassoc]
theorem mapHomotopyCategoryCompIso_inv_first_coefficient_naturality
    (α : F ⟶ F') (K : HomotopyCategory C c) :
    ((whiskerRight α G).mapHomotopyCategory c).app K ≫
        ((mapHomotopyCategoryCompIso (Iso.refl (F' ⋙ G)) c).app K).inv =
      ((mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) c).app K).inv ≫
        (G.mapHomotopyCategory c).map ((α.mapHomotopyCategory c).app K) := by
  obtain ⟨L, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
  change (HomotopyCategory.quotient E c).map
      ((NatTrans.mapHomologicalComplex (whiskerRight α G) c).app L) ≫
      (HomotopyCategory.quotient E c).map
        ((mapHomologicalComplexCompIso (Iso.refl (F' ⋙ G)) c).app L).inv =
    (HomotopyCategory.quotient E c).map
      ((mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c).app L).inv ≫
      (HomotopyCategory.quotient E c).map
        ((G.mapHomologicalComplex c).map ((NatTrans.mapHomologicalComplex α c).app L))
  simpa only [Functor.map_comp] using
    congrArg (fun f => (HomotopyCategory.quotient E c).map f)
      (mapHomologicalComplexCompIso_inv_first_coefficient_naturality G c α L)

section Plus

variable [HasZeroObject C] [HasZeroObject D] [HasZeroObject E]

/-- **Underlying bounded-below composition inverse.** Let \(C,D,E\) be preadditive categories with
zero objects, and let \(F:C\to D\) and \(G:D\to E\) be additive. Write \(\mathrm K^+(C)\) for
bounded-below integer homotopy objects and \(\iota_C:\mathrm K^+(C)\to\mathrm K_{\mathbb Z}(C)\)
for the native fully faithful inclusion.

For \(K\in\mathrm K^+(C)\), let \(c_F^+(K)\) and \(c_F^h(\iota_CK)\) be the bounded-below and
integer homotopy composition comparisons, both from the iterated functor to the composite
functor.

\(\iota_E(c_F^+(K)^{-1})=c_F^h(\iota_CK)^{-1}.\)

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
@[simp]
theorem mapHomotopyCategoryPlusCompIso_inv_app_ι_first_coefficient
    (K : HomotopyCategory.Plus C) :
    (HomotopyCategory.Plus.ι E).map
        ((mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).app K).inv =
      ((mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) (ComplexShape.up ℤ)).app K.obj).inv := by
  let h := (HomotopyCategory.plus E).fullyFaithfulι.whiskeringRight _
  have he := h.map_preimage
    (Functor.isoWhiskerLeft (HomotopyCategory.Plus.ι C)
      (mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) (ComplexShape.up ℤ))).inv
  exact congr_app he K

/-- **First-coefficient bounded-below homotopy square.** Let \(C,D,E\) be preadditive categories
with zero objects, and let \(F:C\to D\) and \(G:D\to E\) be additive. Write \(\mathrm K^+(C)\)
for bounded-below integer homotopy objects and \(\iota_C:\mathrm K^+(C)\to\mathrm K_{\mathbb
Z}(C)\) for the native fully faithful inclusion. Let \(F':C\to D\) also be additive and
\(\alpha:F\to F'\). Here \(GF=G\circ F\), and \(\alpha G:GF\to GF'\) is postcomposition, with
component \(G(\alpha_Z)\) at \(Z\in C\).

For \(K\in\mathrm K^+(C)\), use the same native composition comparisons \(c_F^+(K),c_{F'}^+(K)\)
and the mapped coefficient \(\alpha_+(K)\).

\((\alpha G)_+(K)\gg c_{F'}^+(K)^{-1}=c_F^+(K)^{-1}\gg G_+(\alpha_+(K)).\)

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
@[reassoc]
theorem mapHomotopyCategoryPlusCompIso_inv_first_coefficient_naturality
    (α : F ⟶ F') (K : HomotopyCategory.Plus C) :
    ((whiskerRight α G).mapHomotopyCategoryPlus).app K ≫
        ((mapHomotopyCategoryPlusCompIso (Iso.refl (F' ⋙ G))).app K).inv =
      ((mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).app K).inv ≫
        G.mapHomotopyCategoryPlus.map (α.mapHomotopyCategoryPlus.app K) := by
  apply (HomotopyCategory.Plus.ι E).map_injective
  simpa only [Functor.map_comp,
    mapHomotopyCategoryPlusCompIso_inv_app_ι_first_coefficient] using
    mapHomotopyCategoryCompIso_inv_first_coefficient_naturality G (ComplexShape.up ℤ) α K.obj

end Plus

end CategoryTheory.Functor
