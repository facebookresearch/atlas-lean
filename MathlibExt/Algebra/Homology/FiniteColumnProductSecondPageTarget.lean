/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.FiniteColumnProductFirstPageTarget
public import MathlibExt.Algebra.Homology.HomologyIsoScTarget

/-!
# The actual successor target comparison preserves the signed E₂ computation

The physical first-page cochain isomorphism gives a square between its
original three-term signed-row presentations. Exact target transport of
the native specified-index homology comparison identifies this square
with the actual `(1,2)` successor comparison. The resulting equality
preserves the original signed second-page chart, and its canonical integer
untwist gives the original phase-normalized horizontal-row chart.

Only the constructed physical first-page and successor comparisons occur.
No full higher-page morphism, `d₂` compatibility or expected E₂ computing
square is supplied or inferred.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open HomologicalComplex₂.ResolutionProductTailCoefficient

universe uD vD uE vE

namespace HomologicalComplex₂

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (K : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)) [K.HasTotal (.down ℤ)]
  (H : D ⥤ E) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  (hz : ∀ q r : ℤ, r < 0 → IsZero ((K.X q).X r))
  (b : ℤ) (hupper : ∀ q r : ℤ, b ≤ r → IsZero ((K.X q).X r))

local notation "KH" => H.op.mapBicomplexInt K
local instance : KH.HasTotal (.down ℤ) := hasTotal_map_of_finiteColumns K H hz b hupper

/-- The constructed first-page map preserves the actual original
three-term short-complex comparison with the signed horizontal row. -/
theorem finiteColumnFirstPageTargetIso_shortComplex (p q : ℤ) :
    (shortComplexFunctor' E (ComplexShape.up' ((1, 0) : ℤ × ℤ))
      (p - 1, q) (p, q) (p + 1, q)).map (finiteColumnFirstPageTargetIso K H hz b hupper).hom ≫
        (KH.dualResolutionTailE1ShortComplexIso p q).hom =
      H.mapShortComplex.map (K.dualResolutionTailE1ShortComplexIso p q).hom ≫
        (shortComplexFunctor' E (.up ℤ) (p - 1) p (p + 1)).map
          (signedHorizontalTargetIso K H q).hom := by
  apply ShortComplex.Hom.ext
  · exact (finiteColumnFirstPageTargetIso_term K H hz b hupper (p - 1) q).symm
  · exact (finiteColumnFirstPageTargetIso_term K H hz b hupper p q).symm
  · exact (finiteColumnFirstPageTargetIso_term K H hz b hupper (p + 1) q).symm

/-- The actual native successor comparison preserves the original
signed E₂ horizontal-row homology computation at every integer bidegree. -/
@[reassoc]
theorem finiteColumnSecondPageTargetIso_signed (p q : ℤ) :
    (finiteColumnSecondPageTargetIso K H hz b hupper (p, q)).hom ≫
        (KH.dualResolutionTailE2SignedHomologyIso p q).hom =
      H.map (K.dualResolutionTailE2SignedHomologyIso p q).hom ≫
        (signedHorizontalRowHomologyTargetIso K H q p).hom := by
  let X := K.dualResolutionTailSpectralSequence.page 1
  let Y := KH.dualResolutionTailSpectralSequence.page 1
  let Z := K.dualResolutionSignedHorizontalHomologyComplex q
  let W := KH.dualResolutionSignedHorizontalHomologyComplex q
  let φ := (finiteColumnFirstPageTargetIso K H hz b hupper).hom
  let χ := (signedHorizontalTargetIso K H q).hom
  let σ := (shortComplexFunctor' E (ComplexShape.up' ((1, 0) : ℤ × ℤ))
    (p - 1, q) (p, q) (p + 1, q)).map φ
  let τ := (shortComplexFunctor' E (.up ℤ) (p - 1) p (p + 1)).map χ
  let hp := (ComplexShape.up' ((1, 0) : ℤ × ℤ)).prev_eq' (by ext <;> simp :
    (ComplexShape.up' ((1, 0) : ℤ × ℤ)).Rel (p - 1, q) (p, q))
  let hn := (ComplexShape.up' ((1, 0) : ℤ × ℤ)).next_eq' (by ext <;> simp :
    (ComplexShape.up' ((1, 0) : ℤ × ℤ)).Rel (p, q) (p + 1, q))
  let eX := X.homologyIsoSc' (p - 1, q) (p, q) (p + 1, q) hp hn
  let eY := Y.homologyIsoSc' (p - 1, q) (p, q) (p + 1, q) hp hn
  let eHX := ((H.mapHomologicalComplex (ComplexShape.up' ((1, 0) : ℤ × ℤ))).obj X).
    homologyIsoSc' (p - 1, q) (p, q) (p + 1, q) hp hn
  let eZ := Z.homologyIsoSc' (p - 1) p (p + 1) (CochainComplex.prev ℤ p) (CochainComplex.next ℤ p)
  let eW := W.homologyIsoSc' (p - 1) p (p + 1) (CochainComplex.prev ℤ p) (CochainComplex.next ℤ p)
  let eHZ := ((H.mapHomologicalComplex (.up ℤ)).obj Z).homologyIsoSc'
    (p - 1) p (p + 1) (CochainComplex.prev ℤ p) (CochainComplex.next ℤ p)
  have hφ : homologyMap φ (p, q) ≫ eY.hom = eHX.hom ≫ ShortComplex.homologyMap σ :=
    homologyScCompare_naturality φ (p - 1, q) (p, q) (p + 1, q) hp hn
  have hχ : ShortComplex.homologyMap τ ≫ eW.inv = eHZ.inv ≫ homologyMap χ p := by
    have h := homologyScCompare_naturality χ (p - 1) p (p + 1)
      (CochainComplex.prev ℤ p) (CochainComplex.next ℤ p)
    apply (cancel_mono eW.hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [h, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hX := map_homologyIsoSc'_hom X H (p - 1, q) (p, q) (p + 1, q) hp hn
  have hZ := map_homologyIsoSc'_inv Z H (p - 1) p (p + 1)
    (CochainComplex.prev ℤ p) (CochainComplex.next ℤ p)
  have hθ := ShortComplex.mapHomologyIso_inv_naturality
    (K.dualResolutionTailE1ShortComplexIso p q).hom H
  have hSC := congrArg ShortComplex.homologyMap
    (finiteColumnFirstPageTargetIso_shortComplex K H hz b hupper p q)
  simp only [ShortComplex.homologyMap_comp] at hSC
  have hcompute : ((X.sc (p, q)).mapHomologyIso H).inv ≫ homologyMap φ (p, q) ≫ eY.hom ≫
      ShortComplex.homologyMap (KH.dualResolutionTailE1ShortComplexIso p q).hom ≫ eW.inv =
    H.map eX.hom ≫
      H.map (ShortComplex.homologyMap (K.dualResolutionTailE1ShortComplexIso p q).hom) ≫
      H.map eZ.inv ≫ ((Z.sc p).mapHomologyIso H).inv ≫ homologyMap χ p := by
    simp only [Category.assoc]
    rw [reassoc_of% hφ, ← reassoc_of% hX, reassoc_of% hSC,
      ← reassoc_of% hθ, hχ, ← reassoc_of% hZ]
  have hpage : (finiteColumnSecondPageTargetIso K H hz b hupper (p, q)).hom ≫
      (KH.dualResolutionTailSpectralSequence.iso 1 2 (p, q) rfl le_rfl).inv =
    ((H.mapSpectralSequence K.dualResolutionTailSpectralSequence).iso 1 2 (p, q) rfl le_rfl).inv ≫
      homologyMap φ (p, q) := by
    apply (cancel_mono (KH.dualResolutionTailSpectralSequence.iso 1 2 (p, q) rfl le_rfl).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← finiteColumnSecondPageTargetIso_successor K H hz b hupper (p, q),
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  change (finiteColumnSecondPageTargetIso K H hz b hupper (p, q)).hom ≫
      ((KH.dualResolutionTailSpectralSequence.iso 1 2 (p, q) rfl le_rfl).inv ≫
        eY.hom ≫
          ShortComplex.homologyMap (KH.dualResolutionTailE1ShortComplexIso p q).hom ≫ eW.inv) =
    H.map ((K.dualResolutionTailSpectralSequence.iso 1 2 (p, q) rfl le_rfl).inv ≫
      eX.hom ≫ ShortComplex.homologyMap (K.dualResolutionTailE1ShortComplexIso p q).hom ≫ eZ.inv) ≫
        (((Z.sc p).mapHomologyIso H).inv ≫ homologyMap χ p)
  simp only [Category.assoc]
  rw [reassoc_of% hpage, CategoryTheory.Functor.mapSpectralSequence_iso]
  simp only [Iso.trans_inv, Functor.mapIso_inv, Category.assoc]
  change H.map (K.dualResolutionTailSpectralSequence.iso 1 2 (p, q) rfl le_rfl).inv ≫
      (((X.sc (p, q)).mapHomologyIso H).inv ≫ homologyMap φ (p, q) ≫ eY.hom ≫
        ShortComplex.homologyMap (KH.dualResolutionTailE1ShortComplexIso p q).hom ≫ eW.inv) = _
  rw [hcompute]
  simp only [Functor.map_comp, Category.assoc]

/-- Canonical integer sign untwisting gives the phase-normalized actual
horizontal-homology-row comparison for the same physical successor map. -/
@[reassoc]
theorem finiteColumnSecondPageTargetIso_homologyRow (p q : ℤ) :
    (finiteColumnSecondPageTargetIso K H hz b hupper (p, q)).hom ≫
        (KH.dualResolutionTailE2HomologyResolutionIso p q).hom =
      H.map (K.dualResolutionTailE2HomologyResolutionIso p q).hom ≫
        (horizontalRowHomologyTargetIso K H q p).hom := by
  dsimp only [dualResolutionTailE2HomologyResolutionIso, Iso.trans_hom]
  rw [← Category.assoc, finiteColumnSecondPageTargetIso_signed K H hz b hupper p q,
    Category.assoc, signedHorizontalRowHomologyTargetIso_untwist K H q p,
    ← Category.assoc, ← Functor.map_comp]

end HomologicalComplex₂
