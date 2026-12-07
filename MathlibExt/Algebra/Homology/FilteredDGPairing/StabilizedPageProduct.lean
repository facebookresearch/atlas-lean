/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.SpectralObject.StabilizedPageComparison
public import MathlibExt.Algebra.Homology.FilteredDGPairing.PageEndpointProduct

/-!
# DG product compatibility across stabilized native page terms

For the original filtered DG pairing, endpoint-padding identifies the
native product at each stabilized width with the same earned endpoint
product. The actual comparisons between two stabilized page terms
therefore commute with their native products.

The bounds below consist only of the original omitted-interval
cohomology vanishings. The product squares follow from the DG
representatives proved at each page, rather than being supplied as laws.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Abelian.SpectralObject

namespace HomologicalComplex.DGCochainPairing.Filtered

variable {C : Type u} [Category.{v} C] [Abelian C]
  [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ X : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight X)]
  {F G H : EInt ⥤ CochainComplex C ℤ} (D : Filtered F G H)
  [HomologicalComplex.HasTensor (F.obj ⊤) (G.obj ⊤)]
  [∀ a b : ℤ, HomologicalComplex.HasTensor (F.obj (a : EInt)) (G.obj (b : EInt))]

/-- The earned stabilized-term comparisons commute with the two actual native page products. -/
@[reassoc]
theorem nativePage_stabilizedProduct
    (hF : ∀ {i j : EInt} (f : i ⟶ j), Mono (F.map f))
    (hG : ∀ {i j : EInt} (f : i ⟶ j), Mono (G.map f))
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (hbotF : IsZero (F.obj ⊥)) (hbotG : IsZero (G.obj ⊥)) (hbotH : IsZero (H.obj ⊥))
    (r s : ℤ) (hr : 1 ≤ r) (hs : 1 ≤ s) (pq pq' t : ℤ × ℤ) (ht : pq + pq' = t)
    (n m k a b : ℤ) (hn : n = pq.1 + pq.2) (hm : m = pq'.1 + pq'.2)
    (hk : k = t.1 + t.2) (ha : a = -pq.1) (hb : b = -pq'.1) (hc : a + b = -t.1)
    (hnm : n + m = k)
    (brF : PageEndpointBounds (ofMonicComplexDiagram F hF) n a r)
    (bsF : PageEndpointBounds (ofMonicComplexDiagram F hF) n a s)
    (brG : PageEndpointBounds (ofMonicComplexDiagram G hG) m b r)
    (bsG : PageEndpointBounds (ofMonicComplexDiagram G hG) m b s)
    (brH : PageEndpointBounds (ofMonicComplexDiagram H hH) k (a + b) r)
    (bsH : PageEndpointBounds (ofMonicComplexDiagram H hH) k (a + b) s) :
    (((ofMonicComplexDiagram F hF).stabilizedPageIso r s hr hs pq n a hn ha brF bsF).hom ⊗ₘ
      ((ofMonicComplexDiagram G hG).stabilizedPageIso r s hr hs pq' m b hm hb brG bsG).hom) ≫
        (D.intervalPairing hF hG hH).pagePairTo s hs pq pq' t ht =
      (D.intervalPairing hF hG hH).pagePairTo r hr pq pq' t ht ≫
        ((ofMonicComplexDiagram H hH).stabilizedPageIso r s hr hs t k (a + b) hk hc brH bsH).hom := by
  apply (cancel_mono ((ofMonicComplexDiagram H hH).pageEndpointIsoAt s hs t k (a + b) hk hc
    bsH.lower bsH.upper).hom).1
  rw [Category.assoc, ← D.nativePage_endpointProduct hF hG hH hbotF hbotG hbotH
      s hs pq pq' t ht n m k a b hn hm hk ha hb hc hnm
      bsF.lower bsF.upper bsG.lower bsG.upper bsH.lower bsH.upper]
  dsimp only [stabilizedPageIso, Iso.trans_hom, Iso.symm_hom]
  simp only [Category.assoc]
  rw [tensorHom_comp_tensorHom_assoc]
  simp only [Iso.inv_hom_id, Category.comp_id]
  rw [D.nativePage_endpointProduct hF hG hH hbotF hbotG hbotH
    r hr pq pq' t ht n m k a b hn hm hk ha hb hc hnm
    brF.lower brF.upper brG.lower brG.upper brH.lower brH.upper]

end HomologicalComplex.DGCochainPairing.Filtered
