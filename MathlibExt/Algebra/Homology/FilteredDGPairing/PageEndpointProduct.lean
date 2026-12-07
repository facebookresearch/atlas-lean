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

public import MathlibExt.Algebra.Homology.FilteredDGPairing.FiniteQuotientProduct
public import Mathlib.CategoryTheory.Limits.Shapes.NormalMono.Equalizers

/-!
# The native finite-page product is the earned endpoint product

Assume the three monomorphic cochain filtrations have zero bottom
objects. The native endpoint product commutes with the original finite
DG cohomology product on `Hⁿ(F_a) ⊗ Hᵐ(G_b)`.

At a page satisfying the explicit omitted-interval vanishings, those
same classes map epically to the native page terms. Their finite-page
product equation and the endpoint representative equation therefore
prove the actual page-to-endpoint product square. Neither product nor
the comparison square is supplied as an outcome hypothesis.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.ComposableArrows CategoryTheory.Abelian.SpectralObject

namespace HomologicalComplex.DGCochainPairing.Filtered

variable {C : Type u} [Category.{v} C] [Abelian C]
  [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ X : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight X)]
  {F G H : EInt ⥤ CochainComplex C ℤ} (D : Filtered F G H)
  [HomologicalComplex.HasTensor (F.obj ⊤) (G.obj ⊤)]
  [∀ a b : ℤ, HomologicalComplex.HasTensor (F.obj (a : EInt)) (G.obj (b : EInt))]

private instance tensorLeft_preservesEpimorphisms (X : C) :
    (tensorLeft X).PreservesEpimorphisms :=
  NormalMonoCategory.preservesEpimorphisms_of_preservesCokernels (tensorLeft X)

private instance tensorRight_preservesEpimorphisms (X : C) :
    (tensorRight X).PreservesEpimorphisms :=
  NormalMonoCategory.preservesEpimorphisms_of_preservesCokernels (tensorRight X)

/-- Original finite DG cohomology classes compute the earned native endpoint product. -/
@[reassoc]
theorem nativeEndpoint_finiteProduct
    (hF : ∀ {i j : EInt} (f : i ⟶ j), Mono (F.map f))
    (hG : ∀ {i j : EInt} (f : i ⟶ j), Mono (G.map f))
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (hbotF : IsZero (F.obj ⊥)) (hbotG : IsZero (G.obj ⊥)) (hbotH : IsZero (H.obj ⊥))
    (n m k a b : ℤ) (hnm : n + m = k) :
    (cohomologyToEndpointAt F hF hbotF n a ⊗ₘ
      cohomologyToEndpointAt G hG hbotG m b) ≫
        D.nativeEndpointProduct hF hG hH hbotF hbotG hbotH
          (a - 1) a (b - 1) b (a + b - 1) (a + b) n m k
          (by omega) (by omega) (by omega) (by omega) (by omega) le_rfl hnm =
      (D.finiteDGPairing hH a b).homologyProductAt n m k hnm ≫
        cohomologyToEndpointAt H hH hbotH k (a + b) := by
  apply (cancel_mono (endpointGradedIso H hH hbotH k (a + b - 1) (a + b) (by omega)).hom).1
  dsimp only [cohomologyToEndpointAt]
  simp only [← tensorHom_comp_tensorHom, Category.assoc]
  rw [nativeEndpointProduct_projection, endpointGradedIso_projection]
  simp only [tensorHom_comp_tensorHom_assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, Category.id_comp]
  simp only [cohomologyImageUpperProduct, cohomologyImageStep_self,
    Category.comp_id, Category.assoc]
  rw [cohomologyImageProduct_representatives_assoc]

/-- Omitted-interval vanishings identify the actual native page product with the endpoint product. -/
@[reassoc]
theorem nativePage_endpointProduct
    (hF : ∀ {i j : EInt} (f : i ⟶ j), Mono (F.map f))
    (hG : ∀ {i j : EInt} (f : i ⟶ j), Mono (G.map f))
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (hbotF : IsZero (F.obj ⊥)) (hbotG : IsZero (G.obj ⊥)) (hbotH : IsZero (H.obj ⊥))
    (r : ℤ) (hr : 1 ≤ r) (pq pq' t : ℤ × ℤ) (ht : pq + pq' = t)
    (n m k a b : ℤ) (hn : n = pq.1 + pq.2) (hm : m = pq'.1 + pq'.2)
    (hk : k = t.1 + t.2) (ha : a = -pq.1) (hb : b = -pq'.1) (hs : a + b = -t.1)
    (hnm : n + m = k)
    (hleftF : IsZero (((ofMonicComplexDiagram F hF).H (n + 1)).obj (mk₁
      (homOfLE (bot_le : (⊥ : EInt) ≤ ((a - r : ℤ) : EInt))))))
    (hrightF : IsZero (((ofMonicComplexDiagram F hF).H (n - 1)).obj (mk₁
      (homOfLE (le_top : ((a + r - 1 : ℤ) : EInt) ≤ ⊤)))))
    (hleftG : IsZero (((ofMonicComplexDiagram G hG).H (m + 1)).obj (mk₁
      (homOfLE (bot_le : (⊥ : EInt) ≤ ((b - r : ℤ) : EInt))))))
    (hrightG : IsZero (((ofMonicComplexDiagram G hG).H (m - 1)).obj (mk₁
      (homOfLE (le_top : ((b + r - 1 : ℤ) : EInt) ≤ ⊤)))))
    (hleftH : IsZero (((ofMonicComplexDiagram H hH).H (k + 1)).obj (mk₁
      (homOfLE (bot_le : (⊥ : EInt) ≤ ((a + b - r : ℤ) : EInt))))))
    (hrightH : IsZero (((ofMonicComplexDiagram H hH).H (k - 1)).obj (mk₁
      (homOfLE (le_top : ((a + b + r - 1 : ℤ) : EInt) ≤ ⊤))))) :
    (((ofMonicComplexDiagram F hF).pageEndpointIsoAt r hr pq n a hn ha hleftF hrightF).hom ⊗ₘ
      ((ofMonicComplexDiagram G hG).pageEndpointIsoAt r hr pq' m b hm hb hleftG hrightG).hom) ≫
        D.nativeEndpointProduct hF hG hH hbotF hbotG hbotH
          (a - 1) a (b - 1) b (a + b - 1) (a + b) n m k
          (by omega) (by omega) (by omega) (by omega) (by omega) le_rfl hnm =
      (D.intervalPairing hF hG hH).pagePairTo r hr pq pq' t ht ≫
        ((ofMonicComplexDiagram H hH).pageEndpointIsoAt r hr t k (a + b) hk hs
          hleftH hrightH).hom := by
  letI := cohomologyToPageAt_epi F hF hbotF r hr pq n a hn ha hleftF hrightF
  letI := cohomologyToPageAt_epi G hG hbotG r hr pq' m b hm hb hleftG hrightG
  letI : Epi (cohomologyToPageAt F hF r hr pq n a hn ha ⊗ₘ
      cohomologyToPageAt G hG r hr pq' m b hm hb) := epi_tensorHom_of_preservesEpimorphisms
  apply (cancel_epi (cohomologyToPageAt F hF r hr pq n a hn ha ⊗ₘ
    cohomologyToPageAt G hG r hr pq' m b hm hb)).1
  rw [tensorHom_comp_tensorHom_assoc,
    cohomologyToPageAt_endpoint F hF hbotF r hr pq n a hn ha hleftF hrightF,
    cohomologyToPageAt_endpoint G hG hbotG r hr pq' m b hm hb hleftG hrightG,
    D.nativeEndpoint_finiteProduct hF hG hH hbotF hbotG hbotH n m k a b hnm,
    ← Category.assoc,
    D.nativePage_finiteProduct hF hG hH r hr pq pq' t ht n m k a b hn hm hk ha hb hs hnm,
    Category.assoc,
    cohomologyToPageAt_endpoint H hH hbotH r hr t k (a + b) hk hs hleftH hrightH]

end HomologicalComplex.DGCochainPairing.Filtered
