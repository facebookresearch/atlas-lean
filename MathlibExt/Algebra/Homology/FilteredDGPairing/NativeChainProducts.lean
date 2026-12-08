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

public import MathlibExt.Algebra.Homology.SpectralObject.NativeSuccessorChains
public import MathlibExt.Algebra.Homology.FilteredDGPairing.StabilizedPageProduct

/-!
# DG product compatibility of finite native successor composites

The actual finite native homology-successor composite agrees with the
endpoint-derived term comparison. The original filtered DG pairing
therefore gives compatibility of these native composites with the
native page products. Bounds concern the original omitted intervals
at every intermediate width.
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
  [∀ A : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft A)]
  [∀ A : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight A)]
  {F G H : EInt ⥤ CochainComplex C ℤ} (D : Filtered F G H)
  [HomologicalComplex.HasTensor (F.obj ⊤) (G.obj ⊤)]
  [∀ a b : ℤ, HomologicalComplex.HasTensor (F.obj (a : EInt)) (G.obj (b : EInt))]

/-- The actual finite native successor composites commute with the original DG native page products. -/
@[reassoc]
theorem nativePage_nativeChainProduct
    (hF : ∀ {i j : EInt} (f : i ⟶ j), Mono (F.map f))
    (hG : ∀ {i j : EInt} (f : i ⟶ j), Mono (G.map f))
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (hbotF : IsZero (F.obj ⊥)) (hbotG : IsZero (G.obj ⊥)) (hbotH : IsZero (H.obj ⊥))
    (r : ℤ) (hr : 1 ≤ r) (pq pq' : ℤ × ℤ) (N : ℕ)
    (bF : ∀ j : ℕ, j ≤ N → PageEndpointBounds (ofMonicComplexDiagram F hF)
      (pq.1 + pq.2) (-pq.1) (r + (j : ℤ)))
    (bG : ∀ j : ℕ, j ≤ N → PageEndpointBounds (ofMonicComplexDiagram G hG)
      (pq'.1 + pq'.2) (-pq'.1) (r + (j : ℤ)))
    (bH : ∀ j : ℕ, j ≤ N → PageEndpointBounds (ofMonicComplexDiagram H hH)
      ((pq + pq').1 + (pq + pq').2) (-(pq + pq').1) (r + (j : ℤ))) :
    (((ofMonicComplexDiagram F hF).nativeSuccessorChainIso r hr pq N bF).hom ⊗ₘ
      ((ofMonicComplexDiagram G hG).nativeSuccessorChainIso r hr pq' N bG).hom) ≫
        (D.intervalPairing hF hG hH).pagePairTo (r + (N : ℤ)) (by omega) pq pq' (pq + pq') rfl =
      (D.intervalPairing hF hG hH).pagePairTo r hr pq pq' (pq + pq') rfl ≫
        ((ofMonicComplexDiagram H hH).nativeSuccessorChainIso r hr (pq + pq') N bH).hom := by
  rw [CategoryTheory.Abelian.SpectralObject.nativeSuccessorChainIso_eq_stabilizedPageIso,
    CategoryTheory.Abelian.SpectralObject.nativeSuccessorChainIso_eq_stabilizedPageIso,
    CategoryTheory.Abelian.SpectralObject.nativeSuccessorChainIso_eq_stabilizedPageIso]
  exact D.nativePage_stabilizedProduct hF hG hH hbotF hbotG hbotH
    r (r + (N : ℤ)) hr (by omega) pq pq' (pq + pq') rfl
    (pq.1 + pq.2) (pq'.1 + pq'.2) ((pq + pq').1 + (pq + pq').2) (-pq.1) (-pq'.1)
    rfl rfl rfl rfl rfl (by dsimp; omega) (by dsimp; omega)
    (by simpa only [Nat.cast_zero, add_zero] using bF 0 (Nat.zero_le N)) (bF N le_rfl)
    (by simpa only [Nat.cast_zero, add_zero] using bG 0 (Nat.zero_le N)) (bG N le_rfl)
    (by simpa only [Nat.cast_zero, add_zero] using bH 0 (Nat.zero_le N)) (bH N le_rfl)

end HomologicalComplex.DGCochainPairing.Filtered
