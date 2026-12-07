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

public import MathlibExt.Algebra.Homology.FilteredDGPairing.FiniteWindowCohomology
public import MathlibExt.Algebra.Homology.FilteredDGPairing.RelativeCohomology

/-!
# Finite DG products and actual quotient-to-page maps

The original quotient projections from `F_a,G_b,H_{a+b}` commute
with the finite DG pairing and the constructed relative DG pairing.
Their component square is the existing quotient-product representative
equation, with the output upper cut equal to `a+b`.

The cohomology square then joins the finite product directly to the
native page product. This is proved before imposing any endpoint
stabilization hypotheses. The cochain signs are inherited from the two
actual DG pairings and their original differential equations.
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

/-- The actual finite quotient projections give an original DG coefficient square. -/
theorem finiteDGPairing_relativeCompatible
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (l a l' b s : ℤ) (hla : l ≤ a) (hl'b : l' ≤ b) (hs : s ≤ a + b)
    (hleft : l + b ≤ s) (hright : a + l' ≤ s) :
    (D.finiteDGPairing hH a b).Compatible
      (D.relativePairing hH l a l' b s (a + b) hla hl'b hs hleft hright le_rfl)
      (intervalComplexπ F l a hla) (intervalComplexπ G l' b hl'b)
      (intervalComplexπ H s (a + b) hs) := by
  intro n m
  change ((intervalComplexπ F l a hla).f n ⊗ₘ
      (intervalComplexπ G l' b hl'b).f m) ≫
      intervalComponentProduct F G H hH D.toTensorMap D.preservesFiltration
        l a l' b s (a + b) hla hl'b hs hleft hright le_rfl n m (n + m) rfl =
    (HomologicalComplex.ιTensorObj (F.obj (a : EInt)) (G.obj (b : EInt))
      n m (n + m) rfl ≫ (D.finitePair hH a b).f (n + m)) ≫
      (intervalComplexπ H s (a + b) hs).f (n + m)
  rw [intervalComponentProduct_π]
  dsimp only [rawIntervalComponent, rawIntervalMultiply, finitePair]
  have hid : H.map (homOfLE (show ((a + b : ℤ) : EInt) ≤ ((a + b : ℤ) : EInt)
      from le_rfl)) = 𝟙 (H.obj ((a + b : ℤ) : EInt)) := by
    rw [show homOfLE (show ((a + b : ℤ) : EInt) ≤ ((a + b : ℤ) : EInt) from le_rfl) =
      𝟙 ((a + b : ℤ) : EInt) from Subsingleton.elim _ _, H.map_id]
  rw [hid]
  simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f,
    Category.id_comp, Category.assoc]

/-- The original finite DG cohomology product commutes with the actual native page maps. -/
@[reassoc]
theorem nativePage_finiteProduct
    (hF : ∀ {i j : EInt} (f : i ⟶ j), Mono (F.map f))
    (hG : ∀ {i j : EInt} (f : i ⟶ j), Mono (G.map f))
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (r : ℤ) (hr : 1 ≤ r) (pq pq' t : ℤ × ℤ) (ht : pq + pq' = t)
    (n m k a b : ℤ) (hn : n = pq.1 + pq.2) (hm : m = pq'.1 + pq'.2)
    (hk : k = t.1 + t.2) (ha : a = -pq.1) (hb : b = -pq'.1) (hs : a + b = -t.1)
    (hnm : n + m = k) :
    (cohomologyToPageAt F hF r hr pq n a hn ha ⊗ₘ
      cohomologyToPageAt G hG r hr pq' m b hm hb) ≫
        (D.intervalPairing hF hG hH).pagePairTo r hr pq pq' t ht =
      (D.finiteDGPairing hH a b).homologyProductAt n m k hnm ≫
        cohomologyToPageAt H hH r hr t k (a + b) hk hs := by
  have hc := D.finiteDGPairing_relativeCompatible hH
    (a - r) a (b - r) b (a + b - r)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  dsimp only [cohomologyToPageAt]
  rw [← tensorHom_comp_tensorHom_assoc, Category.assoc,
    D.nativePage_relativeProduct hF hG hH r hr pq pq' t ht n m k a b (a + b)
      hn hm hk ha hb hs hnm rfl,
    ← Category.assoc, hc.homologyProductAt n m k hnm, Category.assoc]

end HomologicalComplex.DGCochainPairing.Filtered
