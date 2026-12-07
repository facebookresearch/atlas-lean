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

public import MathlibExt.Algebra.Homology.FilteredDGPairing.Naturality

/-!
# Products and relative-cohomology edge maps on native pages

For total degree `n=p+q` and cut `a=-p`, the long interval
`Hⁿ(a-r,a)` maps to page `r` by the native cycle lift and boundary
quotient, followed by the inverse page-window chart. Products commute
with these maps because the quotient product agrees with the product
on long-interval representatives.

At page one this map is the inverse of the native first-page interval
isomorphism. Its differential is the genuine connecting morphism from
`Hⁿ(a-1,a)` to `Hⁿ⁺¹(a-2,a-1)`. This computation fixes both the
filtration direction and the cochain sign in the product law.

These are relative-cohomology edge maps at finite page widths. No
stabilization or convergence to an abutment is inferred from their
existence. Naturality uses the actual spectral-object page map.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.ComposableArrows

namespace CategoryTheory.Abelian.SpectralObject.PairingEdges

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The relative-cohomology representative map into a specified native page term. -/
def intervalToPageAt (X : SpectralObject C EInt) (r : ℤ) (hr : 1 ≤ r)
    (pq : ℤ × ℤ) (n a : ℤ) (hn : n = pq.1 + pq.2) (ha : a = -pq.1) :
    X.intervalH n (a - r) a (by omega) ⟶ ((X.skeletalSpectralSequence).page r).X pq :=
  X.windowToCycles n a r hr ≫ X.windowπ n a r r hr hr ≫
    (X.pageWindowIsoAt r hr pq n a hn ha).inv

/-- The page chart reads the representative map as the cycle lift followed by quotient. -/
@[reassoc]
theorem intervalToPageAt_window (X : SpectralObject C EInt)
    (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ) (n a : ℤ)
    (hn : n = pq.1 + pq.2) (ha : a = -pq.1) :
    intervalToPageAt X r hr pq n a hn ha ≫
        (X.pageWindowIsoAt r hr pq n a hn ha).hom =
      X.windowToCycles n a r hr ≫ X.windowπ n a r r hr hr := by
  simp only [intervalToPageAt, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Every long-interval representative map is epic by the two native universal properties. -/
instance intervalToPageAt_epi (X : SpectralObject C EInt)
    (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ) (n a : ℤ)
    (hn : n = pq.1 + pq.2) (ha : a = -pq.1) :
    Epi (intervalToPageAt X r hr pq n a hn ha) := by
  dsimp only [intervalToPageAt]
  infer_instance

/-- The native first-page interval chart at a specified degree and filtration cut. -/
def firstPageIntervalIsoAt (X : SpectralObject C EInt) (pq : ℤ × ℤ)
    (n a : ℤ) (hn : n = pq.1 + pq.2) (ha : a = -pq.1) :
    ((X.skeletalSpectralSequence).page 1).X pq ≅
      X.intervalH n (a - 1) a (by omega) :=
  X.spectralSequenceFirstPageXIso skeletalPageCore pq
    ((a - 1 : ℤ) : EInt) (a : EInt)
    (by subst a; rfl) (by subst a; rfl) n hn

/-- With identity outer arrows, the representative map is the inverse native `E ≅ H` map. -/
@[reassoc]
theorem toCycles_id_πE {ι : Type*} [Category ι] (X : SpectralObject C ι)
    {i j : ι} (f : i ⟶ j) (n : ℤ) :
    X.toCycles (𝟙 i) f f (by simp) n ≫
        X.πE (𝟙 i) f (𝟙 j) (n - 1) n (n + 1) =
      (X.EIsoH f (n - 1) n (n + 1)).inv := by
  rw [← X.cyclesIsoH_hom_EIsoH_inv (n - 1) n (n + 1) (by omega) rfl f,
    ← Category.assoc, X.cyclesIsoH_inv_hom_id, Category.id_comp]

/-- The literal first-page edge is the inverse native interval chart. -/
@[simp]
theorem intervalToPageAt_first (X : SpectralObject C EInt) (pq : ℤ × ℤ)
    (n a : ℤ) (hn : n = pq.1 + pq.2) (ha : a = -pq.1) :
    intervalToPageAt X 1 (by omega) pq n a hn ha =
      (firstPageIntervalIsoAt X pq n a hn ha).inv := by
  subst n a
  dsimp only [intervalToPageAt, firstPageIntervalIsoAt, pageWindowIsoAt]
  rw [X.spectralSequenceFirstPageXIso_inv skeletalPageCore pq
    ((-pq.1 - 1 : ℤ) : EInt) ((-pq.1 : ℤ) : EInt) rfl rfl
    (pq.1 + pq.2 - 1) (pq.1 + pq.2) (pq.1 + pq.2 + 1) rfl (by omega) rfl]
  dsimp only [pageWindowIso, windowToCycles, windowπ]
  simp only [add_sub_cancel_right]
  rw [toCycles_id_πE_assoc]

/-- The first-page representative map is an isomorphism, with no extra model hypothesis. -/
instance intervalToPageAt_first_isIso (X : SpectralObject C EInt) (pq : ℤ × ℤ)
    (n a : ℤ) (hn : n = pq.1 + pq.2) (ha : a = -pq.1) :
    IsIso (intervalToPageAt X 1 (by omega) pq n a hn ha) := by
  rw [intervalToPageAt_first]
  infer_instance

/-- The first-page differential on relative representatives is the actual interval boundary. -/
@[reassoc]
theorem intervalToPageAt_first_d (X : SpectralObject C EInt) (pq : ℤ × ℤ)
    (n a : ℤ) (hn : n = pq.1 + pq.2) (ha : a = -pq.1) :
    intervalToPageAt X 1 (by omega) pq n a hn ha ≫
        ((X.skeletalSpectralSequence).page 1).d pq (pq + (1, 0)) =
      X.intervalδ n (n + 1) (a - 1 - 1) (a - 1) a
        (by omega) (by omega) rfl ≫
        intervalToPageAt X 1 (by omega) (pq + (1, 0)) (n + 1) (a - 1)
          (by simp only [Prod.fst_add, Prod.snd_add]; omega)
          (by simp only [Prod.fst_add]; omega) := by
  rw [intervalToPageAt_first, intervalToPageAt_first]
  have hd := X.spectralSequence_first_page_d_eq skeletalPageCore pq (pq + (1, 0))
    (show (ComplexShape.up' (1, 0)).Rel pq (pq + (1, 0)) from rfl)
    ((a - 1 - 1 : ℤ) : EInt) ((a - 1 : ℤ) : EInt) (a : EInt)
    (by change ((a - 1 - 1 : ℤ) : EInt) = ((-(pq + (1, 0)).1 - 1 : ℤ) : EInt)
        congr 1
        simp only [Prod.fst_add]
        omega)
    (by subst a; rfl) (by subst a; rfl) n (n + 1) hn rfl
  dsimp only [firstPageIntervalIsoAt, intervalδ]
  rw [hd, Iso.inv_hom_id_assoc]

/-- Relative representatives commute with the actual native page-map components. -/
@[reassoc]
theorem intervalToPageAt_naturality {X X' : SpectralObject C EInt} (φ : X ⟶ X')
    (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ) (n a : ℤ)
    (hn : n = pq.1 + pq.2) (ha : a = -pq.1) :
    intervalToPageAt X r hr pq n a hn ha ≫
        (φ.spectralSequencePageMap skeletalPageCore r hr).f pq =
      Hom.intervalComponent φ n (a - r) a (by omega) ≫
        intervalToPageAt X' r hr pq n a hn ha := by
  subst n a
  dsimp only [intervalToPageAt, pageWindowIsoAt]
  simp only [Category.assoc]
  rw [← Hom.windowHom_pageWindowIso_inv φ r hr pq,
    Hom.windowπ_windowHom_assoc, Hom.windowToCycles_windowCyclesHom_assoc]

section Products

variable [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ A : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft A)]
  [∀ A : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight A)]
  {X Y Z : SpectralObject C EInt} (P : IntervalPairing X Y Z)

/-- Product compatibility of the actual representative edges at all finite page widths. -/
@[reassoc]
theorem intervalToPageAt_pair (r : ℤ) (hr : 1 ≤ r)
    (pq pq' t : ℤ × ℤ) (ht : pq + pq' = t)
    (n m k a b s : ℤ) (hn : n = pq.1 + pq.2) (hm : m = pq'.1 + pq'.2)
    (hk : k = t.1 + t.2) (ha : a = -pq.1) (hb : b = -pq'.1) (hs : s = -t.1)
    (hnm : n + m = k) (hab : a + b = s) :
    (intervalToPageAt X r hr pq n a hn ha ⊗ₘ
      intervalToPageAt Y r hr pq' m b hm hb) ≫ P.pagePairTo r hr pq pq' t ht =
      P.pair n m k (a - r) a (b - r) b (s - r) s hnm
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ≫
        intervalToPageAt Z r hr t k s hk hs := by
  dsimp only [intervalToPageAt]
  rw [← tensorHom_comp_tensorHom_assoc,
    P.pagePairTo_window_inv r hr pq pq' t ht n m k a b s hn hm hk ha hb hs hnm hab,
    P.representatives_windowPairTo_assoc n m k hnm a b s hab r r hr hr le_rfl]

/-- In first-page interval coordinates, the native page product is the short-interval product. -/
@[reassoc]
theorem firstPage_product (pq pq' t : ℤ × ℤ) (ht : pq + pq' = t)
    (n m k a b s : ℤ) (hn : n = pq.1 + pq.2) (hm : m = pq'.1 + pq'.2)
    (hk : k = t.1 + t.2) (ha : a = -pq.1) (hb : b = -pq'.1) (hs : s = -t.1)
    (hnm : n + m = k) (hab : a + b = s) :
    ((firstPageIntervalIsoAt X pq n a hn ha).inv ⊗ₘ
      (firstPageIntervalIsoAt Y pq' m b hm hb).inv) ≫ P.pagePairTo 1 (by omega) pq pq' t ht ≫
        (firstPageIntervalIsoAt Z t k s hk hs).hom =
      P.pair n m k (a - 1) a (b - 1) b (s - 1) s hnm
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) := by
  rw [← intervalToPageAt_first, ← intervalToPageAt_first]
  rw [intervalToPageAt_pair_assoc P 1 (by omega) pq pq' t ht n m k a b s
    hn hm hk ha hb hs hnm hab]
  simp only [intervalToPageAt_first, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Products

/-- Representatives from a longer interval use its literal restriction to the page width. -/
def widerIntervalToPageAt (X : SpectralObject C EInt)
    (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ) (n a : ℤ)
    (hn : n = pq.1 + pq.2) (ha : a = -pq.1) (ℓ : ℤ) (hrℓ : r ≤ ℓ) :
    X.intervalH n (a - ℓ) a (by omega) ⟶ ((X.skeletalSpectralSequence).page r).X pq :=
  X.intervalMap n (a - ℓ) a (a - r) a (by omega) (by omega) (by omega) le_rfl ≫
    intervalToPageAt X r hr pq n a hn ha

/-- At equal widths the wider-interval representative is the original edge map. -/
@[simp]
theorem widerIntervalToPageAt_self (X : SpectralObject C EInt)
    (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ) (n a : ℤ)
    (hn : n = pq.1 + pq.2) (ha : a = -pq.1) :
    widerIntervalToPageAt X r hr pq n a hn ha r le_rfl =
      intervalToPageAt X r hr pq n a hn ha := by
  simp only [widerIntervalToPageAt, intervalMap_id, Category.id_comp]

/-- Successive restrictions of long intervals give the same literal edge map. -/
@[reassoc]
theorem widerIntervalToPageAt_restriction (X : SpectralObject C EInt)
    (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ) (n a : ℤ)
    (hn : n = pq.1 + pq.2) (ha : a = -pq.1)
    (ℓ ℓ' : ℤ) (hrℓ' : r ≤ ℓ') (hℓ'ℓ : ℓ' ≤ ℓ) :
    X.intervalMap n (a - ℓ) a (a - ℓ') a (by omega) (by omega) (by omega) le_rfl ≫
        widerIntervalToPageAt X r hr pq n a hn ha ℓ' hrℓ' =
      widerIntervalToPageAt X r hr pq n a hn ha ℓ (hrℓ'.trans hℓ'ℓ) := by
  dsimp only [widerIntervalToPageAt]
  rw [← Category.assoc, intervalMap_comp]

/-- Naturality of the interval restriction used before a page edge. -/
@[reassoc]
theorem intervalMap_naturality {X X' : SpectralObject C EInt} (φ : X ⟶ X')
    (n a b a' b' : ℤ) (hab : a ≤ b) (hab' : a' ≤ b') (ha : a ≤ a') (hb : b ≤ b') :
    X.intervalMap n a b a' b' hab hab' ha hb ≫ Hom.intervalComponent φ n a' b' hab' =
      Hom.intervalComponent φ n a b hab ≫ X'.intervalMap n a b a' b' hab hab' ha hb :=
  (φ.hom n).naturality (homMk₁
    (homOfLE (show (a : EInt) ≤ (a' : EInt) by simpa using ha))
    (homOfLE (show (b : EInt) ≤ (b' : EInt) by simpa using hb)) (by cat_disch))

/-- Coefficient-map naturality includes the literal longer-interval restriction. -/
@[reassoc]
theorem widerIntervalToPageAt_naturality {X X' : SpectralObject C EInt} (φ : X ⟶ X')
    (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ) (n a : ℤ)
    (hn : n = pq.1 + pq.2) (ha : a = -pq.1) (ℓ : ℤ) (hrℓ : r ≤ ℓ) :
    widerIntervalToPageAt X r hr pq n a hn ha ℓ hrℓ ≫
        (φ.spectralSequencePageMap skeletalPageCore r hr).f pq =
      Hom.intervalComponent φ n (a - ℓ) a (by omega) ≫
        widerIntervalToPageAt X' r hr pq n a hn ha ℓ hrℓ := by
  dsimp only [widerIntervalToPageAt]
  rw [Category.assoc, intervalToPageAt_naturality, ← Category.assoc,
    intervalMap_naturality, Category.assoc]

section WiderProducts

variable [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ A : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft A)]
  [∀ A : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight A)]
  {X Y Z : SpectralObject C EInt} (P : IntervalPairing X Y Z)

/-- Multiplication commutes with edge maps from any common interval wider than the page. -/
@[reassoc]
theorem widerIntervalToPageAt_pair (r : ℤ) (hr : 1 ≤ r)
    (pq pq' t : ℤ × ℤ) (ht : pq + pq' = t)
    (n m k a b s : ℤ) (hn : n = pq.1 + pq.2) (hm : m = pq'.1 + pq'.2)
    (hk : k = t.1 + t.2) (ha : a = -pq.1) (hb : b = -pq'.1) (hs : s = -t.1)
    (hnm : n + m = k) (hab : a + b = s) (ℓ : ℤ) (hrℓ : r ≤ ℓ) :
    (widerIntervalToPageAt X r hr pq n a hn ha ℓ hrℓ ⊗ₘ
      widerIntervalToPageAt Y r hr pq' m b hm hb ℓ hrℓ) ≫
        P.pagePairTo r hr pq pq' t ht =
      P.pair n m k (a - ℓ) a (b - ℓ) b (s - ℓ) s hnm
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ≫
        widerIntervalToPageAt Z r hr t k s hk hs ℓ hrℓ := by
  have hp := P.naturality n m k (a - ℓ) a (b - ℓ) b (s - ℓ) s
    (a - r) a (b - r) b (s - r) s hnm
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) le_rfl (by omega) le_rfl (by omega) le_rfl
  dsimp only [widerIntervalToPageAt]
  rw [← tensorHom_comp_tensorHom_assoc, intervalToPageAt_pair,
    ← Category.assoc, hp, Category.assoc]

end WiderProducts
end CategoryTheory.Abelian.SpectralObject.PairingEdges
