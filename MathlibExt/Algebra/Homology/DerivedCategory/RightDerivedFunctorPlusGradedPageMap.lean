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

public import
  MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusFiltrationProjection

/-!
# Graded abutment maps to the actual right-derived pages

For a bounded-below derived object, the inverse graded comparison followed by
an inverse-tower projection gives a map to every page of the incoming-zero
tail. These maps commute with the actual tower transitions and with maps of
derived objects. At an earlier page, the map is the stable graded coordinate
followed by the transition from the computed stable stage.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace CategoryTheory.Functor

open Limits Opposite

universe u₁ u₂ v₁ v₂ w₁ w₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Abelian C] [Abelian D] [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D]
  [EnoughInjectives C] (F : C ⥤ D) [F.Additive]

/-- The actual graded abutment maps to each page of the incoming-zero tail. -/
def rightDerivedFunctorPlusGradedToPage
    (K : DerivedCategory.Plus C) (b : ℤ) [K.IsGE b] (p q : ℤ) (k : ℕ) :
    F.rightDerivedFunctorPlusGraded K (p + q) p ⟶
      (F.rightDerivedFunctorPlusPageTower K p q).obj (op k) := by
  letI := F.rightDerivedFunctorPlusPageTower_hasLimit K b p q
  let e : limit (F.rightDerivedFunctorPlusPageTower K p q) ≅
      F.rightDerivedFunctorPlusGraded K (p + q) p :=
    F.rightDerivedFunctorPlusPageInfinityGradedIso K b p q
  exact e.inv ≫
    limit.π (F.rightDerivedFunctorPlusPageTower K p q) (op k)

/-- Graded abutment maps preserve the actual inverse-page transition. -/
@[reassoc]
theorem rightDerivedFunctorPlusGradedToPage_succ
    (K : DerivedCategory.Plus C) (b : ℤ) [K.IsGE b] (p q : ℤ) (k : ℕ) :
    F.rightDerivedFunctorPlusGradedToPage K b p q (k + 1) ≫
        (F.rightDerivedFunctorPlusPageTower K p q).map
          (homOfLE (Nat.le_succ k)).op =
      F.rightDerivedFunctorPlusGradedToPage K b p q k := by
  let T := F.rightDerivedFunctorPlusPageTower K p q
  letI : HasLimit T := F.rightDerivedFunctorPlusPageTower_hasLimit K b p q
  let e : limit T ≅ F.rightDerivedFunctorPlusGraded K (p + q) p :=
    F.rightDerivedFunctorPlusPageInfinityGradedIso K b p q
  have h : (e.inv ≫ limit.π T (op (k + 1))) ≫ T.map (homOfLE (Nat.le_succ k)).op =
      e.inv ≫ limit.π T (op k) := by
    calc
      (e.inv ≫ limit.π T (op (k + 1))) ≫ T.map (homOfLE (Nat.le_succ k)).op =
          e.inv ≫ (limit.π T (op (k + 1)) ≫ T.map (homOfLE (Nat.le_succ k)).op) :=
            Category.assoc _ _ _
      _ = e.inv ≫ limit.π T (op k) :=
        congrArg (fun f => e.inv ≫ f) (limit.w T (homOfLE (Nat.le_succ k)).op)
  simpa only [rightDerivedFunctorPlusGradedToPage, rightDerivedFunctorPlusPageInfinity,
    T, e] using h

/-- At an earlier tower stage, the actual map is the stable graded inverse
followed by the actual transition from the computed stable stage. -/
theorem rightDerivedFunctorPlusGradedToPage_eq_stableTransition
    (K : DerivedCategory.Plus C) (b : ℤ) [K.IsGE b] (p q : ℤ)
    (k : ℕ) (hk : k ≤ rightDerivedFunctorPlusPageTowerStableOffset b p q) :
    let a := rightDerivedFunctorPlusPageTowerStart p
    let N := rightDerivedFunctorPlusPageTowerStableOffset b p q
    F.rightDerivedFunctorPlusGradedToPage K b p q k =
      (F.rightDerivedFunctorPlusPageGradedIso K b (a + N) (by
        have ha : 2 ≤ a := le_max_left _ _
        omega) p q (by
          dsimp [a, N, rightDerivedFunctorPlusPageTowerStableOffset]
          omega) (by
            have hp : p + 1 ≤ a := le_max_right _ _
            omega)).inv ≫
        (F.rightDerivedFunctorPlusPageTower K p q).map (homOfLE hk).op := by
  exact F.rightDerivedFunctorPlusPageInfinityGradedIso_inv_π K b p q k hk

variable {K L : DerivedCategory.Plus C}

/-- The maps from the actual graded abutment to every tower page are natural
for the same right-derived truncation spectral sequence. -/
@[reassoc]
theorem rightDerivedFunctorPlusGradedToPage_naturality
    (f : K ⟶ L) (b : ℤ) [K.IsGE b] [L.IsGE b] (p q : ℤ) (k : ℕ) :
    F.rightDerivedFunctorPlusGradedMap f (p + q) p ≫
        F.rightDerivedFunctorPlusGradedToPage L b p q k =
      F.rightDerivedFunctorPlusGradedToPage K b p q k ≫
        ((F.rightDerivedFunctorPlusSpectralSequenceMap f).hom
          (rightDerivedFunctorPlusPageTowerStart p + k) (by
            have ha : 2 ≤ rightDerivedFunctorPlusPageTowerStart p := le_max_left _ _
            omega)).f (p, q) := by
  let TK := F.rightDerivedFunctorPlusPageTower K p q
  let TL := F.rightDerivedFunctorPlusPageTower L p q
  letI : HasLimit TK := F.rightDerivedFunctorPlusPageTower_hasLimit K b p q
  letI : HasLimit TL := F.rightDerivedFunctorPlusPageTower_hasLimit L b p q
  let eK : limit TK ≅ F.rightDerivedFunctorPlusGraded K (p + q) p :=
    F.rightDerivedFunctorPlusPageInfinityGradedIso K b p q
  let eL : limit TL ≅ F.rightDerivedFunctorPlusGraded L (p + q) p :=
    F.rightDerivedFunctorPlusPageInfinityGradedIso L b p q
  let fInfinity : limit TK ⟶ limit TL := F.rightDerivedFunctorPlusPageInfinityMap f b p q
  have hInfinity : fInfinity ≫ eL.hom =
      eK.hom ≫ F.rightDerivedFunctorPlusGradedMap f (p + q) p :=
    F.rightDerivedFunctorPlusPageInfinityGradedIso_naturality f b p q
  have hgraded : F.rightDerivedFunctorPlusGradedMap f (p + q) p ≫ eL.inv =
      eK.inv ≫ fInfinity := by
    apply (cancel_epi eK.hom).1
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc, ← hInfinity]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let φ : TK ⟶ TL := (F.rightDerivedFunctorPlusSpectralSequence K).inversePageTowerMap
    (F.rightDerivedFunctorPlusSpectralSequenceMap f)
    (rightDerivedFunctorPlusPageTowerStart p) (le_max_left _ _) (p, q)
    (F.rightDerivedFunctorPlusPageTower_incoming K p q)
    (F.rightDerivedFunctorPlusPageTower_incoming L p q)
  have ha : 2 ≤ rightDerivedFunctorPlusPageTowerStart p := by
    simpa only [rightDerivedFunctorPlusPageTowerStart] using le_max_left (2 : ℤ) (p + 1)
  have hr : 2 ≤ rightDerivedFunctorPlusPageTowerStart p + k := by omega
  have hcomponent : φ.app (op k) =
      ((F.rightDerivedFunctorPlusSpectralSequenceMap f).hom
        (rightDerivedFunctorPlusPageTowerStart p + k) hr).f (p, q) := rfl
  have hπ : fInfinity ≫ limit.π TL (op k) =
      limit.π TK (op k) ≫ φ.app (op k) := by
    have h := limMap_π φ (op k)
    simpa only [fInfinity, TK, TL, rightDerivedFunctorPlusPageInfinityMap,
      rightDerivedFunctorPlusPageTower, CategoryTheory.SpectralSequence.inversePageInfinityMap,
      rightDerivedFunctorPlusPageTowerStart, φ] using h
  have hmap : F.rightDerivedFunctorPlusGradedMap f (p + q) p ≫
      (eL.inv ≫ limit.π TL (op k)) =
      (eK.inv ≫ limit.π TK (op k)) ≫ φ.app (op k) := by
    calc
      F.rightDerivedFunctorPlusGradedMap f (p + q) p ≫ (eL.inv ≫ limit.π TL (op k)) =
          eK.inv ≫ (fInfinity ≫ limit.π TL (op k)) := by
            rw [← Category.assoc, hgraded, Category.assoc]
      _ = eK.inv ≫ (limit.π TK (op k) ≫ φ.app (op k)) :=
        congrArg (fun g => eK.inv ≫ g) hπ
      _ = (eK.inv ≫ limit.π TK (op k)) ≫ φ.app (op k) :=
        (Category.assoc eK.inv (limit.π TK (op k)) (φ.app (op k))).symm
  simpa only [rightDerivedFunctorPlusGradedToPage, rightDerivedFunctorPlusPageInfinity,
    rightDerivedFunctorPlusPageTowerStart, TK, TL, eK, eL, hcomponent] using hmap

end CategoryTheory.Functor
