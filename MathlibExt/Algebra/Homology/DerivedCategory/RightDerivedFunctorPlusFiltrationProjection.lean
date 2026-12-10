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

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusConvergence
public import MathlibExt.Algebra.Homology.SpectralSequence.InversePageProjection

/-!
# Earlier-page projections of the actual right-derived filtration

The inverse graded comparison of the bounded-below truncation sequence gives
the stable page followed by its actual transition to an earlier tower page.
The tower, limit, and graded filtration belong to the same spectral object.
-/

@[expose] public noncomputable section

namespace CategoryTheory.Functor

open Limits Opposite

universe u₁ u₂ v₁ v₂ w₁ w₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Abelian C] [Abelian D] [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D]
  [EnoughInjectives C] (F : C ⥤ D) [F.Additive]

/-- The actual inverse graded coordinate followed by an earlier infinity projection. -/
@[reassoc]
theorem rightDerivedFunctorPlusPageInfinityGradedIso_inv_π
    (K : DerivedCategory.Plus C) (b : ℤ) [K.IsGE b] (p q : ℤ)
    (k : ℕ) (hk : k ≤ rightDerivedFunctorPlusPageTowerStableOffset b p q) :
    let a := rightDerivedFunctorPlusPageTowerStart p
    let N := rightDerivedFunctorPlusPageTowerStableOffset b p q
    letI := F.rightDerivedFunctorPlusPageTower_hasLimit K b p q
    (F.rightDerivedFunctorPlusPageInfinityGradedIso K b p q).inv ≫
        limit.π (F.rightDerivedFunctorPlusPageTower K p q) (op k) =
      (F.rightDerivedFunctorPlusPageGradedIso K b (a + N) (by
        have ha : 2 ≤ a := le_max_left _ _
        omega) p q (by
          dsimp [a, N, rightDerivedFunctorPlusPageTowerStableOffset]
          omega) (by
            have hp : p + 1 ≤ a := le_max_right _ _
            omega)).inv ≫
        (F.rightDerivedFunctorPlusPageTower K p q).map (homOfLE hk).op := by
  let a := rightDerivedFunctorPlusPageTowerStart p
  let N := rightDerivedFunctorPlusPageTowerStableOffset b p q
  have ha : 2 ≤ a := le_max_left _ _
  have hp : p + 1 ≤ a := le_max_right _ _
  have hbound : q - b + 2 ≤ a + N := by
    dsimp [a, N, rightDerivedFunctorPlusPageTowerStableOffset]
    omega
  letI := F.rightDerivedFunctorPlusPageTower_hasLimit K b p q
  let S := F.rightDerivedFunctorPlusSpectralSequence K
  let T := S.inversePageTower a ha (p, q)
    (F.rightDerivedFunctorPlusPageTower_incoming K p q)
  letI : HasLimit T := by
    simpa only [T, S, a, rightDerivedFunctorPlusPageTower] using
      F.rightDerivedFunctorPlusPageTower_hasLimit K b p q
  let eN : limit T ≅ (S.page (a + N) (by omega)).X (p, q) :=
    S.inversePageInfinityIsoAt a ha (p, q)
    (F.rightDerivedFunctorPlusPageTower_incoming K p q) N
    (fun j hj => F.rightDerivedFunctorPlusPageTower_outgoing K b p q j hj)
  let eG : (S.page (a + N) (by omega)).X (p, q) ≅
      F.rightDerivedFunctorPlusGraded K (p + q) p :=
    F.rightDerivedFunctorPlusPageGradedIso K b (a + N) (by omega) p q (by omega) (by omega)
  have hN : eN.inv ≫ limit.π T (op k) = T.map (homOfLE hk).op := by
    simpa only [eN, T] using
      S.inversePageInfinityIsoAt_inv_π a ha (p, q)
        (F.rightDerivedFunctorPlusPageTower_incoming K p q) N
        (fun j hj => F.rightDerivedFunctorPlusPageTower_outgoing K b p q j hj) k hk
  have hπ : (eN ≪≫ eG).inv ≫ limit.π T (op k) = eG.inv ≫ T.map (homOfLE hk).op := by
    calc
      (eN ≪≫ eG).inv ≫ limit.π T (op k) =
          eG.inv ≫ (eN.inv ≫ limit.π T (op k)) := by
            simpa only [Iso.trans_inv] using Category.assoc eG.inv eN.inv (limit.π T (op k))
      _ = eG.inv ≫ T.map (homOfLE hk).op := congrArg (fun f => eG.inv ≫ f) hN
  simpa only [rightDerivedFunctorPlusPageInfinityGradedIso, rightDerivedFunctorPlusPageInfinity,
    rightDerivedFunctorPlusPageTower, CategoryTheory.SpectralSequence.inversePageInfinity,
    T, S, eN, eG, a, N] using hπ

end CategoryTheory.Functor
