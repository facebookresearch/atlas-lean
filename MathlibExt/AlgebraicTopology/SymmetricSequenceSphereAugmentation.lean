/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.AlgebraicTopology.SpectraSource.AlgebraicTopology.Spectra.Free

/-!
# The augmentation of the sphere symmetric sequence

The Day convolution unit `𝟙_ SymmetricSequence` is `S⁰` in level zero, through the isomorphism
`DayFunctor.ν` (`DayFunctor.isIso_ν`), and an initial object, the point, in every positive level
(`SymmetricSequence.isInitialUnitObj`). The sphere `S = smashPow S¹` has the unit `ε : S⁰ ≅ S^0`
of the monoidal functor `smashPowFunctor`, and the sphere monoid unit restricts along `ν` to `ε`
(`DayFunctor.ν_comp_one_natTrans_app`). The augmentation `S ⟶ 𝟙_` is `inv ε ≫ ν` in level zero
and the unique map to the point in positive levels (`SymmetricSequence.sphereAugmentation`). It is
a section-retraction pair with the sphere monoid unit (`SymmetricSequence.one_sphereAugmentation`).
-/
@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.SpectraSource

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory
open scoped DayFunctor Simplicial

namespace PointedSSet

/-- Every simplex of an initial pointed simplicial set is the basepoint. -/
theorem eq_point_of_isInitial {Y : PointedSSet.{0}} (hY : IsInitial Y) {n : SimplexCategoryᵒᵖ}
    (y : Y.right.obj n) : y = Y.point n := by
  let e := hY.uniqueUpToIso (Under.mkIdInitial (X := (Δ[0] : SSet.{0})))
  have hinv : e.inv.right = Y.hom := by simpa using Under.w e.inv
  have h1 : e.inv.right.app n (e.hom.right.app n y) = y :=
    congrArg (fun f : Y ⟶ Y => f.right.app n y) e.hom_inv_id
  rw [← h1, hinv, hom_app]

/-- The based map through the basepoint. -/
def toPoint (A Z : PointedSSet.{0}) : A ⟶ Z :=
  Under.homMk (SSet.stdSimplex.isTerminalObj₀.from A.right ≫ Z.hom)
    (by rw [← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext (A.hom ≫ _) (𝟙 _),
      Category.id_comp])

/-- An initial pointed simplicial set is terminal: it is the point. -/
def isTerminalOfIsInitial {Y : PointedSSet.{0}} (hY : IsInitial Y) : IsTerminal Y :=
  IsTerminal.ofUniqueHom (fun A => toPoint A Y) fun A f => by
    ext n a
    exact (eq_point_of_isInitial hY _).trans (eq_point_of_isInitial hY _).symm

end PointedSSet

namespace SymmetricSequence

/-- Level `k` of the augmentation, by cases on the length. -/
def sphereAugmentationApp :
    ∀ k : ℕ, sphere.functor.obj (FiniteBijection.mk k) ⟶
      (𝟙_ SymmetricSequence.{0}).functor.obj (FiniteBijection.mk k)
  | 0 => inv (Functor.LaxMonoidal.ε sphere.functor) ≫ DayFunctor.ν FiniteBijection PointedSSet.{0}
  | k + 1 => (PointedSSet.isTerminalOfIsInitial (isInitialUnitObj k)).from _

/-- **The augmentation** `S ⟶ 𝟙_` of the sphere symmetric sequence: `S^0 ≅ S⁰` in level zero,
the map to the point in positive levels. -/
def sphereAugmentation : sphere ⟶ 𝟙_ SymmetricSequence.{0} :=
  .mk
    { app d := sphereAugmentationApp d.len
      naturality d d' f := by
        obtain rfl := FiniteBijection.eq_of_hom f
        rcases d with ⟨_ | k⟩
        · obtain rfl : f = 𝟙 _ :=
            Subsingleton.elim (α := 𝟙_ FiniteBijection ⟶ 𝟙_ FiniteBijection) _ _
          simp
        · exact (PointedSSet.isTerminalOfIsInitial (isInitialUnitObj k)).hom_ext _ _ }

/-- The augmentation retracts the unit of the sphere monoid. -/
theorem one_sphereAugmentation :
    (MonObj.one : 𝟙_ SymmetricSequence.{0} ⟶ sphere) ≫ sphereAugmentation = 𝟙 _ := by
  apply DayFunctor.unit_hom_ext
  simp only [DayFunctor.comp_natTrans, NatTrans.comp_app, DayFunctor.id_natTrans, NatTrans.id_app]
  rw [DayFunctor.ν_comp_one_natTrans_app_assoc]
  change Functor.LaxMonoidal.ε sphere.functor ≫
      (inv (Functor.LaxMonoidal.ε sphere.functor) ≫ DayFunctor.ν _ _) = _
  simp

end SymmetricSequence

end MathlibExt.SpectraSource
