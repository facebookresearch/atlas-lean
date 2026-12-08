/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleFinitePowerFunctor

public noncomputable section

open CategoryTheory Limits

namespace CategoryTheory.ModuleObjCat.FinitePower

universe u v

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [RingObj R]

/-- The chosen finite-power functor of positive rank is faithful: precompose a power map
with the diagonal lift and postcompose with any one of the original coordinate projections
to recover the original module map. -/
theorem powerFunctor_faithful (Z : ModuleObjCat R) (hZ : IsTerminal Z.X) {n : ℕ} (hn : 0 < n) :
    (powerFunctor Z hZ n).Faithful where
  map_injective {M N} {f g} h := by
    let i : Fin n := ⟨0, hn⟩
    let diagonal : M ⟶ power M Z n := moduleLift M Z hZ n (fun _ ↦ 𝟙 M)
    have section_projection : diagonal ≫ projection M Z n i = 𝟙 M := by
      apply ModuleObjCat.hom_ext
      change diagonal.hom ≫ (projection M Z n i).hom = (𝟙 M : M ⟶ M).hom
      dsimp only [diagonal]
      rw [moduleLift_hom, carrierLift_projection]
    have recover (k : M ⟶ N) :
        diagonal ≫ (powerFunctor Z hZ n).map k ≫ projection N Z n i = k :=
      (congrArg (fun p : power M Z n ⟶ N ↦ diagonal ≫ p)
        (powerFunctor_map_projection Z hZ n k i)).trans (by
          rw [← Category.assoc, section_projection, Category.id_comp])
    exact (recover f).symm.trans ((congrArg
      (fun k : power M Z n ⟶ power N Z n ↦ diagonal ≫ k ≫ projection N Z n i) h).trans
      (recover g))

end CategoryTheory.ModuleObjCat.FinitePower
