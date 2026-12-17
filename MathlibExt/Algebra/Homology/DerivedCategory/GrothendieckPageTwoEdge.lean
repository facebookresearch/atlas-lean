/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.OriginalGrothendieckEdge
import Mathlib.Tactic

/-!
# The native page-two bottom-row edge

For a nonnegative bounded-below object, the map from its page-two bottom row to
total hyperderived homology is induced by the original truncation interval.
Under the ordinary bottom-row comparison it is the truncation edge map.
The mapped-resolution computation gives its characteristic in `Rⁿ(F ⋙ G) X`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

namespace CategoryTheory.Functor

variable {D E : Type*} [Category* D] [Category* E] [Abelian D] [Abelian E]
variable [HasDerivedCategory D] [HasDerivedCategory E] [EnoughInjectives D]
variable (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G]

local notation "f₀" => (homOfLE (show (⊥ : EInt) ≤ ((1 : ℤ) : EInt) from bot_le))
local notation "g₀" => (homOfLE (show ((1 : ℤ) : EInt) ≤ ⊤ from le_top))
local notation "fg₀" => (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le))
local notation "hfg₀" => (Subsingleton.elim (f₀ ≫ g₀) fg₀)

/-- The nonnegative bottom interval identifies with the degree-zero cohomology slice. -/
def grothendieckBottomToSliceIso (A : DerivedCategory.Plus D) [A.IsGE 0] (n : ℕ) :
    ((grothendieckSpectralObject G A).H (n : ℤ)).obj (mk₁ f₀) ≅
      (DerivedCategory.Plus.homologyFunctor E (n : ℤ)).obj
        (G.rightDerivedFunctorPlus.obj
          ((DerivedCategory.Plus.cohomologySliceFunctor 0).obj A)) := by
  let t := DerivedCategory.Plus.TStructure.t (C := D)
  haveI : t.IsGE ((t.truncLT 1).obj A) 0 := inferInstance
  let e := asIso ((t.truncGEπ 0).app ((t.truncLT 1).obj A))
  exact grothendieckSpectralObjectIntervalIso G A n ⊥ 1 bot_le ≪≫
    (DerivedCategory.Plus.homologyFunctor E (n : ℤ)).mapIso
      (G.rightDerivedFunctorPlus.mapIso e)

/-- The actual page-two bottom row computes `RⁿG(H⁰ A)`. -/
def grothendieckPageTwoRowZeroIso (A : DerivedCategory.Plus D) (n : ℕ) :
    ((grothendieckSpectralSequence G A).page 2).X ((n : ℤ), 0) ≅
      (G.rightDerived n).obj ((DerivedCategory.Plus.homologyFunctor D 0).obj A) := by
  refine grothendieckSpectralSequenceE₂IntervalIso G A n 0 ≪≫ ?_
  simpa only [add_zero] using grothendieckIntervalRightDerivedIso G A n 0

/-- The page-two edge is the original interval inclusion after the bottom-slice chart. -/
def grothendieckPageTwoEdge (A : DerivedCategory.Plus D) [A.IsGE 0] (n : ℕ) :
    ((grothendieckSpectralSequence G A).page 2).X ((n : ℤ), 0) ⟶
      (DerivedCategory.Plus.homologyFunctor E (n : ℤ)).obj
        (G.rightDerivedFunctorPlus.obj A) :=
  (grothendieckSpectralSequenceE₂IntervalIso G A n 0).hom ≫
    (grothendieckBottomToSliceIso G A n).inv ≫
    ((grothendieckSpectralObject G A).H (n : ℤ)).map
      (twoδ₂Toδ₁ f₀ g₀ fg₀ hfg₀) ≫
    (grothendieckSpectralObjectIntervalIso G A n ⊥ ⊤ bot_le).hom

/-- The ordinary bottom-row chart carries the native page-two edge to the edge sequence. -/
@[reassoc]
theorem grothendieckPageTwoEdge_characteristic
    (A : DerivedCategory.Plus D) [A.IsGE 0] (n : ℕ) :
    (grothendieckPageTwoRowZeroIso G A n).hom ≫ grothendieckEdge G A n =
      grothendieckPageTwoEdge G A n := by
  simp only [grothendieckPageTwoRowZeroIso, grothendieckEdge,
    grothendieckRowZeroIntervalIso, grothendieckBottomToSliceIso,
    grothendieckPageTwoEdge, Iso.trans_hom, Iso.trans_inv, Category.assoc,
    Iso.hom_inv_id_assoc]

end CategoryTheory.Functor

namespace CategoryTheory.InjectiveResolution

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable [Abelian C] [Abelian D] [Abelian E] [HasInjectiveResolutions C]
variable [HasDerivedCategory D] [HasDerivedCategory E] [EnoughInjectives D]
variable (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G]

/-- The native page-two edge read in the original ordinary derived composite. -/
def originalGrothendieckPageTwoEdge
    (hA : ∀ (Y : C) [Injective Y] (p : ℕ),
      IsZero ((G.rightDerived (p + 1)).obj (F.obj Y)))
    {X : C} (I : InjectiveResolution X) (n : ℕ) :
    ((originalGrothendieckSpectralSequence F G I).page 2).X ((n : ℤ), 0) ⟶
      ((F ⋙ G).rightDerived n).obj X :=
  G.grothendieckPageTwoEdge
      ((DerivedCategory.Plus.Q (C := D)).obj (mappedCochainPlus F I)) n ≫
    (originalHyperderivedCompositeIso F G hA I n).hom

/-- The original page-two comparison agrees with the first map of the edge sequence. -/
theorem originalGrothendieckPageTwoEdge_characteristic
    (hA : ∀ (Y : C) [Injective Y] (p : ℕ),
      IsZero ((G.rightDerived (p + 1)).obj (F.obj Y)))
    {X : C} (I : InjectiveResolution X) (n : ℕ) :
    (originalGrothendieckE₂Iso F G I n 0).hom ≫
        (originalGrothendieckEdgeSequence F G hA I n).map' 0 1 =
      originalGrothendieckPageTwoEdge F G hA I n := by
  simpa [originalGrothendieckE₂Iso, originalGrothendieckEdgeSequence,
    originalGrothendieckPageTwoEdge, Functor.grothendieckPageTwoRowZeroIso,
    Category.assoc] using G.grothendieckPageTwoEdge_characteristic_assoc
      ((DerivedCategory.Plus.Q (C := D)).obj (mappedCochainPlus F I)) n
      (originalHyperderivedCompositeIso F G hA I n).hom

end CategoryTheory.InjectiveResolution
