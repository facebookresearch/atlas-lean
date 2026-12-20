/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.SpectralObject.NativePostnikovHeart
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Tactic

/-!
# Native Postnikov pages of the actual bounded-below right derived functor

The canonical t-structure on the native bounded-below derived category
gives the Postnikov spectral object of each original input. Apply the
actual right derived functor followed by degree-zero derived homology.
The native homology shift sequence keeps every original integer degree and
gives the native page-two recipe, without an input spectral sequence or
an agreement with a chosen resolution model.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits ComposableArrows
open CategoryTheory.Triangulated.TStructure

namespace CategoryTheory.Functor

universe uC vC wC uD vD wD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

/-- The actual derived functor followed by original degree-zero homology. -/
def nativeRightDerivedPostnikovHomologicalFunctor : DerivedCategory.Plus C ⥤ D :=
  F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D 0

instance nativeRightDerivedPostnikovHomologicalFunctor_isHomological :
    (nativeRightDerivedPostnikovHomologicalFunctor F).IsHomological := by
  dsimp only [nativeRightDerivedPostnikovHomologicalFunctor]
  infer_instance

/-- The native derived homology sequence composed with the actual derived
functor gives its canonical degree-indexed shift sequence. -/
def nativeRightDerivedPostnikovShiftSequence :
    (nativeRightDerivedPostnikovHomologicalFunctor F).ShiftSequence ℤ := by
  dsimp only [nativeRightDerivedPostnikovHomologicalFunctor]
  infer_instance

/-- The canonical native Postnikov spectral-object functor for the
actual right derived functor. -/
def nativeRightDerivedPostnikovSpectralObjectFunctor :
    DerivedCategory.Plus C ⥤ Abelian.SpectralObject D EInt := by
  let H := nativeRightDerivedPostnikovHomologicalFunctor F
  letI : H.ShiftSequence ℤ := nativeRightDerivedPostnikovShiftSequence F
  exact nativePostnikovSpectralObjectFunctor
    (DerivedCategory.Plus.TStructure.t (C := C)) H

/-- The spectral object belongs to the original native derived input. -/
abbrev nativeRightDerivedPostnikovSpectralObject (X : DerivedCategory.Plus C) :
    Abelian.SpectralObject D EInt :=
  (nativeRightDerivedPostnikovSpectralObjectFunctor F).obj X

/-- Every original interval retains degree-n homology of the actual
derived functor applied to its native two-sided truncation. -/
@[simp]
theorem nativeRightDerivedPostnikovSpectralObject_H_obj
    (X : DerivedCategory.Plus C) (n : ℤ) (S : ComposableArrows EInt 1) :
    ((nativeRightDerivedPostnikovSpectralObject F X).H n).obj S =
      (DerivedCategory.Plus.homologyFunctor D n).obj
        (F.rightDerivedFunctorPlus.obj
          (nativePostnikovInterval (DerivedCategory.Plus.TStructure.t (C := C))
            X (S.obj 0) (S.obj 1))) := rfl

/-- The native integer second-page spectral sequence is constructed from
that same original spectral object. -/
abbrev nativeRightDerivedPostnikovSpectralSequence (X : DerivedCategory.Plus C) :
    E₂CohomologicalSpectralSequence D :=
  (nativeRightDerivedPostnikovSpectralObject F X).E₂SpectralSequence

/-- The actual object map is the native spectral-object functor map. -/
abbrev nativeRightDerivedPostnikovSpectralObjectMap
    {X Y : DerivedCategory.Plus C} (f : X ⟶ Y) :
    nativeRightDerivedPostnikovSpectralObject F X ⟶
      nativeRightDerivedPostnikovSpectralObject F Y :=
  (nativeRightDerivedPostnikovSpectralObjectFunctor F).map f

/-- Fixed native pages are functorial in the original derived input. -/
def nativeRightDerivedPostnikovPageFunctor (r : ℤ) (hr : 2 ≤ r) :
    DerivedCategory.Plus C ⥤
      HomologicalComplex D (ComplexShape.up' (⟨r,1-r⟩ : ℤ × ℤ)) :=
  nativeRightDerivedPostnikovSpectralObjectFunctor F ⋙
    Abelian.SpectralObject.spectralObjectPageFunctor
      Abelian.SpectralObject.coreE₂Cohomological r hr

/-- The second page is degree-(p+q) homology of the actual derived functor
on the original adjacent Postnikov interval. -/
def nativeRightDerivedPostnikovPageTwoIntervalIso
    (X : DerivedCategory.Plus C) (p q : ℤ) :
    ((nativeRightDerivedPostnikovSpectralSequence F X).page 2).X (p,q) ≅
      (DerivedCategory.Plus.homologyFunctor D (p+q)).obj
        (F.rightDerivedFunctorPlus.obj
          (nativePostnikovInterval (DerivedCategory.Plus.TStructure.t (C := C))
            X q (q+1))) := by
  let H := nativeRightDerivedPostnikovHomologicalFunctor F
  letI : H.ShiftSequence ℤ := nativeRightDerivedPostnikovShiftSequence F
  exact nativePostnikovPageTwoIntervalIso
    (DerivedCategory.Plus.TStructure.t (C := C)) H X p q

unseal Abelian.SpectralObject.spectralSequence in
/-- The original page-two interval reader commutes with every morphism
of the native derived input. -/
@[reassoc]
theorem nativeRightDerivedPostnikovPageTwoIntervalIso_naturality
    {X Y : DerivedCategory.Plus C} (f : X ⟶ Y) (p q : ℤ) :
    ((nativeRightDerivedPostnikovPageFunctor F 2 (by omega)).map f).f (p,q) ≫
        (nativeRightDerivedPostnikovPageTwoIntervalIso F Y p q).hom =
      (nativeRightDerivedPostnikovPageTwoIntervalIso F X p q).hom ≫
        (DerivedCategory.Plus.homologyFunctor D (p+q)).map
          (F.rightDerivedFunctorPlus.map
            (((DerivedCategory.Plus.TStructure.t (C := C)).ω₁.obj
              (mk₁ (homOfLE (show (q : EInt) ≤ ((q+1 : ℤ) : EInt) by simp)))).map f)) := by
  let H := nativeRightDerivedPostnikovHomologicalFunctor F
  letI : H.ShiftSequence ℤ := nativeRightDerivedPostnikovShiftSequence F
  exact nativePostnikovPageTwoIntervalIso_naturality
    (DerivedCategory.Plus.TStructure.t (C := C)) H f p q

unseal Abelian.SpectralObject.spectralSequence in
/-- The actual page-two interval comparison is a natural isomorphism
of functors on the original bounded-below derived category. -/
def nativeRightDerivedPostnikovPageTwoIntervalNatIso (p q : ℤ) :
    nativeRightDerivedPostnikovPageFunctor F 2 (by omega) ⋙
        HomologicalComplex.eval D (ComplexShape.up' (⟨2,-1⟩ : ℤ × ℤ)) (p,q) ≅
      ((DerivedCategory.Plus.TStructure.t (C := C)).ω₁.obj
        (mk₁ (homOfLE (show (q : EInt) ≤ ((q+1 : ℤ) : EInt) by simp)))) ⋙
        F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D (p+q) :=
  NatIso.ofComponents (fun X => nativeRightDerivedPostnikovPageTwoIntervalIso F X p q)
    (fun f => nativeRightDerivedPostnikovPageTwoIntervalIso_naturality F f p q)

/-- The earned native heart interval computes the same second page in
degree-p coordinates, with its original shift. -/
def nativeRightDerivedPostnikovPageTwoHeartIso
    (X : DerivedCategory.Plus C) (p q : ℤ) :
    ((nativeRightDerivedPostnikovSpectralSequence F X).page 2).X (p,q) ≅
      (DerivedCategory.Plus.homologyFunctor D p).obj
        (F.rightDerivedFunctorPlus.obj
          (nativePostnikovHeartPiece (DerivedCategory.Plus.TStructure.t (C := C))
            X q).obj) := by
  let H := nativeRightDerivedPostnikovHomologicalFunctor F
  letI : H.ShiftSequence ℤ := nativeRightDerivedPostnikovShiftSequence F
  exact nativePostnikovPageTwoHeartIso
    (DerivedCategory.Plus.TStructure.t (C := C)) H X p q

/-- The native full interval retains degree-n homology of the actual
derived functor on the original input. -/
def nativeRightDerivedPostnikovFullIntervalIso
    (X : DerivedCategory.Plus C) (n : ℤ) :
    ((nativeRightDerivedPostnikovSpectralObject F X).H n).obj
        (mk₁ (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le))) ≅
      (DerivedCategory.Plus.homologyFunctor D n).obj
        (F.rightDerivedFunctorPlus.obj X) := by
  let H := nativeRightDerivedPostnikovHomologicalFunctor F
  letI : H.ShiftSequence ℤ := nativeRightDerivedPostnikovShiftSequence F
  exact nativePostnikovFullIntervalIso
    (DerivedCategory.Plus.TStructure.t (C := C)) H X n

end CategoryTheory.Functor
