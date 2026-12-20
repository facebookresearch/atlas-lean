/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import Mathlib.CategoryTheory.Triangulated.TStructure.SpectralObject
public import Mathlib.Algebra.Homology.SpectralObject.FirstPage
public import MathlibExt.Algebra.Homology.SpectralObjectPageMapNaturality
import Mathlib.Tactic

/-!
# Native Postnikov spectral objects and their integer pages

The native t-structure spectral object is mapped through a homological
functor. Its interval objects are the images of the original two-sided
truncations. The native cohomological recipe starts at page two and keeps
the integer coordinates `(p,q)` and differential shape `(r,1-r)`.

Object maps use the native spectral-object functor, and fixed-page maps use
the existing spectral-object page functor. The first-page comparison reads
the actual interval `[q,q+1)`; the connecting maps remain those of its native
distinguished triangles.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits ComposableArrows

namespace CategoryTheory.Triangulated.TStructure

universe u v uA vA

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [IsTriangulated C]
  (t : TStructure C)
  {A : Type uA} [Category.{vA} A] [Abelian A]
  (H : C ⥤ A) [H.IsHomological] [H.ShiftSequence ℤ]

/-- The original two-sided t-truncation belonging to an interval. -/
abbrev nativePostnikovInterval (X : C) (a b : EInt) : C :=
  (t.eTruncGE.obj a).obj ((t.eTruncLT.obj b).obj X)

/-- The native Postnikov spectral object mapped through the given
homological functor. -/
def nativePostnikovSpectralObject (X : C) : Abelian.SpectralObject A EInt :=
  (t.spectralObject X).mapHomologicalFunctor H

/-- Native Postnikov objects and all original interval maps form a functor. -/
def nativePostnikovSpectralObjectFunctor : C ⥤ Abelian.SpectralObject A EInt :=
  t.spectralObjectFunctor ⋙
    Triangulated.SpectralObject.mapHomologicalFunctorFunctor H EInt

/-- The functor uses the original native spectral object on objects. -/
@[simp]
theorem nativePostnikovSpectralObjectFunctor_obj (X : C) :
    (nativePostnikovSpectralObjectFunctor t H).obj X =
      nativePostnikovSpectralObject t H X := rfl

/-- Interval cohomology is evaluated on the actual two-sided truncation. -/
@[simp]
theorem nativePostnikovSpectralObject_H_obj
    (X : C) (n : ℤ) (S : ComposableArrows EInt 1) :
    ((nativePostnikovSpectralObject t H X).H n).obj S =
      (H.shift n).obj (nativePostnikovInterval t X (S.obj 0) (S.obj 1)) := rfl

/-- An original object morphism acts through the native interval functor. -/
@[simp]
theorem nativePostnikovSpectralObjectFunctor_map_hom_app
    {X Y : C} (f : X ⟶ Y) (n : ℤ) (S : ComposableArrows EInt 1) :
    (((nativePostnikovSpectralObjectFunctor t H).map f).hom n).app S =
      (H.shift n).map ((t.ω₁.obj S).map f) := rfl

/-- The connecting map is the homology-sequence map of the original
native Postnikov triangle. -/
@[simp]
theorem nativePostnikovSpectralObject_δ
    (X : C) {a b c : EInt} (f : a ⟶ b) (g : b ⟶ c)
    (n n' : ℤ) (hn : n + 1 = n') :
    (nativePostnikovSpectralObject t H X).δ f g n n' hn =
      H.homologySequenceδ ((t.spectralObject X).triangle f g) n n' hn := rfl

/-- The native full-integer cohomological spectral sequence of the
original Postnikov spectral object. -/
abbrev nativePostnikovSpectralSequence (X : C) :
    E₂CohomologicalSpectralSequence A :=
  (nativePostnikovSpectralObject t H X).E₂SpectralSequence

/-- At each fixed page the original object maps form the existing page
functor, with no page morphism supplied as input. -/
def nativePostnikovPageFunctor (r : ℤ) (hr : 2 ≤ r) :
    C ⥤ HomologicalComplex A (ComplexShape.up' (⟨r, 1-r⟩ : ℤ × ℤ)) :=
  nativePostnikovSpectralObjectFunctor t H ⋙
    Abelian.SpectralObject.spectralObjectPageFunctor
      Abelian.SpectralObject.coreE₂Cohomological r hr

/-- The fixed-page functor has the original native page on objects. -/
unseal Abelian.SpectralObject.spectralSequence in
@[simp]
theorem nativePostnikovPageFunctor_obj (X : C) (r : ℤ) (hr : 2 ≤ r) :
    (nativePostnikovPageFunctor t H r hr).obj X =
      (nativePostnikovSpectralSequence t H X).page r hr := rfl

/-- Page two reads the original single t-interval `[q,q+1)`. -/
def nativePostnikovPageTwoIntervalIso (X : C) (p q : ℤ) :
    ((nativePostnikovSpectralSequence t H X).page 2).X (p,q) ≅
      (H.shift (p+q)).obj (nativePostnikovInterval t X q (q+1)) :=
  (nativePostnikovSpectralObject t H X).spectralSequenceFirstPageXIso
    Abelian.SpectralObject.coreE₂Cohomological (p,q)
    (q : EInt) ((q+1 : ℤ) : EInt) rfl rfl (p+q) rfl

unseal Abelian.SpectralObject.spectralSequence in
/-- The actual page-two interval reader commutes with original object maps. -/
@[reassoc]
theorem nativePostnikovPageTwoIntervalIso_naturality
    {X Y : C} (f : X ⟶ Y) (p q : ℤ) :
    ((nativePostnikovPageFunctor t H 2 (by omega)).map f).f (p,q) ≫
        (nativePostnikovPageTwoIntervalIso t H Y p q).hom =
      (nativePostnikovPageTwoIntervalIso t H X p q).hom ≫
        (H.shift (p+q)).map
          ((t.ω₁.obj (mk₁ (homOfLE
            (show (q : EInt) ≤ ((q+1 : ℤ) : EInt) by simp)))).map f) := by
  let φ := (nativePostnikovSpectralObjectFunctor t H).map f
  exact Abelian.SpectralObject.pageMapComponent_spectralSequenceFirstPageXIso_hom
    φ Abelian.SpectralObject.coreE₂Cohomological (p,q)
    (q : EInt) ((q+1 : ℤ) : EInt) rfl rfl
    (p+q-1) (p+q) (p+q+1) rfl (by omega) rfl

/-- The full interval remains the original object under the homological
functor, including the original shift degree. -/
def nativePostnikovFullIntervalIso (X : C) (n : ℤ) :
    ((nativePostnikovSpectralObject t H X).H n).obj
        (mk₁ (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le))) ≅
      (H.shift n).obj X := Iso.refl _

/-- An interval whose upper end lies below the original lower support is
zero. The vanishing comes from the native truncation of the original object. -/
theorem nativePostnikovInterval_isZero_of_lower
    (X : C) (a : ℤ) [t.IsGE X a] (l u : EInt) (hu : u ≤ (a : EInt)) :
    IsZero (nativePostnikovInterval t X l u) :=
  (t.eTruncGE.obj l).map_isZero (t.isZero_eTruncLT_obj_obj X a u hu)

/-- An interval whose lower end lies above the original upper support is
zero. Both native truncations retain that support. -/
theorem nativePostnikovInterval_isZero_of_upper
    (X : C) (b : ℤ) [t.IsLE X b] (l u : EInt) (hl : (b : EInt) < l) :
    IsZero (nativePostnikovInterval t X l u) :=
  t.isZero_eTruncGE_obj_obj ((t.eTruncLT.obj u).obj X) b l hl

/-- Homological interval objects vanish under the actual lower-support
condition on the original object. -/
theorem nativePostnikov_H_interval_isZero_of_lower
    (X : C) (a : ℤ) [t.IsGE X a] (l u : EInt) (hlu : l ≤ u)
    (hu : u ≤ (a : EInt)) (n : ℤ) :
    IsZero (((nativePostnikovSpectralObject t H X).H n).obj
      (mk₁ (homOfLE hlu))) := by
  exact (H.shift n).map_isZero (nativePostnikovInterval_isZero_of_lower t X a l u hu)

end CategoryTheory.Triangulated.TStructure
