/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.SpectralObject.NativePostnikov
import Mathlib.Tactic

/-!
# The native second differential of a Postnikov spectral object

The first differential of the native cohomological recipe is `d₂`.
In the original interval coordinates it is the homology-sequence connecting
map of the native Postnikov triangle for three consecutive endpoints.
The source interval is `[q,q+1)` and the target is `[q-1,q)`.

The target reader keeps the original total degree `p+q+1` explicitly,
so the formula records the exact native triangle and its shift sign.
Its square-zero law follows from the native page complex.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits ComposableArrows

namespace CategoryTheory.Triangulated.TStructure

universe u v uA vA

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [IsTriangulated C] (t : TStructure C)
  {A : Type uA} [Category.{vA} A] [Abelian A]
  (H : C ⥤ A) [H.IsHomological] [H.ShiftSequence ℤ]

/-- The target of the original second differential in consecutive
interval coordinates and the original total degree plus one. -/
def nativePostnikovPageTwoTargetIntervalIso (X : C) (p q : ℤ) :
    ((nativePostnikovSpectralSequence t H X).page 2).X (p+2,q-1) ≅
      (H.shift (p+q+1)).obj (nativePostnikovInterval t X (q-1) q) :=
  (nativePostnikovSpectralObject t H X).spectralSequenceFirstPageXIso
    Abelian.SpectralObject.coreE₂Cohomological (p+2,q-1)
    ((q-1 : ℤ) : EInt) (q : EInt) rfl (by dsimp; congr 1 <;> omega)
    (p+q+1) (by dsimp; omega)

/-- The native second differential is the connecting map of the
original Postnikov triangle, between the two original interval readers. -/
theorem nativePostnikovPageTwo_d_eq (X : C) (p q : ℤ) :
    ((nativePostnikovSpectralSequence t H X).page 2).d (p,q) (p+2,q-1) =
      (nativePostnikovPageTwoIntervalIso t H X p q).hom ≫
        H.homologySequenceδ
          ((t.spectralObject X).triangle
            (homOfLE (show ((q-1 : ℤ) : EInt) ≤ (q : EInt) by simp))
            (homOfLE (show (q : EInt) ≤ ((q+1 : ℤ) : EInt) by simp)))
          (p+q) (p+q+1) rfl ≫
        (nativePostnikovPageTwoTargetIntervalIso t H X p q).inv := by
  exact (nativePostnikovSpectralObject t H X).spectralSequence_first_page_d_eq
    Abelian.SpectralObject.coreE₂Cohomological (p,q) (p+2,q-1) rfl
    ((q-1 : ℤ) : EInt) (q : EInt) ((q+1 : ℤ) : EInt) rfl rfl rfl
    (p+q) (p+q+1) rfl rfl

/-- Conjugating the actual second differential by its original interval
readers recovers precisely the native connecting map. -/
@[reassoc]
theorem nativePostnikovPageTwo_interval_d (X : C) (p q : ℤ) :
    (nativePostnikovPageTwoIntervalIso t H X p q).inv ≫
        ((nativePostnikovSpectralSequence t H X).page 2).d (p,q) (p+2,q-1) ≫
        (nativePostnikovPageTwoTargetIntervalIso t H X p q).hom =
      H.homologySequenceδ
        ((t.spectralObject X).triangle
          (homOfLE (show ((q-1 : ℤ) : EInt) ≤ (q : EInt) by simp))
          (homOfLE (show (q : EInt) ≤ ((q+1 : ℤ) : EInt) by simp)))
        (p+q) (p+q+1) rfl := by
  rw [nativePostnikovPageTwo_d_eq]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- The original second-page differential squares to zero in its native
integer coordinates. -/
theorem nativePostnikovPageTwo_d_squared (X : C) (p q : ℤ) :
    ((nativePostnikovSpectralSequence t H X).page 2).d (p,q) (p+2,q-1) ≫
      ((nativePostnikovSpectralSequence t H X).page 2).d (p+2,q-1) (p+4,q-2) = 0 :=
  ((nativePostnikovSpectralSequence t H X).page 2).d_comp_d _ _ _

unseal Abelian.SpectralObject.spectralSequence in
/-- Every original input morphism commutes with this actual second
differential, through the existing native page functor. -/
@[reassoc]
theorem nativePostnikovPageTwo_d_naturality
    {X Y : C} (f : X ⟶ Y) (p q : ℤ) :
    ((nativePostnikovPageFunctor t H 2 (by omega)).map f).f (p,q) ≫
        ((nativePostnikovSpectralSequence t H Y).page 2).d (p,q) (p+2,q-1) =
      ((nativePostnikovSpectralSequence t H X).page 2).d (p,q) (p+2,q-1) ≫
        ((nativePostnikovPageFunctor t H 2 (by omega)).map f).f (p+2,q-1) :=
  ((nativePostnikovPageFunctor t H 2 (by omega)).map f).comm _ _

end CategoryTheory.Triangulated.TStructure
