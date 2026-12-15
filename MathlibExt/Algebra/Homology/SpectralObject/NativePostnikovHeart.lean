/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.SpectralObject.NativePostnikov
public import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
public import Mathlib.CategoryTheory.Shift.ShiftSequence
import Mathlib.Tactic

/-!
# The heart piece of a native Postnikov interval

The interval `[q,q+1)` lies in both halves of the t-structure in degree q.
Shifting it by q therefore gives an actual object of the native heart.
The shift equivalence identifies the original interval with this heart
object shifted by -q. Applying the homological shift sequence computes the
second page in the heart coordinates and preserves the original interval map.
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

/-- The original adjacent Postnikov interval is bounded above in degree q. -/
theorem nativePostnikovInterval_isLE (X : C) (q : ℤ) :
    t.IsLE (nativePostnikovInterval t X q (q+1)) q := by
  letI : t.IsLE ((t.eTruncLT.obj ((q+1 : ℤ) : EInt)).obj X) q :=
    t.isLE_eTruncLT_obj_obj q ((q+1 : ℤ) : EInt) le_rfl X
  dsimp only [nativePostnikovInterval]
  infer_instance

/-- The original adjacent Postnikov interval is bounded below in degree q. -/
theorem nativePostnikovInterval_isGE (X : C) (q : ℤ) :
    t.IsGE (nativePostnikovInterval t X q (q+1)) q :=
  t.isGE_eTruncGE_obj_obj q (q : EInt) le_rfl
    ((t.eTruncLT.obj ((q+1 : ℤ) : EInt)).obj X)

/-- The shifted original adjacent interval is an actual native heart object. -/
def nativePostnikovHeartPiece (X : C) (q : ℤ) : t.heart.FullSubcategory := by
  letI := nativePostnikovInterval_isLE t X q
  letI := nativePostnikovInterval_isGE t X q
  refine ⟨(nativePostnikovInterval t X q (q+1))⟦q⟧, ?_⟩
  rw [t.mem_heart_iff]
  exact ⟨t.isLE_shift _ q q 0 (by omega), t.isGE_shift _ q q 0 (by omega)⟩

/-- Heart pieces form the native lift of the adjacent-interval functor
followed by its original shift. -/
def nativePostnikovHeartPieceFunctor (q : ℤ) : C ⥤ t.heart.FullSubcategory :=
  t.heart.lift
    ((t.ω₁.obj (mk₁ (homOfLE (show (q : EInt) ≤ ((q+1 : ℤ) : EInt) by simp)))) ⋙
      shiftFunctor C q)
    (fun X => (nativePostnikovHeartPiece t X q).property)

/-- The lifted heart functor has the original shifted interval as its object. -/
@[simp]
theorem nativePostnikovHeartPieceFunctor_obj (X : C) (q : ℤ) :
    (nativePostnikovHeartPieceFunctor t q).obj X = nativePostnikovHeartPiece t X q := rfl

/-- The shift equivalence recovers the original interval from its actual
native heart object. -/
def nativePostnikovIntervalHeartIso (X : C) (q : ℤ) :
    nativePostnikovInterval t X q (q+1) ≅
      (nativePostnikovHeartPiece t X q).obj⟦-q⟧ :=
  (shiftEquiv C q).unitIso.app (nativePostnikovInterval t X q (q+1))

/-- The heart comparison preserves the original adjacent interval map. -/
@[reassoc]
theorem nativePostnikovIntervalHeartIso_naturality
    {X Y : C} (f : X ⟶ Y) (q : ℤ) :
    (t.ω₁.obj (mk₁ (homOfLE (show (q : EInt) ≤ ((q+1 : ℤ) : EInt) by simp)))).map f ≫
        (nativePostnikovIntervalHeartIso t Y q).hom =
      (nativePostnikovIntervalHeartIso t X q).hom ≫
        ((t.heart.ι).map ((nativePostnikovHeartPieceFunctor t q).map f))⟦-q⟧' := by
  exact (shiftEquiv C q).unitIso.hom.naturality
    ((t.ω₁.obj (mk₁ (homOfLE (show (q : EInt) ≤ ((q+1 : ℤ) : EInt) by simp)))).map f)

variable {A : Type uA} [Category.{vA} A] [Abelian A]
  (H : C ⥤ A) [H.IsHomological] [H.ShiftSequence ℤ]

/-- The actual second page is the homological shift-p image of the
original native heart piece in degree q. -/
def nativePostnikovPageTwoHeartIso (X : C) (p q : ℤ) :
    ((nativePostnikovSpectralSequence t H X).page 2).X (p,q) ≅
      (H.shift p).obj (nativePostnikovHeartPiece t X q).obj :=
  nativePostnikovPageTwoIntervalIso t H X p q ≪≫
    (H.shift (p+q)).mapIso (nativePostnikovIntervalHeartIso t X q) ≪≫
    (H.shiftIso (-q) (p+q) p (by omega)).app (nativePostnikovHeartPiece t X q).obj

/-- The heart-coordinate reader is the original interval reader followed
by homological transport along the native shift-equivalence unit. -/
@[simp]
theorem nativePostnikovPageTwoHeartIso_hom (X : C) (p q : ℤ) :
    (nativePostnikovPageTwoHeartIso t H X p q).hom =
      (nativePostnikovPageTwoIntervalIso t H X p q).hom ≫
        (H.shift (p+q)).map (nativePostnikovIntervalHeartIso t X q).hom ≫
        (H.shiftIso (-q) (p+q) p (by omega)).hom.app
          (nativePostnikovHeartPiece t X q).obj := rfl

end CategoryTheory.Triangulated.TStructure
