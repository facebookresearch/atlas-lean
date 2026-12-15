/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.SpectralObject.NativePostnikovCoefficient
public import MathlibExt.Algebra.Homology.SpectralObject.NativePostnikovHeart
import Mathlib.Tactic

/-!
# Coefficient naturality in the original Postnikov heart coordinates

The heart reader keeps the original adjacent interval shifted by `q`,
and recovers that interval by the original shift `-q`. Native coefficient
shift compatibility makes its page-two square commute. Thus the heart
coordinate map is the homological image of the original coefficient map,
with no independent choice of a heart or page comparison.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits ComposableArrows

namespace CategoryTheory.Triangulated.TStructure

universe uC vC uD vD uA vA

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [IsTriangulated C] (t : TStructure C)
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [IsTriangulated D]
  {A : Type uA} [Category.{vA} A] [Abelian A]
  {Φ Ψ : C ⥤ D} [Φ.CommShift ℤ] [Ψ.CommShift ℤ]
  [Φ.IsTriangulated] [Ψ.IsTriangulated]
  (H : D ⥤ A) [H.IsHomological] [H.ShiftSequence ℤ]
  (α : Φ ⟶ Ψ) [α.CommShift ℤ]

unseal Abelian.SpectralObject.spectralSequence in
/-- The actual page-two coefficient map is the original homological
coefficient map in the earned heart coordinates, with the original shift. -/
@[reassoc]
theorem nativePostnikovCoefficientPageTwoHeartIso (X : C) (p q : ℤ) :
    ((nativePostnikovCoefficientPageNatTrans t H α 2 (by omega)).app X).f (p,q) ≫
        (nativePostnikovPageTwoHeartIso t (Ψ ⋙ H) X p q).hom =
      (nativePostnikovPageTwoHeartIso t (Φ ⋙ H) X p q).hom ≫
        (H.shift p).map (α.app (nativePostnikovHeartPiece t X q).obj) := by
  let B := (nativePostnikovHeartPiece t X q).obj
  let u := (nativePostnikovIntervalHeartIso t X q).hom
  let sΦ := ((Φ ⋙ H).shiftIso (-q) (p+q) p (by omega)).hom.app B
  let sΨ := ((Ψ ⋙ H).shiftIso (-q) (p+q) p (by omega)).hom.app B
  have hi : (H.shift (p+q)).map (α.app (nativePostnikovInterval t X q (q+1))) ≫
      (H.shift (p+q)).map (Ψ.map u) =
    (H.shift (p+q)).map (Φ.map u) ≫ (H.shift (p+q)).map (α.app (B⟦-q⟧)) := by
    simpa only [← Functor.map_comp] using
      congrArg (H.shift (p+q)).map (α.naturality u).symm
  have hs : (H.shift (p+q)).map (α.app (B⟦-q⟧)) ≫ sΨ =
      sΦ ≫ (H.shift p).map (α.app B) :=
    Functor.homologicalComposition_shiftIso_coefficient H α B (-q) (p+q) p (by omega)
  rw [nativePostnikovPageTwoHeartIso_hom, nativePostnikovPageTwoHeartIso_hom]
  change ((nativePostnikovCoefficientPageNatTrans t H α 2 (by omega)).app X).f (p,q) ≫
      ((nativePostnikovPageTwoIntervalIso t (Ψ ⋙ H) X p q).hom ≫
        (H.shift (p+q)).map (Ψ.map u) ≫ sΨ) =
    ((nativePostnikovPageTwoIntervalIso t (Φ ⋙ H) X p q).hom ≫
      (H.shift (p+q)).map (Φ.map u) ≫ sΦ) ≫ (H.shift p).map (α.app B)
  calc
    ((nativePostnikovCoefficientPageNatTrans t H α 2 (by omega)).app X).f (p,q) ≫
        ((nativePostnikovPageTwoIntervalIso t (Ψ ⋙ H) X p q).hom ≫
          (H.shift (p+q)).map (Ψ.map u) ≫ sΨ) =
      (nativePostnikovPageTwoIntervalIso t (Φ ⋙ H) X p q).hom ≫
        (H.shift (p+q)).map (α.app (nativePostnikovInterval t X q (q+1))) ≫
        (H.shift (p+q)).map (Ψ.map u) ≫ sΨ := by
          rw [← Category.assoc, nativePostnikovCoefficientPageTwoIntervalIso]
          simp only [Category.assoc]
    _ = (nativePostnikovPageTwoIntervalIso t (Φ ⋙ H) X p q).hom ≫
        (H.shift (p+q)).map (Φ.map u) ≫
        (H.shift (p+q)).map (α.app (B⟦-q⟧)) ≫ sΨ := by
          simpa only [Category.assoc] using
            congrArg (fun z => (nativePostnikovPageTwoIntervalIso t (Φ ⋙ H) X p q).hom ≫ z ≫ sΨ) hi
    _ = (nativePostnikovPageTwoIntervalIso t (Φ ⋙ H) X p q).hom ≫
        (H.shift (p+q)).map (Φ.map u) ≫ sΦ ≫ (H.shift p).map (α.app B) := by
          rw [hs]
    _ = ((nativePostnikovPageTwoIntervalIso t (Φ ⋙ H) X p q).hom ≫
        (H.shift (p+q)).map (Φ.map u) ≫ sΦ) ≫ (H.shift p).map (α.app B) := by
          simp only [Category.assoc]

end CategoryTheory.Triangulated.TStructure
