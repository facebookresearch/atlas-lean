/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntCycleEndpointResolutions
public import MathlibExt.Algebra.Homology.Embedding.StupidTruncBoundaryHomology
public import MathlibExt.Algebra.Homology.Embedding.StupidTruncShortExact

/-!
# Integer row cuts of Cartan–Eilenberg bicomplexes

Restriction and extension along a shape embedding cut each horizontal row of a bicomplex.
Flipping back gives the cut in the Cartan–Eilenberg convention. The retained terms are the
given terms, and omitted terms are zero, so projectivity and vanishing in negative resolution
degrees are preserved.

The induced augmentation and the row-cut inclusion and projection commute with the given row-
zero augmentation.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type*} {c : ComplexShape ι} (e : c.Embedding (.down ℤ)) [e.IsRelIff]

/-- Restriction and extension of the horizontal rows, transported through the bicomplex flip. -/
def rowCutFunctor :
    HomologicalComplex₂ C (.down ℤ) (.down ℤ) ⥤
      HomologicalComplex₂ C (.down ℤ) (.down ℤ) :=
  flipFunctor C (.down ℤ) (.down ℤ) ⋙
    (e.restrictionFunctor C ⋙ e.extendFunctor C).mapHomologicalComplex (.down ℤ) ⋙
      flipFunctor C (.down ℤ) (.down ℤ)

end HomologicalComplex₂

namespace CategoryTheory.CartanEilenbergResolutionInt

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A : ChainComplex C ℤ} (Q : CartanEilenbergResolutionInt A)
  {ι : Type*} {c : ComplexShape ι} (e : c.Embedding (.down ℤ)) [e.IsRelIff]

/-- The Cartan–Eilenberg bicomplex after cutting its horizontal rows. -/
def rowCutBicomplex : HomologicalComplex₂ C (.down ℤ) (.down ℤ) :=
  (rowCutFunctor e).obj Q.bicomplex

@[simp]
theorem rowCutBicomplex_flip_X (q : ℤ) :
    (Q.rowCutBicomplex e).flip.X q = (Q.bicomplex.flip.X q).stupidTrunc e := rfl

/-- The row-zero augmentation induced on the cut bicomplex. -/
def rowCutAugmentation : (Q.rowCutBicomplex e).flip.X 0 ⟶ A.stupidTrunc e :=
  stupidTruncMap Q.aug e

theorem rowCut_vanishes (p q : ℤ) (hq : q < 0) :
    IsZero (((Q.rowCutBicomplex e).X p).X q) := by
  by_cases hp : ∃ i, e.f i = p
  · obtain ⟨i, hi⟩ := hp
    exact (Q.vanishes p q hq).of_iso
      ((Q.bicomplex.flip.X q).stupidTruncXIso e hi)
  · exact (Q.bicomplex.flip.X q).isZero_stupidTrunc_X e p (by simpa using hp)

theorem rowCut_col_zero (p : ℤ) (hp : IsZero ((A.stupidTrunc e).X p)) (q : ℤ) :
    IsZero (((Q.rowCutBicomplex e).X p).X q) := by
  by_cases hi : ∃ i, e.f i = p
  · obtain ⟨i, hi⟩ := hi
    have hA : IsZero (A.X p) := hp.of_iso (A.stupidTruncXIso e hi).symm
    exact (Q.col_zero p hA q).of_iso ((Q.bicomplex.flip.X q).stupidTruncXIso e hi)
  · exact (Q.bicomplex.flip.X q).isZero_stupidTrunc_X e p (by simpa using hi)

theorem rowCut_projective (p q : ℤ) :
    Projective (((Q.rowCutBicomplex e).X p).X q) := by
  by_cases hp : ∃ i, e.f i = p
  · obtain ⟨i, hi⟩ := hp
    exact Projective.of_iso ((Q.bicomplex.flip.X q).stupidTruncXIso e hi).symm
      (Q.projective p q)
  · exact ((Q.bicomplex.flip.X q).isZero_stupidTrunc_X e p
      (by simpa using hp)).projective

theorem rowCut_aug_vertical_zero (p : ℤ) :
    ((Q.rowCutBicomplex e).X p).d 1 0 ≫ (Q.rowCutAugmentation e).f p = 0 := by
  let T := e.restrictionFunctor C ⋙ e.extendFunctor C
  have h : T.map (Q.bicomplex.flip.d 1 0) ≫ T.map Q.aug = 0 := by
    rw [← T.map_comp, Q.verticalMap_aug, T.map_zero]
  exact congrArg (fun f => f.f p) h

section Inclusion

variable [e.IsTruncGE]

/-- The bicomplex inclusion induced by the row-cut inclusion. -/
def rowCutBicomplexInclusion : Q.rowCutBicomplex e ⟶ Q.bicomplex :=
  (flipFunctor C (.down ℤ) (.down ℤ)).map
    { f := fun q => (Q.bicomplex.flip.X q).ιStupidTrunc e
      comm' i j _ :=
        (ιStupidTrunc_naturality (Q.bicomplex.flip.X i) (Q.bicomplex.flip.X j)
          (Q.bicomplex.flip.d i j) e).symm }

@[reassoc]
theorem rowCutBicomplexInclusion_aug :
    ((flipFunctor C (.down ℤ) (.down ℤ)).map
      (Q.rowCutBicomplexInclusion e)).f 0 ≫ Q.aug =
        Q.rowCutAugmentation e ≫ A.ιStupidTrunc e := by
  exact (ιStupidTrunc_naturality (Q.bicomplex.flip.X 0) A Q.aug e).symm

end Inclusion

section Projection

variable [e.IsTruncLE]

/-- The bicomplex projection induced by the complementary row cut. -/
def rowCutBicomplexProjection : Q.bicomplex ⟶ Q.rowCutBicomplex e :=
  (flipFunctor C (.down ℤ) (.down ℤ)).map
    { f := fun q => (Q.bicomplex.flip.X q).πStupidTrunc e
      comm' i j _ :=
        πStupidTrunc_naturality (Q.bicomplex.flip.X i) (Q.bicomplex.flip.X j)
          (Q.bicomplex.flip.d i j) e }

@[reassoc]
theorem rowCutBicomplexProjection_aug :
    ((flipFunctor C (.down ℤ) (.down ℤ)).map
      (Q.rowCutBicomplexProjection e)).f 0 ≫ Q.rowCutAugmentation e =
        Q.aug ≫ A.πStupidTrunc e := by
  exact πStupidTrunc_naturality (Q.bicomplex.flip.X 0) A Q.aug e

end Projection

end CategoryTheory.CartanEilenbergResolutionInt
