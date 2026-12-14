/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitHomologyFunctor
public import MathlibExt.Algebra.Homology.Embedding.DownNatToInt
public import MathlibExt.CategoryTheory.Abelian.Projective.FiniteResolutionWindow
public import Mathlib.Algebra.Homology.Additive

/-!
# Mapped-cell homology rows and finite windows of split source rows

The actual source row splittings earn local homology preservation by an
additive functor. Naturality for the original row differentials assembles
these comparisons into an isomorphism of natural-resolution complexes.
Native stupid truncation gives the same comparison on finite windows,
preserving their actual inclusions before homology is read.

No global homology-preservation hypothesis is imposed on the functor, and
no expected comparison is an input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v uD vD

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
    {D : Type uD} [Category.{vD} D] [Abelian D]
    (P : HomologicalComplex₂ C (.down ℤ) (.down ℤ)) (F : C ⥤ D) [F.Additive]

local notation "FP" =>
  ((F.mapHomologicalComplex (.down ℤ)).mapHomologicalComplex (.down ℤ)).obj P
local notation "H" i => ((homologyFunctor C (.down ℤ) i).mapHomologicalComplex (.down ℕ)).obj
  (P.flip.restriction ComplexShape.embeddingDownNatToInt)
local notation "HF" i => ((homologyFunctor D (.down ℤ) i).mapHomologicalComplex (.down ℕ)).obj
  (FP.flip.restriction ComplexShape.embeddingDownNatToInt)

variable (s : ∀ r : ℕ, Splitting (P.flip.X (r : ℤ)))

/-- Local split-homology comparisons give the actual mapped-cell homology-row complex Iso. -/
def splitMappedHomologyRowNatIso (i : ℤ) :
    HF i ≅ (F.mapHomologicalComplex (.down ℕ)).obj (H i) :=
  HomologicalComplex.Hom.isoOfComponents (fun r => (s r).mapHomologyIso F i) (by
    intro r t _
    change ((s r).mapHomologyIso F i).hom ≫
        F.map (homologyMap (P.flip.d (r : ℤ) (t : ℤ)) i) =
      homologyMap ((F.mapHomologicalComplex (.down ℤ)).map
          (P.flip.d (r : ℤ) (t : ℤ))) i ≫ ((s t).mapHomologyIso F i).hom
    exact ((s r).mapHomologyIso_naturality (s t) (P.flip.d (r : ℤ) (t : ℤ)) F i).symm)

/-- Each component is the native local split-homology comparison, not a replacement reader. -/
@[reassoc]
theorem splitMappedHomologyRowNatIso_hom_f (i : ℤ) (r : ℕ) :
    (splitMappedHomologyRowNatIso P F s i).hom.f r = ((s r).mapHomologyIso F i).hom := rfl

@[reassoc]
theorem splitMappedHomologyRowNatIso_inv_f (i : ℤ) (r : ℕ) :
    (splitMappedHomologyRowNatIso P F s i).inv.f r = ((s r).mapHomologyIso F i).inv := rfl

/-- The native comparison is independent of the splittings used to earn local preservation. -/
theorem splitMappedHomologyRowNatIso_eq (t : ∀ r : ℕ, Splitting (P.flip.X (r : ℤ))) (i : ℤ) :
    splitMappedHomologyRowNatIso P F s i = splitMappedHomologyRowNatIso P F t i := by
  apply Iso.ext
  ext r
  change ((s r).mapHomologyIso F i).hom = ((t r).mapHomologyIso F i).hom
  exact congrArg Iso.hom ((s r).mapHomologyIso_eq (t r) F i)

/-- Finite windows keep the same actual mapped-cell and mapped-source-homology comparison. -/
def splitMappedFiniteHomologyRowNatIso (i : ℤ) (N : ℕ) :
    ProjectiveResolution.finiteWindow (HF i) N ≅
      ProjectiveResolution.finiteWindow ((F.mapHomologicalComplex (.down ℕ)).obj (H i)) N :=
  ((ProjectiveResolution.finiteWindowEmbedding N).stupidTruncFunctor D).mapIso
    (splitMappedHomologyRowNatIso P F s i)

/-- The window comparison preserves the actual original inclusions into the full row complexes. -/
@[reassoc]
theorem splitMappedFiniteHomologyRowNatIso_inclusion (i : ℤ) (N : ℕ) :
    (splitMappedFiniteHomologyRowNatIso P F s i N).hom ≫
        ((F.mapHomologicalComplex (.down ℕ)).obj (H i)).ιStupidTrunc
          (ProjectiveResolution.finiteWindowEmbedding N) =
      (HF i).ιStupidTrunc (ProjectiveResolution.finiteWindowEmbedding N) ≫
        (splitMappedHomologyRowNatIso P F s i).hom :=
  ιStupidTrunc_naturality (splitMappedHomologyRowNatIso P F s i).hom
    (ProjectiveResolution.finiteWindowEmbedding N)

/-- The actual finite-window inclusion square remains the same square on homology. -/
@[reassoc]
theorem splitMappedFiniteHomologyRowNatIso_homology_inclusion (i : ℤ) (N p : ℕ) :
    homologyMap (splitMappedFiniteHomologyRowNatIso P F s i N).hom p ≫
        homologyMap (((F.mapHomologicalComplex (.down ℕ)).obj (H i)).ιStupidTrunc
          (ProjectiveResolution.finiteWindowEmbedding N)) p =
      homologyMap ((HF i).ιStupidTrunc (ProjectiveResolution.finiteWindowEmbedding N)) p ≫
        homologyMap (splitMappedHomologyRowNatIso P F s i).hom p := by
  simpa only [homologyMap_comp] using congrArg (fun f => homologyMap f p)
    (splitMappedFiniteHomologyRowNatIso_inclusion P F s i N)

end HomologicalComplex₂
