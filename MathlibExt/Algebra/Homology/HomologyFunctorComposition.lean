/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.Functor
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Composition of canonical homology comparisons

Let F : C → D and G : D → E preserve zero morphisms and finite limits and
colimits, where C,D,E are abelian categories. For an arbitrary short complex S,
the canonical comparison of cycles or homology for F followed by G equals the
comparison for G on S mapped by F followed by G applied to the comparison for F.

The equations identify the actual inclusion and cycle-class projection maps.
They do not require S to be exact. The three category universes are independent.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u₁ u₂ u₃ v₁ v₂ v₃

namespace CategoryTheory.ShortComplex

variable {C : Type u₁} {D : Type u₂} {E : Type u₃}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E]
  [Abelian C] [Abelian D] [Abelian E]

/-- Let S be any short complex in abelian C, and let F : C→D and G : D→E
preserve zero morphisms and finite limits and colimits, with D,E abelian.
The forward cycle comparison for F⋙G is the forward comparison for G on S
mapped by F, followed by G applied to the comparison for F. Its domain is
the cycles of S mapped successively by F and G, and its codomain is G(F(S.cycles)). -/
theorem mapCyclesIso_comp_hom (S : ShortComplex C) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (G : D ⥤ E) [G.PreservesZeroMorphisms]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    (S.mapCyclesIso (F ⋙ G)).hom =
      ((S.map F).mapCyclesIso G).hom ≫ G.map (S.mapCyclesIso F).hom := by
  let SF := S.map F
  let SFG := SF.map G
  let eF := S.mapCyclesIso F
  let eG := SF.mapCyclesIso G
  let eFG := S.mapCyclesIso (F ⋙ G)
  have hF : eF.hom ≫ F.map S.iCycles = SF.iCycles :=
    S.mapCyclesIso_hom_iCycles F
  have hG : eG.hom ≫ G.map SF.iCycles = SFG.iCycles :=
    SF.mapCyclesIso_hom_iCycles G
  have hFG : eFG.hom ≫ G.map (F.map S.iCycles) = SFG.iCycles :=
    S.mapCyclesIso_hom_iCycles (F ⋙ G)
  change eFG.hom = eG.hom ≫ G.map eF.hom
  apply (cancel_mono (G.map (F.map S.iCycles))).1
  calc
    eFG.hom ≫ G.map (F.map S.iCycles) = SFG.iCycles := hFG
    _ = eG.hom ≫ G.map SF.iCycles := hG.symm
    _ = eG.hom ≫ G.map (eF.hom ≫ F.map S.iCycles) :=
      congrArg (fun t => eG.hom ≫ G.map t) hF.symm
    _ = eG.hom ≫ (G.map eF.hom ≫ G.map (F.map S.iCycles)) :=
      congrArg (fun t => eG.hom ≫ t) (G.map_comp _ _)
    _ = (eG.hom ≫ G.map eF.hom) ≫ G.map (F.map S.iCycles) :=
      (Category.assoc _ _ _).symm

/-- For an arbitrary short complex S in abelian C and exact zero-preserving
F : C→D, G : D→E with D,E abelian, the canonical cycle isomorphism for F⋙G
equals the composite of the cycle isomorphism for G on S.map F and the image
under G of the cycle isomorphism for F. No exactness of S is assumed. -/
theorem mapCyclesIso_comp (S : ShortComplex C) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (G : D ⥤ E) [G.PreservesZeroMorphisms]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    S.mapCyclesIso (F ⋙ G) =
      (S.map F).mapCyclesIso G ≪≫ G.mapIso (S.mapCyclesIso F) := by
  apply Iso.ext
  exact mapCyclesIso_comp_hom S F G

/-- Let S be an arbitrary short complex in abelian C, and let F : C→D,
G : D→E preserve zero morphisms and finite limits and colimits, with D,E abelian.
The forward homology comparison for F⋙G equals the comparison for G on S.map F
followed by G applied to the comparison for F. This follows from their actual
cycle-class projections and the composition law for cycle comparisons. -/
theorem mapHomologyIso_comp_hom (S : ShortComplex C) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (G : D ⥤ E) [G.PreservesZeroMorphisms]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    (S.mapHomologyIso (F ⋙ G)).hom =
      ((S.map F).mapHomologyIso G).hom ≫ G.map (S.mapHomologyIso F).hom := by
  let SF := S.map F
  let SFG := SF.map G
  let eF := S.mapHomologyIso F
  let eG := SF.mapHomologyIso G
  let eFG := S.mapHomologyIso (F ⋙ G)
  let cF := S.mapCyclesIso F
  let cG := SF.mapCyclesIso G
  let cFG := S.mapCyclesIso (F ⋙ G)
  have hF : SF.homologyπ ≫ eF.hom = cF.hom ≫ F.map S.homologyπ :=
    homologyπ_comp_mapHomologyIso_hom S F
  have hG : SFG.homologyπ ≫ eG.hom = cG.hom ≫ G.map SF.homologyπ :=
    homologyπ_comp_mapHomologyIso_hom SF G
  have hFG : SFG.homologyπ ≫ eFG.hom =
      cFG.hom ≫ G.map (F.map S.homologyπ) :=
    homologyπ_comp_mapHomologyIso_hom S (F ⋙ G)
  have hc : cFG.hom = cG.hom ≫ G.map cF.hom :=
    mapCyclesIso_comp_hom S F G
  change eFG.hom = eG.hom ≫ G.map eF.hom
  apply (cancel_epi SFG.homologyπ).1
  calc
    SFG.homologyπ ≫ eFG.hom = cFG.hom ≫ G.map (F.map S.homologyπ) := hFG
    _ = (cG.hom ≫ G.map cF.hom) ≫ G.map (F.map S.homologyπ) :=
      congrArg (fun t => t ≫ G.map (F.map S.homologyπ)) hc
    _ = cG.hom ≫ (G.map cF.hom ≫ G.map (F.map S.homologyπ)) :=
      Category.assoc _ _ _
    _ = cG.hom ≫ G.map (cF.hom ≫ F.map S.homologyπ) :=
      congrArg (fun t => cG.hom ≫ t) (G.map_comp _ _).symm
    _ = cG.hom ≫ G.map (SF.homologyπ ≫ eF.hom) :=
      congrArg (fun t => cG.hom ≫ G.map t) hF.symm
    _ = cG.hom ≫ (G.map SF.homologyπ ≫ G.map eF.hom) :=
      congrArg (fun t => cG.hom ≫ t) (G.map_comp _ _)
    _ = (cG.hom ≫ G.map SF.homologyπ) ≫ G.map eF.hom :=
      (Category.assoc _ _ _).symm
    _ = (SFG.homologyπ ≫ eG.hom) ≫ G.map eF.hom :=
      congrArg (fun t => t ≫ G.map eF.hom) hG.symm
    _ = SFG.homologyπ ≫ (eG.hom ≫ G.map eF.hom) := Category.assoc _ _ _

/-- For any short complex S in abelian C and zero-preserving functors F : C→D,
G : D→E preserving finite limits and colimits, with D,E abelian, the canonical
homology isomorphism for F⋙G equals the two successive canonical isomorphisms.
The intermediate map is the image under G of the comparison for F. -/
theorem mapHomologyIso_comp (S : ShortComplex C) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (G : D ⥤ E) [G.PreservesZeroMorphisms]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    S.mapHomologyIso (F ⋙ G) =
      (S.map F).mapHomologyIso G ≪≫ G.mapIso (S.mapHomologyIso F) := by
  apply Iso.ext
  exact mapHomologyIso_comp_hom S F G

end CategoryTheory.ShortComplex
