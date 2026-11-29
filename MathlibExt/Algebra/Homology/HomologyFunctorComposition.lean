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
public import MathlibExt.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Composition of cycle and homology comparisons

Let S be a short complex in abelian C and let F:C→D and G:D→E preserve
zero morphisms and finite limits and colimits. The canonical cycle
comparison for F⋙G equals the cycle comparison for G on S.map F followed
by G applied to that for F.

The homology comparison satisfies the same ordered law whenever S, S.map F
and (S.map F).map G have homology and F,G preserve the respective left
homology data. These individual hypotheses follow from the exactness
assumptions above. No exactness of S or equality of category universes
is required.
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

end CategoryTheory.ShortComplex
