/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ExactCoefficientSourceComparison
public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactCoefficientHomologyTransport

/-!
# Original source/exact coherence on common-universe coefficient complexes and homology

The earned actual source/exact coefficient square is retained on the three
original complex objects. Native homology of these actual module complexes
preserves the square. All source comparisons and exact quotient maps are the
already-constructed native maps; no source or homology outcome is supplied.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe uC vC wC uD vD wD uA

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {A : Type uA} [Ring A]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {X Y X' Y' : C} {f : X ⟶ X'} {g : Y ⟶ Y'} (a : RetractArrow f g)
  (S : ShortComplex (CoefficientObstructionDiagram C A)) (m : ℕ)

/-- **Original source/exact module comparisons retain the actual coefficient complex square.**
For original `F,a,S,m`, applying the source comparison and then exact transport
equals exact transport and then the mapped-source comparison, on all three
actual module objects in `max wC wD`.

Source: the earned actual source/exact module square at each original complex component.
-/
theorem jointExactCoefficientComplex_source_square :
    S.mapNatTrans (Functor.whiskerRight (sourceModuleTransformation (A := A) a m)
        (ModuleCat.uliftFunctor.{wD, wC} A)) ≫
        S.mapNatTrans (jointExactCoefficientTransformation F a.left m) =
      S.mapNatTrans (jointExactCoefficientTransformation F a.right m) ≫
        S.mapNatTrans (Functor.whiskerLeft (exactCoefficientFunctor F)
          (Functor.whiskerRight (sourceModuleTransformation (a.map F) m)
            (ModuleCat.uliftFunctor.{wC, wD} A))) := by
  apply ShortComplex.Hom.ext
  · exact jointExactCoefficientMap_source F a S.X₁ m
  · exact jointExactCoefficientMap_source F a S.X₂ m
  · exact jointExactCoefficientMap_source F a S.X₃ m

/-- **Native homology retains the actual original source/exact coefficient square.**
For original `F,a,S,m`, the two native homology maps of the common-universe
coefficient complexes commute with the actual source and exact comparisons.
No universe equality, source isomorphism, or exactness-preservation outcome is assumed.

Source: native homology functor on the earned original module complex square.
-/
theorem jointExactCoefficientHomology_source_square :
    ShortComplex.homologyMap (S.mapNatTrans
        (Functor.whiskerRight (sourceModuleTransformation (A := A) a m)
          (ModuleCat.uliftFunctor.{wD, wC} A))) ≫
        (jointExactCoefficientHomologyTransformation F a.left m).app S =
      (jointExactCoefficientHomologyTransformation F a.right m).app S ≫
        ShortComplex.homologyMap (S.mapNatTrans
          (Functor.whiskerLeft (exactCoefficientFunctor F)
            (Functor.whiskerRight (sourceModuleTransformation (a.map F) m)
              (ModuleCat.uliftFunctor.{wC, wD} A)))) := by
  simpa only [Functor.map_comp] using
    (ShortComplex.homologyFunctor (ModuleCat.{max wC wD} A)).congr_map
      (jointExactCoefficientComplex_source_square F a S m)

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
