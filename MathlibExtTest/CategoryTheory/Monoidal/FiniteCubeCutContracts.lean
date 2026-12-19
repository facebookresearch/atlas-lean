/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.FiniteCube
import MathlibExt.AlgebraicTopology.SimplexCategory.IntervalRepresentation
import MathlibExt.AlgebraicTopology.SimplexCategory.OrderedCutNativeLatchingColimit

set_option autoImplicit false
noncomputable section

universe u v

open CategoryTheory Limits MonoidalCategory Opposite
open SimplexCategory.RezkSharpDegeneracy
open SimplicialObject.RezkCutIndexEquivalence SimplicialObject.RezkOrderedCutColimit
open scoped Simplicial

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

example {n : ℕ} {K L : Fin n → C} (f : ∀ i, K i ⟶ L i)
    {S T : FiniteCube.Index n} (h : S ⊆ T) :
    (FiniteCube.tensorCube f).map (homOfLE h) =
      OrderedTensor.map (FiniteCube.familyMap f h) :=
  FiniteCube.tensorCube_map f (homOfLE h)

example {n : ℕ} {K L : Fin n → C} (f : ∀ i, K i ⟶ L i)
    {S T : FiniteCube.Index n} (h : S ⊆ T) (i : Fin n)
    (hS : i ∉ S) (hT : i ∈ T) : HEq (FiniteCube.familyMap f h i) (f i) :=
  FiniteCube.familyMap_added f h i hS hT

example {K L : Fin 0 → C} (f : ∀ i, K i ⟶ L i) :
    (FiniteCube.tensorCube f).obj ∅ = 𝟙_ C :=
  FiniteCube.tensorCube_obj_zero f ∅

example (S : Finset Nat) : Fintype (SSet.RezkProperSubset.Proper S) := inferInstance

example {n : ℕ} (S : Finset (Fin n)) : cutPositions (cutQuotient S) = S :=
  cutPositions_cutQuotient S

example (n : ℕ) (S : SSet.RezkProperSubset.Proper (Finset.univ : Finset (Fin n))) :
    (nativeLatchingToCuts n).obj ((orderedCutsToLatching n).obj S) = S :=
  cuts_roundtrip n S

example (n : ℕ) (F : FiniteCube.Index n ⥤ C)
    [HasColimit (FiniteCube.punctured F)] (S : FiniteCube.Punctured n) :
    FiniteCube.boundaryι F S ≫ FiniteCube.boundaryToTop F =
      F.map (homOfLE (Finset.subset_univ S.1)) :=
  FiniteCube.boundaryι_boundaryToTop F S

example (X : SimplicialObject C) (n : ℕ)
    [HasColimit (SimplicialObject.RezkOrderedCuts.diagram X n)]
    [HasColimitsOfShape (SimplicialObject.latchingIndex n) C]
    (S : SSet.RezkProperSubset.Proper (Finset.univ : Finset (Fin n))) :
    colimit.ι (SimplicialObject.RezkOrderedCuts.diagram X n) S ≫
        (quotientColimitIso X n).hom =
      SimplicialObject.latchingι X n ((orderedCutsToLatching n).obj S) :=
  quotientColimitIso_hom_ι X n S

example {X Y : SimplicialObject C} (f : X ⟶ Y) (n : ℕ)
    [HasColimit (SimplicialObject.RezkOrderedCuts.diagram X n)]
    [HasColimit (SimplicialObject.RezkOrderedCuts.diagram Y n)]
    [HasColimitsOfShape (SimplicialObject.latchingIndex n) C] :
    colimMap (quotientDiagramMap f n) ≫ (quotientColimitIso Y n).hom =
      (quotientColimitIso X n).hom ≫ (SimplicialObject.latchingObjectFunctor n).map f :=
  quotientColimitIso_naturality f n

example (X : SimplicialObject C)
    [HasColimit (SimplicialObject.RezkOrderedCuts.diagram X 0)]
    [HasColimitsOfShape (SimplicialObject.latchingIndex 0) C] :
    (quotientColimitIso X 0).hom ≫ SimplicialObject.latchingMap X 0 =
      quotientLatchingMap X 0 :=
  quotientColimitIso_zero_hom_latchingMap X
