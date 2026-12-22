/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExtTest.TopMarkedCylinderChosenEndpointSeparation
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

/-!
# Realized endpoint separation

The original sections have distinct realized interval coordinates at the same
realized coefficient vertex, as witnessed by the two coface readbacks.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory
open scoped Simplicial

universe u

namespace MathlibExtTest.TopMarkedCylinderRealizedEndpointImporter

private abbrev fixture :=
  MathlibExtTest.TopMarkedCylinderChosenEndpointSeparation.endpointFixture.{u}

private abbrev R := SSet.toTop.{u}
private abbrev edge : SSet.{u} := Δ[1]
private abbrev coface (face : Fin 2) : (Δ[0] : SSet.{u}) ⟶ edge.{u} :=
  SSet.stdSimplex.δ face

private abbrev intervalHom : R.{u}.obj edge.{u} ⟶ TopCat.I.{u} :=
  SSet.stdSimplex.toTopObjIsoI.hom

private def inputPoint : R.{u}.obj edge.{u} :=
  R.{u}.map (coface.{u} 1) (default : R.{u}.obj (Δ[0] : SSet.{u}))

private def readInterval : R.{u}.obj fixture.{u}.carrier ⟶ TopCat.I.{u} :=
  R.{u}.map fixture.{u}.timeProjection ≫ intervalHom.{u}

private theorem realize_coface (face : Fin 2) (value : TopCat.I.{u})
    (faceValue : coface.{u} face ≫ SSet.stdSimplex.toSSetObjI.{u} =
      SSet.const (TopCat.toSSetObj₀Equiv.symm value)) :
    R.{u}.map (coface.{u} face) ≫ intervalHom.{u} = TopCat.const value := by
  apply (sSetTopAdj.{u}.homEquiv (Δ[0] : SSet.{u}) (TopCat.I.{u})).injective
  calc
    _ = coface.{u} face ≫ SSet.stdSimplex.toSSetObjI.{u} :=
      sSetTopAdj.{u}.homEquiv_naturality_left (coface.{u} face) intervalHom.{u}
    _ = SSet.const (TopCat.toSSetObj₀Equiv.symm value) := faceValue
    _ = _ := by rw [sSetTopAdj_homEquiv_stdSimplex_zero, TopCat.const_apply]

private theorem realize_readback (sectionMap : edge.{u} ⟶ fixture.{u}.carrier)
    (face : Fin 2) (value : TopCat.I.{u})
    (readback : coface.{u} 1 ≫ sectionMap ≫ fixture.{u}.timeProjection = coface.{u} face)
    (faceValue : coface.{u} face ≫ SSet.stdSimplex.toSSetObjI.{u} =
      SSet.const (TopCat.toSSetObj₀Equiv.symm value)) :
    readInterval.{u} (R.{u}.map sectionMap inputPoint.{u}) = value := by
  have whole : R.{u}.map (coface.{u} 1) ≫ R.{u}.map sectionMap ≫ readInterval.{u} =
      TopCat.const value := by
    calc
      _ = R.{u}.map (coface.{u} 1 ≫ sectionMap ≫ fixture.{u}.timeProjection) ≫
          intervalHom.{u} := by simp only [readInterval, Functor.map_comp, Category.assoc]
      _ = R.{u}.map (coface.{u} face) ≫ intervalHom.{u} := by rw [readback]
      _ = _ := realize_coface face value faceValue
  simpa only [inputPoint, TopCat.comp_app, TopCat.const_apply] using
    congrArg (fun probe : R.{u}.obj (Δ[0] : SSet.{u}) ⟶ TopCat.I.{u} => probe default) whole

/-- The original sections give interval coordinates zero and one at the same realized input. -/
private theorem realized_endpoint_separation :
    (readInterval.{u} (R.{u}.map fixture.{u}.bottomSection inputPoint.{u}) = 0) ∧
    (readInterval.{u} (R.{u}.map fixture.{u}.topSection inputPoint.{u}) = 1) ∧
    R.{u}.map fixture.{u}.bottomSection ≠ R.{u}.map fixture.{u}.topSection := by
  have bottomValue := realize_readback fixture.{u}.bottomSection 1 (0 : TopCat.I.{u})
    fixture.{u}.bottomReadback SSet.stdSimplex.δ_one_toSSetObjI
  have topValue := realize_readback fixture.{u}.topSection 0 (1 : TopCat.I.{u})
    fixture.{u}.topReadback SSet.stdSimplex.δ_zero_toSSetObjI
  refine ⟨bottomValue, topValue, ?_⟩
  intro equalSections
  have measured := congrArg
    (fun sectionMap : R.{u}.obj edge.{u} ⟶ R.{u}.obj fixture.{u}.carrier =>
      readInterval.{u} (sectionMap inputPoint.{u})) equalSections
  have equalEnds : (0 : TopCat.I.{u}) = 1 := bottomValue.symm.trans (measured.trans topValue)
  have equalUnits : (0 : unitInterval) = 1 := by
    simpa only [TopCat.I.homeomorph_zero, TopCat.I.homeomorph_one] using
      congrArg (fun point : TopCat.I.{u} => TopCat.I.homeomorph point) equalEnds
  have equalReals : (0 : ℝ) = 1 := congrArg (fun point : unitInterval => (point : ℝ)) equalUnits
  exact zero_ne_one equalReals

end MathlibExtTest.TopMarkedCylinderRealizedEndpointImporter
