/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.CommRingFunctorFullyFaithful
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.Ring.Prod
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Category.TopCat.Adjunctions
import Mathlib.Topology.Category.TopCat.Monoidal

/-! The indiscrete topology gives a fully faithful strong Cartesian functor from types to
spaces. The preimage of a continuous ring map retains its original product and unit values. -/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped MonObj

namespace CommRingFunctorTrivialTopologyTests

private abbrev F : Type ⥤ TopCat := TopCat.trivial

private local instance : F.IsRightAdjoint := ⟨_, ⟨TopCat.adj₂⟩⟩
private local instance : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _

private def carrierFF : F.FullyFaithful where
  preimage f := ↾fun x ↦ f x
  map_preimage _ := ConcreteCategory.ext_apply fun _ ↦ rfl
  preimage_map _ := rfl

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev Input := ZMod 7 × (ZMod 5 × ZMod 7)
private abbrev Output := ZMod 7 × ZMod 7
private abbrev R : CommRingObjCat Type := .mk (Input : Type)
private abbrev S : CommRingObjCat Type := .mk (Output : Type)
private abbrev TR := F.mapCommRingObj.obj R
private abbrev TS := F.mapCommRingObj.obj S

private def select : Input →+* Output where
  toFun x := (x.2.2, x.1)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def selectRing : R ⟶ S where
  hom := ↾select
  isRingHom :=
    { zero_hom := ConcreteCategory.ext_apply fun _ ↦ map_zero select
      one_hom := ConcreteCategory.ext_apply fun _ ↦ map_one select
      add_hom := ConcreteCategory.ext_apply fun p ↦ map_add select p.1 p.2
      mul_hom := ConcreteCategory.ext_apply fun p ↦ map_mul select p.1 p.2 }

private def supplied : TR ⟶ TS where
  hom := TopCat.ofHom (X := TR.X) (Y := TS.X)
    ⟨fun (x : Input) ↦ (x.2.2, x.1), continuous_top⟩
  isRingHom := (F.mapCommRingObj.map selectRing).isRingHom

private abbrev recovered := carrierFF.mapCommRingObj.preimage supplied

private theorem tensorPoint (X Y : Type) (p : X × Y) :
    (Functor.LaxMonoidal.μ F X Y) p = p := by
  exact ConcreteCategory.congr_hom (Functor.Monoidal.μIso F X Y).hom_inv_id p

private theorem spatialMul (T : Type) [CommRing T] (a b : T) :
    μ[(F.mapCommRingObj.obj (CommRingObjCat.mk T)).X] (a, b) = a * b := by
  exact congrArg (fun p : T × T ↦ p.1 * p.2) (tensorPoint T T (a, b))

private abbrev leftPoint : Input := (2, (3, 5))
private abbrev rightPoint : Input := (3, (2, 2))

-- The input factors are independently chosen; the output orders them differently.
example : recovered.hom leftPoint = ((5, 2) : Output) ∧
    recovered.hom rightPoint = ((2, 3) : Output) := ⟨rfl, rfl⟩

example : recovered.hom (μ[R.X] (leftPoint, rightPoint)) = ((3, 6) : Output) ∧
    μ[S.X] (recovered.hom leftPoint, recovered.hom rightPoint) = ((3, 6) : Output) := by
  change select (leftPoint * rightPoint) = _ ∧ select leftPoint * select rightPoint = _
  decide

-- Evaluate the supplied continuous map on the native transported product, independently
-- of the product of the two continuous images and of the recovered map.
example : supplied.hom (μ[TR.X] (leftPoint, rightPoint)) = ((3, 6) : Output) ∧
    μ[TS.X] (supplied.hom leftPoint, supplied.hom rightPoint) = ((3, 6) : Output) := by
  constructor
  · have h := congrArg (fun x : Input ↦ select x) (spatialMul Input leftPoint rightPoint)
    change supplied.hom (μ[TR.X] (leftPoint, rightPoint)) = select (leftPoint * rightPoint) at h
    exact h.trans (by decide : select (leftPoint * rightPoint) = ((3, 6) : Output))
  · refine (spatialMul Output (supplied.hom leftPoint) (supplied.hom rightPoint)).trans ?_
    change select leftPoint * select rightPoint = ((3, 6) : Output)
    decide

example : recovered.hom (η[R.X] PUnit.unit) = ((1, 1) : Output) ∧
    η[S.X] PUnit.unit = ((1, 1) : Output) ∧
    supplied.hom (η[TR.X] PUnit.unit) = ((1, 1) : Output) ∧
    η[TS.X] PUnit.unit = ((1, 1) : Output) := ⟨rfl, rfl, rfl, rfl⟩

end CommRingFunctorTrivialTopologyTests
