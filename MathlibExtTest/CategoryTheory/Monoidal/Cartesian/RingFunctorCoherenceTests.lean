/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.RingFunctorCoherence
import MathlibExt.CategoryTheory.Monoidal.Cartesian.RingPointwise
import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.ZMod.Basic

/-! Two precomposition functors select different stages of a diagram of product rings.
The stage-dependent moduli and a component swap detect both the selected stage and the
transported morphism in the two composition paths. -/

noncomputable section

open CategoryTheory Functor
open scoped RingObj

namespace RingFunctorCoherenceTests

private abbrev K := Discrete (Fin 4)
private abbrev J := Discrete (Fin 3)
private abbrev I := Discrete Bool

private def step₁ : J ⥤ K := Discrete.functor fun j ↦ Discrete.mk j.succ
private def step₂ : I ⥤ J := Discrete.functor fun i ↦ Discrete.mk (if i then 2 else 0)

private abbrev F : (K ⥤ Type) ⥤ (J ⥤ Type) := (whiskeringLeft J K (Type)).obj step₁
private abbrev G : (J ⥤ Type) ⥤ (I ⥤ Type) := (whiskeringLeft I J (Type)).obj step₂

private def diagram : K ⥤ RingCat :=
  Discrete.functor fun j ↦ RingCat.of (ZMod (j.val + 5) × ZMod (j.val + 5))

private abbrev R := RingObjCat.ofFunctor diagram

private def swap : R ⟶ R where
  hom :=
    { app := fun _ ↦ ↾Prod.swap
      naturality := by
        intro i j f
        obtain rfl : i = j := IsDiscrete.eq_of_hom f
        obtain rfl : f = 𝟙 i := Subsingleton.elim _ _
        simp }
  isRingHom := by
    let _ : RingObj R.X := R.ringObj
    exact { zero_hom := by ext j x; rfl
            add_hom := by ext j x; rfl
            one_hom := by ext j x; rfl
            mul_hom := by ext j x; rfl }

private abbrev comparison := mapRingObjCompIso F G
private abbrev direct := (F ⋙ G).mapRingObj.map swap
private abbrev successive := G.mapRingObj.map (F.mapRingObj.map swap)
private abbrev lo : I := Discrete.mk false
private abbrev hi : I := Discrete.mk true

example : (step₁.obj (step₂.obj lo)).as = (1 : Fin 4) ∧
    (step₁.obj (step₂.obj hi)).as = (3 : Fin 4) := ⟨rfl, rfl⟩

-- Transport by the composite and then compare with successive transport.
example : ((direct ≫ comparison.hom.app R).hom.app lo) (23, 9) =
    ((3, 5) : ZMod 6 × ZMod 6) ∧
    ((direct ≫ comparison.hom.app R).hom.app hi) (23, 9) =
      ((1, 7) : ZMod 8 × ZMod 8) := ⟨rfl, rfl⟩

-- Compare first, then transport successively; compute from the original maps again.
example : ((comparison.hom.app R ≫ successive).hom.app lo) (23, 9) =
    ((3, 5) : ZMod 6 × ZMod 6) ∧
    ((comparison.hom.app R ≫ successive).hom.app hi) (23, 9) =
      ((1, 7) : ZMod 8 × ZMod 8) := ⟨rfl, rfl⟩

example : ((successive ≫ comparison.inv.app R).hom.app lo) (11, 8) =
    ((2, 5) : ZMod 6 × ZMod 6) ∧
    ((comparison.inv.app R ≫ direct).hom.app hi) (11, 8) =
      ((0, 3) : ZMod 8 × ZMod 8) := ⟨rfl, rfl⟩

private abbrev identityComparison := mapRingObjIdIso (C := K ⥤ Type)

example : ((identityComparison.hom.app R).hom.app (Discrete.mk 1)) (23, 9) =
    ((5, 3) : ZMod 6 × ZMod 6) ∧
    ((identityComparison.inv.app R).hom.app (Discrete.mk 3)) (23, 9) =
      ((7, 1) : ZMod 8 × ZMod 8) := ⟨rfl, rfl⟩

-- The unused neighboring stages would give different readings.
example : (swap.hom.app (Discrete.mk 0)) (23, 9) = ((4, 3) : ZMod 5 × ZMod 5) ∧
    (swap.hom.app (Discrete.mk 2)) (23, 9) = ((2, 2) : ZMod 7 × ZMod 7) := ⟨rfl, rfl⟩

example : direct ≫ comparison.hom.app R = comparison.hom.app R ≫ successive :=
  comparison.hom.naturality swap

end RingFunctorCoherenceTests
