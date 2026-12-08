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
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Reindex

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

section MatrixProducts

private abbrev matrixAt (j : K) := Matrix (Fin 2) (Fin 2) (ZMod (j.as.val + 5))

private def matrixDiagram : K ⥤ RingCat :=
  Discrete.functor fun j ↦ RingCat.of (matrixAt (Discrete.mk j))

private abbrev matrixRing := RingObjCat.ofFunctor matrixDiagram

private def moveSupport (j : K) : matrixAt j ≃+* matrixAt j :=
  Matrix.reindexRingEquiv _ (Equiv.swap 0 1)

private def matrixSwap : matrixRing ⟶ matrixRing where
  hom :=
    { app := fun j ↦ ↾fun x ↦ moveSupport j x
      naturality := by
        intro i j f
        obtain rfl : i = j := IsDiscrete.eq_of_hom f
        obtain rfl : f = 𝟙 i := Subsingleton.elim _ _
        simp }
  isRingHom := by
    let _ : RingObj matrixRing.X := matrixRing.ringObj
    exact { zero_hom := by ext j x; exact map_zero (moveSupport j)
            add_hom := by
              ext j x
              exact (moveSupport j).map_add (show matrixAt j from x.1) (show matrixAt j from x.2)
            one_hom := by ext j x; exact map_one (moveSupport j)
            mul_hom := by
              ext j x
              exact (moveSupport j).map_mul (show matrixAt j from x.1) (show matrixAt j from x.2) }

private abbrev matrixComposite := (F ⋙ G).mapRingObj.obj matrixRing
private abbrev matrixSuccessive := G.mapRingObj.obj (F.mapRingObj.obj matrixRing)
private abbrev matrixDirect := (F ⋙ G).mapRingObj.map matrixSwap
private abbrev matrixIterated := G.mapRingObj.map (F.mapRingObj.map matrixSwap)

private abbrev sourceStage (i : I) := step₁.obj (step₂.obj i)

private def unitsAt (i : I) (reverse : Bool) :
    matrixAt (sourceStage i) × matrixAt (sourceStage i) :=
  let a : matrixAt (sourceStage i) := Matrix.single 0 1 11
  let b : matrixAt (sourceStage i) := Matrix.single 1 0 1
  if reverse then (b, a) else (a, b)

private def readMatrixProduct {Q S : RingObjCat (I ⥤ Type)}
    (f : Q ⟶ S) (i : I) (a b : Q.X.obj i) : S.X.obj i :=
  f.hom.app i ((MonObj.mul (X := Q.X)).app i (a, b))

private def readComposite (f : matrixComposite ⟶ matrixSuccessive) (i : I) (reverse : Bool) :
    ZMod ((sourceStage i).as.val + 5) :=
  let p := unitsAt i reverse
  (show matrixAt (sourceStage i) from readMatrixProduct f i p.1 p.2) 1 1

private def readSuccessive (f : matrixSuccessive ⟶ matrixComposite) (i : I) (reverse : Bool) :
    ZMod ((sourceStage i).as.val + 5) :=
  let p := unitsAt i reverse
  (show matrixAt (sourceStage i) from readMatrixProduct f i p.1 p.2) 0 0

-- The composite input uses its own native multiplication before either forward path.
example :
    readComposite (matrixDirect ≫ comparison.hom.app matrixRing) lo false = 5 ∧
    readComposite (matrixDirect ≫ comparison.hom.app matrixRing) lo true = 0 ∧
    readComposite (matrixDirect ≫ comparison.hom.app matrixRing) hi false = 3 ∧
    readComposite (matrixDirect ≫ comparison.hom.app matrixRing) hi true = 0 := by
  decide

example :
    readComposite (comparison.hom.app matrixRing ≫ matrixIterated) lo false = 5 ∧
    readComposite (comparison.hom.app matrixRing ≫ matrixIterated) lo true = 0 ∧
    readComposite (comparison.hom.app matrixRing ≫ matrixIterated) hi false = 3 ∧
    readComposite (comparison.hom.app matrixRing ≫ matrixIterated) hi true = 0 := by
  decide

-- The successive input uses its own native multiplication before either inverse path.
example :
    readSuccessive (matrixIterated ≫ comparison.inv.app matrixRing) lo false = 0 ∧
    readSuccessive (matrixIterated ≫ comparison.inv.app matrixRing) lo true = 5 ∧
    readSuccessive (matrixIterated ≫ comparison.inv.app matrixRing) hi false = 0 ∧
    readSuccessive (matrixIterated ≫ comparison.inv.app matrixRing) hi true = 3 := by
  decide

example :
    readSuccessive (comparison.inv.app matrixRing ≫ matrixDirect) lo false = 0 ∧
    readSuccessive (comparison.inv.app matrixRing ≫ matrixDirect) lo true = 5 ∧
    readSuccessive (comparison.inv.app matrixRing ≫ matrixDirect) hi false = 0 ∧
    readSuccessive (comparison.inv.app matrixRing ≫ matrixDirect) hi true = 3 := by
  decide

end MatrixProducts

end RingFunctorCoherenceTests
