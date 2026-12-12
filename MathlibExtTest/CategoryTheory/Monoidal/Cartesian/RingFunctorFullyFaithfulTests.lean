/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.RingFunctorFullyFaithful
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Constant diagrams on a connected shape give a fully faithful transport of matrix rings.
Two permutation conjugations preserve multiplication in its original order. -/

noncomputable section

open CategoryTheory Functor Limits

namespace RingFunctorFullyFaithfulTests

private abbrev J := WalkingParallelPair
private abbrev F : Type ⥤ (J ⥤ Type) := Functor.const J

private local instance : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _

private def carrierFF : F.FullyFaithful where
  preimage f := f.app WalkingParallelPair.zero
  map_preimage f := by
    apply NatTrans.ext
    funext j
    exact nat_trans_from_is_connected f WalkingParallelPair.zero j
  preimage_map _ := rfl

-- A diagram with different cardinalities at its two vertices cannot be constant up to isomorphism.
private def nonconstant : J ⥤ Type :=
  parallelPair (↾fun _ : PUnit ↦ false) (↾fun _ : PUnit ↦ true)

example (X : Type) : IsEmpty (F.obj X ≅ nonconstant) := ⟨fun e ↦ by
  have inj := ((isIso_iff_bijective (e.app WalkingParallelPair.zero).hom).1 inferInstance).1
  have h : Subsingleton X := ⟨fun x y ↦ inj (by apply Subsingleton.elim (α := PUnit))⟩
  have hs := ((isIso_iff_bijective (e.app WalkingParallelPair.one).hom).1 inferInstance).2
  obtain ⟨x, hx⟩ := hs false
  obtain ⟨y, hy⟩ := hs true
  exact Bool.false_ne_true (hx.symm.trans ((congrArg
    (fun z : X ↦ (e.app WalkingParallelPair.one).hom z) (h.elim x y)).trans hy))⟩

attribute [local instance] PointwiseRingTest.typeRingObj

private abbrev A := Matrix (Fin 3) (Fin 3) ℤ
private abbrev R : RingObjCat Type := RingObjCat.mk (A : Type)
private abbrev S := F.mapRingObj.obj R
private abbrev U : A := Matrix.single 0 1 2
private abbrev V : A := Matrix.single 1 0 3

private abbrev perm (i : Fin 3) := Matrix.reindexRingEquiv ℤ (Equiv.swap (0 : Fin 3) i)

private def conjugation (i : Fin 3) : R ⟶ R where
  hom := ↾fun M ↦ perm i M
  isRingHom :=
    { zero_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ map_zero (perm i)
      one_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ map_one (perm i)
      add_hom := ConcreteCategory.hom_ext _ _ fun p ↦ map_add (perm i) p.1 p.2
      mul_hom := ConcreteCategory.hom_ext _ _ fun p ↦ map_mul (perm i) p.1 p.2 }

private def supplied : S ⟶ S where
  hom :=
    { app := fun _ ↦ ↾fun M ↦ perm 1 M
      naturality := by intros; simp }
  isRingHom := (F.mapRingObj.map (conjugation 1)).isRingHom

private abbrev preimage := carrierFF.mapRingObj.preimage supplied
private abbrev mapped := F.mapRingObj.map (conjugation 2)

example : (U * V) 0 0 ≠ (V * U) 0 0 := by
  simp [Matrix.mul_apply, Matrix.single_apply]

example : preimage.hom (U * V) 1 1 = 6 ∧ preimage.hom (V * U) 1 1 = 0 := by
  change (U * V) 0 0 = 6 ∧ (V * U) 0 0 = 0
  simp [Matrix.mul_apply, Matrix.single_apply]

example : mapped.hom.app WalkingParallelPair.one (U * V) 2 2 = 6 ∧
    mapped.hom.app WalkingParallelPair.one (V * U) 2 2 = 0 := by
  change (U * V) 0 0 = 6 ∧ (V * U) 0 0 = 0
  simp [Matrix.mul_apply, Matrix.single_apply]

example : preimage.hom (U * V) 1 1 ≠ mapped.hom.app WalkingParallelPair.one (U * V) 1 1 := by
  change (U * V) 0 0 ≠ (U * V) 1 1
  simp [Matrix.mul_apply, Matrix.single_apply]

example : F.mapRingObj.map preimage = supplied := carrierFF.mapRingObj.map_preimage supplied

end RingFunctorFullyFaithfulTests
