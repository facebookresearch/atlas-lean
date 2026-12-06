/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.Hochschild.SymmetricAlgebraComplex
import MathlibExt.Algebra.Homology.Hochschild.CoefficientMapFunctoriality
import Mathlib.Algebra.Module.ULift
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Nonzero proper-shuffle classes and scalar chain actions

For k=A=ZMod 6 and U=ULift k in Type 1, no both-positive shuffle relation occurs
in degree one. The actual A-linear projection therefore retains the nonzero classes
of 2⊗1 and 3⊗1. The coefficient scalar chain maps two then three send 1⊗1 to zero.
-/

noncomputable section
open CategoryTheory
open scoped TensorProduct

namespace ProperShuffleCoefficientActionTests

private abbrev R := ZMod 6
private abbrev U := ULift.{1} R
private abbrev T := U ⊗[R] TensorPower R 1 R

private def x (a : R) : T :=
  (ULift.up a : U) ⊗ₜ[R] PiTensorProduct.tprod R (fun _ : Fin 1 => (1 : R))

private def readRaw : T →ₗ[R] R :=
  (TensorProduct.lid R R).toLinearMap.comp
    (TensorProduct.map (ULift.moduleEquiv : U ≃ₗ[R] R).toLinearMap
      (PiTensorProduct.lift (MultilinearMap.mkPiAlgebra R (Fin 1) R)))

private theorem read_x (a : R) : readRaw (x a) = a := by
  unfold readRaw x
  rw [LinearMap.comp_apply, TensorProduct.map_tmul, PiTensorProduct.lift.tprod]
  change TensorProduct.lid R R (a ⊗ₜ[R] (∏ i : Fin 1, (1 : R))) = a
  rw [Fin.prod_univ_one, TensorProduct.lid_tmul]
  simp

private def projection :
    T →ₗ[R] T ⧸ ModuleCat.Algebra.Hochschild.Symmetric.algebraPositiveRelations R R U 1 :=
  ((ModuleCat.Algebra.Hochschild.Symmetric.algebraRawPositiveProjection R R U).f 1).hom

private theorem projection_mk (a : R) :
    projection (x a) =
      (ModuleCat.Algebra.Hochschild.Symmetric.algebraPositiveRelations R R U 1).mkQ
        (x a) := rfl

private theorem projected_nonzero (a : R) (ha : a ≠ 0) : projection (x a) ≠ 0 := by
  intro h
  rw [projection_mk, Submodule.mkQ_apply] at h
  have hm := (Submodule.Quotient.mk_eq_zero
    (p := ModuleCat.Algebra.Hochschild.Symmetric.algebraPositiveRelations R R U 1)).1 h
  rw [ModuleCat.Algebra.Hochschild.Symmetric.algebraPositiveRelations_low R R U 1
    (by decide)] at hm
  have hz : x a = 0 := (Submodule.mem_bot R).1 hm
  have e := congrArg readRaw hz
  rw [read_x, map_zero] at e
  exact ha e

example : projection (x (2 : R)) ≠ 0 ∧ projection (x (3 : R)) ≠ 0 := by
  constructor
  · exact projected_nonzero 2 (by decide)
  · exact projected_nonzero 3 (by decide)

example :
    ((ModuleCat.Algebra.Hochschild.Symmetric.scalarChainMap R R U (2 : R) ≫
      ModuleCat.Algebra.Hochschild.Symmetric.scalarChainMap R R U (3 : R)).f 1).hom
        (x 1) = 0 := by
  let s (a : R) : T →ₗ[R] T :=
    ((ModuleCat.Algebra.Hochschild.Symmetric.scalarChainMap R R U a).f 1).hom
  have hs (a b : R) : s a (x b) = x (a * b) :=
    (ModuleCat.Algebra.Hochschild.Symmetric.scalarChainMap_f_tprod R R U a 1
      (ULift.up b : U) (fun _ : Fin 1 => (1 : R))).trans (by rfl)
  change s 3 (s 2 (x 1)) = 0
  rw [hs, hs]
  have hz : (3 : R) * (2 * 1) = 0 := by
    change (3 : ZMod 6) * (2 * 1) = 0
    decide
  rw [hz]
  change (0 : U) ⊗ₜ[R] PiTensorProduct.tprod R (fun _ : Fin 1 => (1 : R)) = 0
  simp only [TensorProduct.zero_tmul]

end ProperShuffleCoefficientActionTests
