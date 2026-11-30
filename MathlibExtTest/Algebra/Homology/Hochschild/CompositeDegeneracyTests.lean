/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.Hochschild.SimplexCoordinates
import Mathlib.Algebra.Module.ULift
import Mathlib.Algebra.Group.Action.Opposite
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Two actual simplex degeneracies with a lifted coefficient

For ZMod 6 and its coefficient module lifted to Type 1, the composite
of the two zeroth simplex surjections sends the degree-zero coefficient
two to the degree-two word with two units. Tensor multiplication detects
the nonzero coefficient two in this actual simplex-map image.
-/

noncomputable section
open CategoryTheory
open ModuleCat.Algebra.Hochschild
open scoped TensorProduct
namespace CompositeDegeneracyTests
private abbrev R := ZMod 6
private abbrev U := ULift.{1} R
private abbrev empty : Fin 0 → R := Fin.elim0
private abbrev x0 := (ULift.up (2 : R) : U) ⊗ₜ[R] PiTensorProduct.tprod R empty
private abbrev x2 := (ULift.up (2 : R) : U) ⊗ₜ[R]
  PiTensorProduct.tprod R (fun _ : Fin 2 => (1 : R))
private abbrev f :=
  (SimplexCategory.σ (0 : Fin 2)) ≫ (SimplexCategory.σ (0 : Fin 1))
private abbrev d0 : U ⊗[R] TensorPower R 0 R →ₗ[R] U ⊗[R] TensorPower R 1 R :=
  (degeneracy R R U 0 (0 : Fin 1)).hom
private abbrev d1 : U ⊗[R] TensorPower R 1 R →ₗ[R] U ⊗[R] TensorPower R 2 R :=
  (degeneracy R R U 1 (0 : Fin 2)).hom
private lemma value : (simplexMap R R U f).hom x0 = x2 := by
  have h0 : hochschildInsertOne (0 : Fin 1) empty = fun _ : Fin 1 => (1 : R) := by
    funext i
    fin_cases i
    rfl
  have h1 : hochschildInsertOne (0 : Fin 2) (fun _ : Fin 1 => (1 : R)) =
      fun _ : Fin 2 => (1 : R) := by
    funext i
    fin_cases i <;> rfl
  have hcomp := simplexMap_comp R R U
    (SimplexCategory.σ (0 : Fin 2)) (SimplexCategory.σ (0 : Fin 1))
  rw [simplexMap_σ, simplexMap_σ] at hcomp
  have hlinear : (simplexMap R R U f).hom = d1.comp d0 := by
    have hraw := congrArg
      (fun α : ModuleCat.of R (U ⊗[R] TensorPower R 0 R) ⟶
        ModuleCat.of R (U ⊗[R] TensorPower R 2 R) => α.hom) hcomp
    simpa only [ModuleCat.hom_comp] using hraw
  have h : (simplexMap R R U f).hom x0 = d1 (d0 x0) := by
    simpa only [LinearMap.comp_apply] using DFunLike.congr_fun hlinear x0
  have hd0 : d0 x0 = (ULift.up (2 : R) : U) ⊗ₜ[R]
      PiTensorProduct.tprod R (fun _ : Fin 1 => (1 : R)) := by
    simpa only [h0] using degeneracy_tprod R R U 0 (0 : Fin 1) (ULift.up 2 : U) empty
  have hd1 : d1 ((ULift.up (2 : R) : U) ⊗ₜ[R]
      PiTensorProduct.tprod R (fun _ : Fin 1 => (1 : R))) = x2 := by
    simpa only [h1] using degeneracy_tprod R R U 1 (0 : Fin 2)
      (ULift.up 2 : U) (fun _ : Fin 1 => (1 : R))
  rw [hd0, hd1] at h
  exact h
private def read : U ⊗[R] TensorPower R 2 R →ₗ[R] R :=
  (TensorProduct.lid R R).toLinearMap.comp
    (TensorProduct.map (ULift.moduleEquiv : U ≃ₗ[R] R).toLinearMap
      (PiTensorProduct.lift (MultilinearMap.mkPiAlgebra R (Fin 2) R)))
example :
    read ((simplexMap R R U f).hom x0) = (2 : R) ∧
      (simplexMap R R U f).hom x0 ≠ 0 := by
  have hv : read ((simplexMap R R U f).hom x0) = (2 : R) := by
    rw [value]
    simp [read, LinearMap.comp_apply, TensorProduct.map_tmul,
      PiTensorProduct.lift.tprod, TensorProduct.lid_tmul]
  refine ⟨hv, ?_⟩
  intro h
  have bad := congrArg read h
  rw [hv, map_zero] at bad
  exact (by decide : (2 : ZMod 6) ≠ 0) bad
end CompositeDegeneracyTests
