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
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Two actual simplex degeneracies with a lifted coefficient

For ZMod 6 and its coefficient module lifted to Type 1, the composite
of the two zeroth simplex surjections sends the degree-zero coefficient
two to the degree-two word with two units. Tensor multiplication detects
the nonzero coefficient two in this actual simplex-map image.

For integral polynomials, the general surjection formula sends the word X
to (1,X) under σ₀ and to (X,1) under σ₁. Evaluating the first edge at zero
and the second at one distinguishes their images.
-/

noncomputable section
open CategoryTheory
open ModuleCat.Algebra.Hochschild
open scoped TensorProduct Simplicial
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

namespace SurjectiveSimplexWordTests

private abbrev A := Polynomial ℤ
private abbrev word : Fin 1 → A := fun _ => Polynomial.X
private abbrev x := (1 : A) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ word

private def evaluation (a : ℤ) : A →ₗ[ℤ] ℤ := (Polynomial.aeval a).toLinearMap

private def read : A ⊗[ℤ] TensorPower ℤ 2 A →ₗ[ℤ] ℤ :=
  (TensorProduct.lid ℤ ℤ).toLinearMap.comp
    (TensorProduct.map (evaluation 0)
      (PiTensorProduct.lift
        ((MultilinearMap.mkPiAlgebra ℤ (Fin 2) ℤ).compLinearMap ![evaluation 0, evaluation 1])))

private lemma read_word (a : Fin 2 → A) :
    read ((1 : A) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ a) =
      Polynomial.aeval (0 : ℤ) (a 0) * Polynomial.aeval (1 : ℤ) (a 1) := by
  change (TensorProduct.lid ℤ ℤ).toLinearMap
    ((TensorProduct.map (evaluation 0)
      (PiTensorProduct.lift
        ((MultilinearMap.mkPiAlgebra ℤ (Fin 2) ℤ).compLinearMap
          ![evaluation 0, evaluation 1])))
      ((1 : A) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ a)) = _
  rw [TensorProduct.map_tmul, PiTensorProduct.lift.tprod]
  change (TensorProduct.lid ℤ ℤ)
    (evaluation 0 (1 : A) ⊗ₜ[ℤ]
      ((MultilinearMap.mkPiAlgebra ℤ (Fin 2) ℤ).compLinearMap
        ![evaluation 0, evaluation 1]) a) = _
  rw [TensorProduct.lid_tmul, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_two]
  simp [evaluation]

private lemma pullback_σ (i : Fin 2) :
    SimplexCategory.pullbackEdges (SimplexCategory.σ i) word = Fin.insertNth i (1 : A) word := by
  simpa only [Category.comp_id, SimplexCategory.pullbackEdges_id] using
    SimplexCategory.pullbackEdges_σ_comp (𝟙 ⦋1⦌) i word

private lemma pullback_zero :
    SimplexCategory.pullbackEdges (SimplexCategory.σ (0 : Fin 2)) word = ![1, Polynomial.X] := by
  rw [pullback_σ]
  funext i
  fin_cases i <;> rfl

private lemma pullback_one :
    SimplexCategory.pullbackEdges (SimplexCategory.σ (1 : Fin 2)) word = ![Polynomial.X, 1] := by
  rw [pullback_σ]
  funext i
  fin_cases i <;> rfl

private lemma image_σ (i : Fin 2) :
    (simplexMap ℤ A A (SimplexCategory.σ i)).hom x =
      (1 : A) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ
        (SimplexCategory.pullbackEdges (SimplexCategory.σ i) word) := by
  exact simplexMap_of_surjective_tprod ℤ A A (SimplexCategory.σ i)
    (SimplexCategory.epi_iff_surjective.mp inferInstance) (1 : A) word

example :
    read ((simplexMap ℤ A A (SimplexCategory.σ (0 : Fin 2))).hom x) = 1 ∧
      read ((simplexMap ℤ A A (SimplexCategory.σ (1 : Fin 2))).hom x) = 0 ∧
      (simplexMap ℤ A A (SimplexCategory.σ (0 : Fin 2))).hom x ≠
        (simplexMap ℤ A A (SimplexCategory.σ (1 : Fin 2))).hom x := by
  have h0 : read ((simplexMap ℤ A A (SimplexCategory.σ (0 : Fin 2))).hom x) = 1 := by
    rw [image_σ, pullback_zero, read_word]
    simp
  have h1 : read ((simplexMap ℤ A A (SimplexCategory.σ (1 : Fin 2))).hom x) = 0 := by
    rw [image_σ, pullback_one, read_word]
    simp
  refine ⟨h0, h1, ?_⟩
  intro h
  have bad := congrArg read h
  rw [h0, h1] at bad
  exact one_ne_zero bad

end SurjectiveSimplexWordTests
