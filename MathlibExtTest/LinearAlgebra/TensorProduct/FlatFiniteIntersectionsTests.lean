/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.TensorProduct.FlatFiniteIntersections
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.NormNum

/-!
# Finite intersections with polynomial coefficients

Two constraints on triples require the first coordinate to agree with the second
or the third, respectively. Over the flat, infinite-dimensional coefficient algebra
`ℚ[X]`, a diagonal has witnesses in both ranges; a triple having only its first two
coordinates equal does not come from the second inclusion or from the intersection.
-/

open scoped TensorProduct Polynomial

noncomputable section

namespace FlatFiniteIntersectionsTests

private abbrev A := ℚ × (ℚ × ℚ)
private abbrev B := Polynomial ℚ

example : Module.Flat ℚ B ∧ ¬ Module.Finite ℚ B := by
  refine ⟨inferInstance, ?_⟩
  intro h
  let _ := h
  exact Module.Finite.not_linearIndependent_of_infinite (Polynomial.basisMonomials ℚ)
    (Polynomial.basisMonomials ℚ).linearIndependent

private abbrev first : A →ₐ[ℚ] ℚ := AlgHom.fst ℚ ℚ (ℚ × ℚ)
private abbrev second : A →ₐ[ℚ] ℚ :=
  (AlgHom.fst ℚ ℚ ℚ).comp (AlgHom.snd ℚ ℚ (ℚ × ℚ))
private abbrev third : A →ₐ[ℚ] ℚ :=
  (AlgHom.snd ℚ ℚ ℚ).comp (AlgHom.snd ℚ ℚ (ℚ × ℚ))

private def constraint (i : Bool) : Subalgebra ℚ A :=
  first.equalizer (if i then third else second)

private abbrev inclusion (U : Subalgebra ℚ A) : B ⊗[ℚ] U →ₐ[B] B ⊗[ℚ] A :=
  Algebra.TensorProduct.map (AlgHom.id B B) U.val

private def point (p : A →ₐ[ℚ] ℚ) : B ⊗[ℚ] A →ₐ[B] B :=
  (Algebra.TensorProduct.rid ℚ B B).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id B B) p)

private def diagonal : A := (2, (2, 2))
private def offDiagonal : A := (2, (2, 5))
private def common : B ⊗[ℚ] A := Polynomial.X ⊗ₜ[ℚ] diagonal
private def partialTensor : B ⊗[ℚ] A := Polynomial.X ⊗ₜ[ℚ] offDiagonal

private theorem diagonal_mem (i : Bool) : diagonal ∈ constraint i := by
  cases i <;> rfl

/-- Give explicit preimages for the common tensor and evaluate its first coordinate. -/
example : (∀ i, common ∈ (inclusion (constraint i)).range) ∧
    common ∈ (inclusion (⨅ i, constraint i)).range ∧
    Polynomial.eval 3 (point first common) = 6 := by
  refine ⟨fun i ↦ ⟨Polynomial.X ⊗ₜ[ℚ] ⟨diagonal, diagonal_mem i⟩, rfl⟩,
    ⟨Polynomial.X ⊗ₜ[ℚ] ⟨diagonal, Algebra.mem_iInf.mpr diagonal_mem⟩, rfl⟩, ?_⟩
  change Polynomial.eval 3 ((2 : ℚ) • (Polynomial.X : B)) = 6
  norm_num [Polynomial.eval_smul]

private theorem reads_equal (U : Subalgebra ℚ A) (hU : ∀ a ∈ U, first a = third a)
    (z : B ⊗[ℚ] U) : point first (inclusion U z) = point third (inclusion U z) := by
  induction z using TensorProduct.inductionOn with
  | tmul b a => exact congrArg (fun x : ℚ ↦ x • b) (hU a.val a.property)
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem not_in_range (U : Subalgebra ℚ A) (hU : ∀ a ∈ U, first a = third a)
    (hfirst : Polynomial.eval 3 (point first partialTensor) = 6)
    (hthird : Polynomial.eval 3 (point third partialTensor) = 15) :
    partialTensor ∉ (inclusion U).range := by
  rintro ⟨z, hz⟩
  have h := congrArg (Polynomial.eval 3) (reads_equal U hU z)
  change inclusion U z = partialTensor at hz
  rw [hz, hfirst, hthird] at h
  norm_num at h

/-- An actual tensor in one constraint image has two unequal readings, excludes the
other constraint image, and witnesses that the extended intersection is proper. -/
example : partialTensor ∈ (inclusion (constraint false)).range ∧
    Polynomial.eval 3 (point first partialTensor) = 6 ∧
    Polynomial.eval 3 (point third partialTensor) = 15 ∧
    partialTensor ∉ (inclusion (constraint true)).range ∧
    partialTensor ∉ (inclusion (⨅ i, constraint i)).range := by
  have hfirst : Polynomial.eval 3 (point first partialTensor) = 6 := by
    change Polynomial.eval 3 ((2 : ℚ) • (Polynomial.X : B)) = 6
    norm_num [Polynomial.eval_smul]
  have hthird : Polynomial.eval 3 (point third partialTensor) = 15 := by
    change Polynomial.eval 3 ((5 : ℚ) • (Polynomial.X : B)) = 15
    norm_num [Polynomial.eval_smul]
  exact ⟨⟨Polynomial.X ⊗ₜ[ℚ] ⟨offDiagonal, rfl⟩, rfl⟩, hfirst, hthird,
    not_in_range (constraint true) (fun _ ha ↦ ha) hfirst hthird,
    not_in_range (⨅ i, constraint i) (fun _ ha ↦ Algebra.mem_iInf.mp ha true) hfirst hthird⟩

private def emptyFamily (i : Fin 0) : Subalgebra ℚ A := i.elim0

private def emptyPreimage : B ⊗[ℚ] (⨅ i, emptyFamily i : Subalgebra ℚ A) :=
  Polynomial.X ⊗ₜ[ℚ] ⟨offDiagonal, Algebra.mem_iInf.mpr fun i ↦ i.elim0⟩

/-- The empty family imposes no coordinate equalities on the off-diagonal tensor. -/
example : ∃ z : B ⊗[ℚ] (⨅ i, emptyFamily i : Subalgebra ℚ A),
    inclusion (⨅ i, emptyFamily i) z = partialTensor ∧
    Polynomial.eval 3 (point first (inclusion (⨅ i, emptyFamily i) z)) = 6 ∧
    Polynomial.eval 3 (point third (inclusion (⨅ i, emptyFamily i) z)) = 15 := by
  refine ⟨emptyPreimage, rfl, ?_, ?_⟩
  · change Polynomial.eval 3 ((2 : ℚ) • (Polynomial.X : B)) = 6
    norm_num [Polynomial.eval_smul]
  · change Polynomial.eval 3 ((5 : ℚ) • (Polynomial.X : B)) = 15
    norm_num [Polynomial.eval_smul]

example : (inclusion (⨅ i, constraint i)).range = ⨅ i, (inclusion (constraint i)).range :=
  Subalgebra.range_tensorProduct_map_iInf_of_flat constraint

end FlatFiniteIntersectionsTests
