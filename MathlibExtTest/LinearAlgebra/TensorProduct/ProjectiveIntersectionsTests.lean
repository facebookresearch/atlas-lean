/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.TensorProduct.ProjectiveIntersections
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.NormNum

/-!
# Infinitely many constraints with polynomial coefficients

For each `i : ℕ` impose equality of the scalar values at `0` and `i`. The coefficient
algebra `ℚ[X]` is projective and not finite over `ℚ`. A constant scalar function has
witnesses in all the tensor images; a spike at `7` fails both the seventh constraint
and the intersection after scalar extension.
-/

open scoped TensorProduct Polynomial

noncomputable section

namespace ProjectiveIntersectionsTests

private abbrev A := ℕ → ℚ
private abbrev B := Polynomial ℚ

example : Module.Projective ℚ B ∧ ¬ Module.Finite ℚ B := by
  refine ⟨inferInstance, ?_⟩
  intro h
  let _ := h
  exact Module.Finite.not_linearIndependent_of_infinite (Polynomial.basisMonomials ℚ)
    (Polynomial.basisMonomials ℚ).linearIndependent

private abbrev coord (i : ℕ) : A →ₐ[ℚ] ℚ := Pi.evalAlgHom ℚ (fun _ : ℕ ↦ ℚ) i
private def constraint (i : ℕ) : Subalgebra ℚ A := (coord 0).equalizer (coord i)
private abbrev common : Subalgebra ℚ A := ⨅ i, constraint i

private abbrev inclusion (S : Subalgebra ℚ A) : B ⊗[ℚ] S →ₐ[B] B ⊗[ℚ] A :=
  Algebra.TensorProduct.map (AlgHom.id B B) S.val

private def readAt (i : ℕ) : B ⊗[ℚ] A →ₐ[B] B :=
  (Algebra.TensorProduct.rid ℚ B B).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id B B) (coord i))

private def constant (c : ℚ) : A := fun _ ↦ c

private abbrev x : B := Polynomial.X
private def marker : B ⊗[ℚ] A := x ⊗ₜ[ℚ] constant 2 + (x ^ 2) ⊗ₜ[ℚ] constant 1

private def commonWitness : B ⊗[ℚ] common :=
  x ⊗ₜ[ℚ] ⟨constant 2, Algebra.mem_iInf.mpr fun _ ↦ rfl⟩ +
    (x ^ 2) ⊗ₜ[ℚ] ⟨constant 1, Algebra.mem_iInf.mpr fun _ ↦ rfl⟩

private def individualWitness (i : ℕ) : B ⊗[ℚ] constraint i :=
  ((2 : ℚ) • x + x ^ 2) ⊗ₜ[ℚ] ⟨constant 1, rfl⟩

/-- The sum of two pure tensors in the common source reads fifteen at both points. -/
example : inclusion common commonWitness = marker ∧
    Polynomial.eval 3 (readAt 0 (inclusion common commonWitness)) = 15 ∧
    Polynomial.eval 3 (readAt 7 (inclusion common commonWitness)) = 15 := by
  have readCommon (i : ℕ) : Polynomial.eval 3 (readAt i (inclusion common commonWitness)) =
      15 := by
    rw [commonWitness, map_add, map_add]
    change Polynomial.eval 3 ((2 : ℚ) • x + (1 : ℚ) • x ^ 2) = 15
    norm_num [Polynomial.eval_smul, Polynomial.eval_add, Polynomial.eval_pow]
  exact ⟨map_add (inclusion common) _ _, readCommon 0, readCommon 7⟩

/-- In every individual source, a single pure tensor gives the same image and its
coordinates can be read without using the common-source computation. -/
example (i : ℕ) : inclusion (constraint i) (individualWitness i) = marker ∧
    Polynomial.eval 3 (readAt i (inclusion (constraint i) (individualWitness i))) = 15 := by
  constructor
  · change ((2 : ℚ) • x + x ^ 2) ⊗ₜ[ℚ] constant 1 = marker
    have h : (2 : ℚ) • constant 1 = constant 2 := by
      funext i
      change (2 : ℚ) * 1 = 2
      exact mul_one _
    rw [TensorProduct.add_tmul, TensorProduct.smul_tmul, h]
    rfl
  · change Polynomial.eval 3 ((1 : ℚ) • ((2 : ℚ) • x + x ^ 2)) = 15
    norm_num [Polynomial.eval_smul, Polynomial.eval_add, Polynomial.eval_pow]

private def spike : A := fun i ↦ if i = 7 then 5 else 0
private def excluded : B ⊗[ℚ] A := x ⊗ₜ[ℚ] spike

private theorem equal_reads (S : Subalgebra ℚ A) (hs : ∀ f ∈ S, f 0 = f 7)
    (z : B ⊗[ℚ] S) : readAt 0 (inclusion S z) = readAt 7 (inclusion S z) := by
  induction z using TensorProduct.inductionOn with
  | tmul b f => exact congrArg (fun q : ℚ ↦ q • b) (hs f.val f.property)
  | add y z hy hz => simp only [map_add, hy, hz]

/-- The point maps detect the spike without the intersection comparison. -/
example : Polynomial.eval 3 (readAt 0 excluded) = 0 ∧
    Polynomial.eval 3 (readAt 7 excluded) = 15 ∧
    excluded ∉ (inclusion (constraint 7)).range ∧ excluded ∉ (inclusion common).range := by
  have hzero : Polynomial.eval 3 (readAt 0 excluded) = 0 := by
    change Polynomial.eval 3 ((0 : ℚ) • x) = 0
    simp
  have hseven : Polynomial.eval 3 (readAt 7 excluded) = 15 := by
    change Polynomial.eval 3 ((5 : ℚ) • x) = 15
    norm_num [Polynomial.eval_smul]
  have hrange (S : Subalgebra ℚ A) (hs : ∀ f ∈ S, f 0 = f 7) :
      excluded ∉ (inclusion S).range := by
    rintro ⟨z, hz⟩
    have h := congrArg (Polynomial.eval 3) (equal_reads S hs z)
    change inclusion S z = excluded at hz
    rw [hz, hzero, hseven] at h
    norm_num at h
  exact ⟨hzero, hseven, hrange (constraint 7) (fun _ hf ↦ hf),
    hrange common (fun _ hf ↦ Algebra.mem_iInf.mp hf 7)⟩

example : (inclusion common).range = ⨅ i, (inclusion (constraint i)).range :=
  Subalgebra.range_tensorProduct_map_iInf_of_projective constraint

private def emptyFamily (i : Fin 0) : Subalgebra ℚ A := i.elim0
private abbrev emptyIntersection : Subalgebra ℚ A := ⨅ i, emptyFamily i

private def emptyWitness : B ⊗[ℚ] emptyIntersection :=
  x ⊗ₜ[ℚ] ⟨spike, Algebra.mem_iInf.mpr fun i ↦ i.elim0⟩

/-- The empty intersection admits the spike without imposing any coordinate equality. -/
example : inclusion emptyIntersection emptyWitness = excluded ∧
    Polynomial.eval 3 (readAt 0 (inclusion emptyIntersection emptyWitness)) = 0 ∧
    Polynomial.eval 3 (readAt 7 (inclusion emptyIntersection emptyWitness)) = 15 := by
  refine ⟨rfl, ?_, ?_⟩
  · change Polynomial.eval 3 ((0 : ℚ) • x) = 0
    simp
  · change Polynomial.eval 3 ((5 : ℚ) • x) = 15
    norm_num [Polynomial.eval_smul]

private abbrev Block (i : ℕ) := Fin (i + 1) → ℚ

private def linearPart (i : ℕ) : Block i := fun _ ↦ if i = 0 then 2 else 5
private def quadraticPart (i : ℕ) : Block i := fun _ ↦ if i = 0 then 1 else 2

private def productInput : B ⊗[ℚ] (∀ i, Block i) :=
  x ⊗ₜ[ℚ] linearPart + (x ^ 2) ⊗ₜ[ℚ] quadraticPart

private abbrev productMap := TensorProduct.piRightHom ℚ ℚ B Block

private def readBlock (i : ℕ) : B ⊗[ℚ] Block i →ₗ[ℚ] B :=
  (TensorProduct.rid ℚ B).toLinearMap.comp ((LinearMap.proj (0 : Fin (i + 1))).lTensor B)

/-- The infinite product comparison gives different values from two monomial contributions. -/
example : Polynomial.eval 3 (readBlock 0 (productMap productInput 0)) = 15 ∧
    Polynomial.eval 3 (readBlock 7 (productMap productInput 7)) = 33 := by
  constructor
  · simp only [productInput, map_add, Pi.add_apply, TensorProduct.piRightHom_tmul]
    change Polynomial.eval 3 ((2 : ℚ) • x + (1 : ℚ) • x ^ 2) = 15
    norm_num [Polynomial.eval_smul, Polynomial.eval_add, Polynomial.eval_pow]
  · simp only [productInput, map_add, Pi.add_apply, TensorProduct.piRightHom_tmul]
    change Polynomial.eval 3 ((5 : ℚ) • x + (2 : ℚ) • x ^ 2) = 33
    norm_num [Polynomial.eval_smul, Polynomial.eval_add, Polynomial.eval_pow]

/-- The specified family of block tensors determines the input uniquely. -/
example (z : B ⊗[ℚ] (∀ i, Block i))
    (h : ∀ i, productMap z i = x ⊗ₜ[ℚ] linearPart i + (x ^ 2) ⊗ₜ[ℚ] quadraticPart i) :
    z = productInput := by
  apply TensorProduct.piRightHom_injective_of_projective Block B
  funext i
  simpa only [productInput, map_add, Pi.add_apply, TensorProduct.piRightHom_tmul] using h i

end ProjectiveIntersectionsTests
