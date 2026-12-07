/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.TensorProduct.TensorProductProductFinitePresentation
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-! A torsion module admits unique preimages; an augmentation module on infinitely
many polynomial variables has a nonzero native tensor killed by all projections. -/

open scoped TensorProduct

noncomputable section

namespace TensorProductProductFinitePresentationTests

private abbrev Z := ZMod 5
private abbrev cyclic := TensorProduct.piRightHom ℤ ℤ Z (fun _ : ℕ ↦ ℤ)

private def weights (i : ℕ) : ℤ := if i = 0 then 1 else 3
private def supplied : Z ⊗[ℤ] (ℕ → ℤ) := (1 : Z) ⊗ₜ[ℤ] weights
private def prescribed (i : ℕ) : Z ⊗[ℤ] ℤ :=
  (TensorProduct.rid ℤ Z).symm (weights i : Z)

example : (1 : Z) ≠ 0 ∧ (5 : ℤ) • (1 : Z) = 0 := by decide

private theorem directCyclic : cyclic supplied = prescribed := by
  funext i
  apply (TensorProduct.rid ℤ Z).injective
  rw [supplied, TensorProduct.piRightHom_tmul, TensorProduct.rid_tmul, prescribed,
    LinearEquiv.apply_symm_apply, zsmul_eq_mul, mul_one]

example : TensorProduct.rid ℤ Z (cyclic supplied 0) = 1 ∧
    TensorProduct.rid ℤ Z (cyclic supplied 1) = 3 := by
  simp only [supplied, TensorProduct.piRightHom_tmul, TensorProduct.rid_tmul]
  decide

private theorem cyclic_repr (x : Z ⊗[ℤ] (ℕ → ℤ)) :
    ∃ a : ℕ → ℤ, (1 : Z) ⊗ₜ[ℤ] a = x := by
  induction x with
  | tmul z a =>
    obtain ⟨r, rfl⟩ := ZMod.intCast_surjective z
    refine ⟨r • a, ?_⟩
    rw [← TensorProduct.smul_tmul, zsmul_eq_mul, mul_one]
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [TensorProduct.tmul_add, ha, hb]⟩

-- Uniqueness follows on the actual tensors from componentwise divisibility by five.
example : ∃! x, cyclic x = prescribed := by
  refine ⟨supplied, directCyclic, fun x hx ↦ ?_⟩
  obtain ⟨a, rfl⟩ := cyclic_repr x
  have hp (i : ℕ) : (5 : ℤ) ∣ a i - weights i := by
    have he := congrArg (fun y : ∀ i : ℕ, Z ⊗[ℤ] ℤ ↦ TensorProduct.rid ℤ Z (y i)) hx
    simp only [TensorProduct.piRightHom_tmul, TensorProduct.rid_tmul, prescribed,
      LinearEquiv.apply_symm_apply, zsmul_eq_mul, mul_one] at he
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by rw [Int.cast_sub, he, sub_self])
  choose b hb using hp
  have hd : a - weights = (5 : ℤ) • b := by
    funext i
    exact hb i
  apply sub_eq_zero.mp
  change (1 : Z) ⊗ₜ[ℤ] a - (1 : Z) ⊗ₜ[ℤ] weights = 0
  rw [← TensorProduct.tmul_sub, hd, ← TensorProduct.smul_tmul,
    show (5 : ℤ) • (1 : Z) = 0 by decide, TensorProduct.zero_tmul]

example : Function.Bijective cyclic := by
  let _ : Module.FinitePresentation ℤ Z := Module.finitePresentation_of_finite ℤ Z
  exact TensorProduct.bijective_piRightHom_of_finitePresentation _

private abbrev A := MvPolynomial ℕ ℚ
private def augment : A →+* ℚ := MvPolynomial.eval fun _ ↦ 0
private local instance : Algebra A ℚ := augment.toAlgebra
private abbrev aug := Algebra.linearMap A ℚ
private abbrev relations := LinearMap.ker aug
private def variableFamily : ℕ → A := MvPolynomial.X
private def marker : ℚ ⊗[A] (ℕ → A) := (1 : ℚ) ⊗ₜ[A] variableFamily
private abbrev compare := TensorProduct.piRightHom A A ℚ (fun _ : ℕ ↦ A)

private theorem augX (i : ℕ) : aug (variableFamily i) = 0 :=
  MvPolynomial.eval_X (f := fun _ : ℕ ↦ 0) i

private theorem compare_marker : compare marker = 0 := by
  funext i
  simp only [marker, TensorProduct.piRightHom_tmul, Pi.zero_apply]
  apply (TensorProduct.rid A ℚ).injective
  simp only [TensorProduct.rid_tmul, map_zero, Algebra.smul_def, mul_one]
  exact augX i

/-- The marker itself is nonzero, as any kernel lift uses only finitely many variables. -/
private theorem marker_ne_zero : marker ≠ 0 := by
  classical
  intro hz
  have hsurj : Function.Surjective aug := fun q ↦
    ⟨MvPolynomial.C q, MvPolynomial.eval_C (f := fun _ : ℕ ↦ 0) q⟩
  have hip : aug.rTensor (ℕ → A) ((1 : A) ⊗ₜ[A] variableFamily) = 0 := by
    rw [LinearMap.rTensor_tmul, show aug (1 : A) = 1 from map_one augment]
    exact hz
  obtain ⟨x, hx⟩ := ((rTensor_exact (ℕ → A) aug.exact_subtype_ker_map hsurj) _).mp hip
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset x
  let used := s.biUnion (fun p ↦ p.1.val.vars)
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset used
  have he := congrArg (fun z : A ⊗[A] (ℕ → A) ↦ TensorProduct.rid A A
    (TensorProduct.piRightHom A A A (fun _ : ℕ ↦ A) z j)) hx
  rw [hs] at he
  simp only [map_sum, Finset.sum_apply, LinearMap.rTensor_tmul, TensorProduct.piRightHom_tmul,
    TensorProduct.rid_tmul, smul_eq_mul, mul_one] at he
  let probe : A →+* ℚ := MvPolynomial.eval (fun i ↦ if i = j then 1 else 0)
  have hzero (p : relations × (ℕ → A)) (hp : p ∈ s) : probe p.1.val = 0 := by
    have hsame : probe p.1.val = augment p.1.val :=
      MvPolynomial.eval₂Hom_congr' rfl (fun i hi _ ↦ by
        have hij : i ≠ j := fun hij ↦ hj (Finset.mem_biUnion.mpr ⟨p, hp, hij ▸ hi⟩)
        exact ite_eq_right hij) rfl
    exact hsame.trans p.1.property
  have hr := congrArg probe he
  simp only [map_sum, map_mul, Submodule.coe_subtype] at hr
  have hsum : (∑ p ∈ s, probe (p.2 j) * probe p.1.val) = 0 :=
    Finset.sum_eq_zero fun p hp ↦ by rw [hzero p hp, mul_zero]
  rw [hsum] at hr
  change 0 = probe (variableFamily j) at hr
  have hval : probe (variableFamily j) = 1 :=
    (MvPolynomial.eval_X (f := fun i : ℕ ↦ if i = j then (1 : ℚ) else 0) j).trans (ite_eq_left rfl)
  rw [hval] at hr
  exact zero_ne_one hr

example : ¬ Module.FinitePresentation A ℚ := by
  intro h
  let _ := h
  have hi := (TensorProduct.bijective_piRightHom_of_finitePresentation (R := A) (U := ℚ)
    (fun _ : ℕ ↦ A)).injective
  exact marker_ne_zero (hi (compare_marker.trans (map_zero compare).symm))

end TensorProductProductFinitePresentationTests
