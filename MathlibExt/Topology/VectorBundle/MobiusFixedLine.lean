/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-! # Fixed real lines of complex reflections -/
noncomputable section
open Complex Set Function
open scoped ComplexConjugate
namespace MobiusLine

public def line (z : Circle) : Submodule ℝ ℂ where
  carrier := {v | (z : ℂ) * conj v = v}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change (z : ℂ) * conj (x + y) = _; rw [map_add, mul_add, hx, hy]
  smul_mem' r x hx := by
    change (z : ℂ) * conj (r • x) = r • x
    simp only [real_smul, map_mul, conj_ofReal]; rw [mul_left_comm, hx]

public theorem mem_line (z : Circle) (v : ℂ) : v ∈ line z ↔ (z : ℂ) * conj v = v := Iff.rfl

public theorem unit_mem (z u : Circle) : (u : ℂ) ∈ line z ↔ u ^ 2 = z := by
  rw [mem_line, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, Circle.coe_inj]
  constructor
  · intro h; simpa [sq, mul_assoc] using (congrArg (· * u) h).symm
  · rintro rfl; simp [sq, mul_assoc]

public theorem exists_unit (z : Circle) : ∃ u : Circle, u ^ 2 = z := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  exact ⟨Circle.exp (t / 2), by rw [sq, ← Circle.exp_add]; congr 1; ring⟩

private lemma mul_conj_unit (u : Circle) : (u : ℂ) * conj (u : ℂ) = 1 := by
  rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]

private lemma real_coord {z u : Circle} (hu : u ^ 2 = z) (v : line z) :
    (((v.val * conj (u : ℂ)).re : ℝ) : ℂ) = v.val * conj (u : ℂ) := by
  subst z
  obtain ⟨v, hv⟩ := v
  change (u : ℂ) ^ 2 * conj v = v at hv
  change ((v * conj (u : ℂ)).re : ℂ) = v * conj (u : ℂ)
  have h : conj (v * conj (u : ℂ)) = v * conj (u : ℂ) := by
    rw [map_mul, conj_conj]; nth_rw 2 [← hv]; symm
    calc _ = ((u : ℂ) * conj (u : ℂ)) * (conj v * (u : ℂ)) := by ring
         _ = _ := by rw [mul_conj_unit, one_mul]
  apply Complex.ext <;> simp only [ofReal_re, ofReal_im]
  have e := congrArg Complex.im h; simp only [conj_im] at e; linarith

/-- **Real coordinates on a complex reflection line.**
For a unit complex number and a chosen square root, the real fixed line of its twisted
conjugation is continuously real-linearly equivalent to the real numbers.

Source: Derived here for the twisted-line example in J. Davis and P. Kirk, *Lecture Notes
in Algebraic Topology*, Graduate Studies in Mathematics 35 (2001), §2.2, p. 31
([author PDF](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=48)). -/
public def basisAt {z : Circle} (u : Circle) (hu : u ^ 2 = z) : ℝ ≃L[ℝ] line z where
  toFun r := ⟨r • (u : ℂ), (line z).smul_mem r ((unit_mem z u).mpr hu)⟩
  invFun v := (v.val * conj (u : ℂ)).re
  map_add' r s := Subtype.ext (add_smul ..)
  map_smul' r s := Subtype.ext (mul_smul ..)
  left_inv r := by simp only [real_smul, mul_assoc, mul_conj_unit, mul_one, ofReal_re]
  right_inv v := by
    apply Subtype.ext; change _ • (u : ℂ) = _
    rw [real_smul, real_coord hu v, mul_assoc, mul_comm (conj (u : ℂ)), mul_conj_unit, mul_one]
  continuous_toFun := (continuous_id.smul continuous_const).subtype_mk _
  continuous_invFun := continuous_re.comp (continuous_subtype_val.mul continuous_const)

public theorem basisAt_apply {z : Circle} (u : Circle) (hu : u ^ 2 = z) (r : ℝ) :
    (basisAt u hu r).val = r • (u : ℂ) := by rfl

public theorem basisAt_read {z : Circle} (u : Circle) (hu : u ^ 2 = z) (v : line z) :
    (basisAt u hu).symm v = (v.val * conj (u : ℂ)).re := by rfl

public theorem line_rank (z : Circle) : Module.finrank ℝ (line z) = 1 := by
  obtain ⟨u, hu⟩ := exists_unit z
  rw [← (basisAt u hu).toLinearEquiv.finrank_eq, Module.finrank_self]

end MobiusLine
end
