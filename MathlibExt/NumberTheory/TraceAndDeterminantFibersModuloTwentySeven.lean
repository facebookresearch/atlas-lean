/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib

/-! # Trace and determinant fibers modulo twenty-seven -/

namespace MetaMathlibExt

open Finset

private abbrev R := ZMod 27
private abbrev Mat := Matrix (Fin 2) (Fin 2) R
private abbrev Fiber (t d : R) := {A : Mat // A.trace = t ∧ A.det = d}
private abbrev Triple (t d : R) := Σ a : R, {bc : R × R // bc.1 * bc.2 = a * (t - a) - d}

private def equivC (t d : R) : Fiber t d ≃ Triple t d where
  toFun A := ⟨A.1 0 0, (A.1 0 1, A.1 1 0), by
    obtain ⟨ht, hd⟩ := A.2
    simp only [Matrix.trace_fin_two] at ht
    simp only [Matrix.det_fin_two] at hd
    have he : t - A.1 0 0 = A.1 1 1 := by linear_combination -ht
    rw [he]; change _ * _ = _; linear_combination -hd⟩
  invFun z := ⟨!![z.1, z.2.1.1; z.2.1.2, t - z.1], by
    constructor
    · simp [Matrix.trace_fin_two]
    · simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [z.2.2]; ring⟩
  left_inv A := by
    apply Subtype.ext; ext i j
    have h := A.2.1
    simp only [Matrix.trace_fin_two] at h
    fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply, ← h]
  right_inv z := by rcases z with ⟨a, ⟨⟨b, c⟩, h⟩⟩; rfl

private def bc (v : R) : ℕ := Fintype.card {u : R × R // u.1 * u.2 = v}

private theorem countEq (t d : R) :
    Fintype.card (Fiber t d) = ∑ a : R, bc (a * (t - a) - d) := by
  rw [Fintype.card_congr (equivC t d), Fintype.card_sigma]
  rfl

private def bVal (v : R) : ℕ :=
  if v.val % 3 ≠ 0 then 18 else if v.val % 9 ≠ 0 then 36 else if v = 0 then 81 else 54

private theorem bcVal : ∀ v : R, bc v = bVal v := by decide +kernel

private def cl (t d : R) : Fin 6 :=
  let z := (t * t - 4 * d).val
  if z % 3 = 1 then 0 else if z % 3 = 2 then 1 else if z % 9 ≠ 0 then 2
  else if z = 9 then 3 else if z = 18 then 4 else 5

private theorem sizeC (t d : R) (h : d.val % 3 ≠ 0) :
    Fintype.card (Fiber t d) = ![972, 486, 648, 972, 810, 891] (cl t d) := by
  rw [countEq]; simp only [bcVal]
  revert h d t; decide +kernel

private theorem histC : ∀ j : Fin 6,
    (Finset.univ.filter fun u : R × R ↦ u.2.val % 3 ≠ 0 ∧ cl u.1 u.2 = j).card =
      ![81, 243, 108, 18, 18, 18] j := by decide +kernel

/-- **Trace and determinant fibers modulo twenty-seven**

For a two-by-two matrix modulo 27, fix its trace $t$ and an invertible determinant $d$.
Write $D=t^2-4d$. If $D$ is $1$ or $2$ modulo $3$, there are respectively 972 or 486 matrices.
If $3$ divides $D$ but $9$ does not, there are 648. At $D=9,18,0$ modulo 27 there are
respectively 972, 810 and 891 matrices.

The numbers of pairs $(t,d)$ in these six cases are respectively $81,243,108,18,18,18$.
Indeed, a matrix with upper left entry $a$ and trace $t$ has lower right entry $t-a$;
the product of its other two entries must equal $a(t-a)-d$.

Source: Barry Mazur, [*Finding Meaning in Error Terms*](https://bpb-us-e1.wpmucdn.com/sites.harvard.edu/dist/a/189/files/2023/01/Finding-Meaning-in-Error-Terms.pdf#page=23)
§2.4, p. 23, for the trace distribution on invertible matrices. The refinement by determinant
and the counts modulo 27 are derived here. -/
public theorem trace_and_determinant_fibers_modulo_twenty_seven :
    let cl (t d : ZMod 27) : Fin 6 :=
      let z := (t * t - 4 * d).val
      if z % 3 = 1 then 0 else if z % 3 = 2 then 1 else if z % 9 ≠ 0 then 2
      else if z = 9 then 3 else if z = 18 then 4 else 5
    (∀ t d : ZMod 27, d.val % 3 ≠ 0 →
      Fintype.card {A : Matrix (Fin 2) (Fin 2) (ZMod 27) // A.trace = t ∧ A.det = d} =
        ![972, 486, 648, 972, 810, 891] (cl t d)) ∧
      ∀ j : Fin 6,
        (Finset.univ.filter fun u : ZMod 27 × ZMod 27 ↦ u.2.val % 3 ≠ 0 ∧ cl u.1 u.2 = j).card =
          ![81, 243, 108, 18, 18, 18] j := by
  exact ⟨sizeC, histC⟩

end MetaMathlibExt
