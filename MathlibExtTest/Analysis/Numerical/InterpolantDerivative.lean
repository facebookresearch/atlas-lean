/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.InterpolantDerivative
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.NormNum

/-! # Regression examples for the derivative remainder at Lagrange nodes -/

open Set Polynomial
open scoped BigOperators

namespace MetaMathlibExt

private theorem quadratic_derivWithin {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    derivWithin (fun y : ℝ => y ^ 2) (Icc 0 1) x = 2 * x := by
  have hI := uniqueDiffOn_Icc (show (0 : ℝ) < 1 from zero_lt_one)
  have hd : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hasDerivAt_pow 2 x
  exact hd.hasDerivWithinAt.derivWithin (hI x hx)

-- The second derivative is independent of the choice of Rolle witness.
private theorem quadratic_second {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin 2 (fun y : ℝ => y ^ 2) (Icc 0 1) x = 2 := by
  have hI := uniqueDiffOn_Icc (show (0 : ℝ) < 1 from zero_lt_one)
  change iteratedDerivWithin (1 + 1) (fun y : ℝ => y ^ 2) (Icc 0 1) x = 2
  rw [iteratedDerivWithin_succ, iteratedDerivWithin_one,
    derivWithin_congr (fun _ hy => quadratic_derivWithin hy) (quadratic_derivWithin hx)]
  simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).hasDerivWithinAt.derivWithin (hI x hx)

-- The interpolant to the square at 0 and 1 is the line x ↦ x.
private theorem quadratic_basis_sum (x : ℝ) :
    (∑ y ∈ ({0, 1} : Finset ℝ), y ^ 2 * (Lagrange.basis {0, 1} id y).derivative.eval x) = 1 := by
  have h01 : (0 : ℝ) ≠ 1 := zero_ne_one
  rw [Finset.sum_insert (Finset.notMem_singleton.mpr h01), Finset.sum_singleton]
  norm_num [Lagrange.basis_pair_right h01, Lagrange.basisDivisor, derivative_C_mul,
    derivative_X_sub_C]

private theorem quadratic_remainder (x : ℝ) (hx : x ∈ ({0, 1} : Finset ℝ)) :
    derivWithin (fun y : ℝ => y ^ 2) (Icc 0 1) x - 1 =
      ∏ y ∈ ({0, 1} : Finset ℝ).erase x, (x - y) := by
  have h01 : (0 : ℝ) ∉ ({1} : Finset ℝ) := by simp
  have hcard : ({0, 1} : Finset ℝ).card = 1 + 1 := by
    rw [Finset.card_insert_of_notMem h01, Finset.card_singleton]
  have hmem (y : ℝ) (hy : y ∈ ({0, 1} : Finset ℝ)) : y ∈ Icc (0 : ℝ) 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> norm_num [Set.mem_Icc]
  have hleft : IsLeast (↑({0, 1} : Finset ℝ) : Set ℝ) 0 :=
    ⟨by simp, fun _ hy => (hmem _ hy).1⟩
  have hright : IsGreatest (↑({0, 1} : Finset ℝ) : Set ℝ) 1 :=
    ⟨by simp, fun _ hy => (hmem _ hy).2⟩
  have hf : ContDiffOn ℝ (1 + 1 : ℕ) (fun y : ℝ => y ^ 2) (Icc 0 1) :=
    (contDiff_id.pow 2).contDiffOn
  obtain ⟨ξ, hξ, h⟩ := derivWithin_eq_sum_lagrange_basis_derivative_add_remainder
    (n := 1) le_rfl hcard zero_lt_one hleft hright hf hx
  have hfac : Nat.factorial (1 + 1) = 2 := rfl
  rw [quadratic_basis_sum, quadratic_second (Ioo_subset_Icc_self hξ), hfac] at h
  norm_num at h
  exact sub_eq_iff_eq_add'.mpr h

-- The remainders at the two endpoints are nonzero and have opposite signs.
example :
    derivWithin (fun y : ℝ => y ^ 2) (Icc 0 1) 0 - 1 = -1 ∧
      derivWithin (fun y : ℝ => y ^ 2) (Icc 0 1) 1 - 1 = 1 := by
  have h01 : (0 : ℝ) ≠ 1 := zero_ne_one
  have herase0 : ({0, 1} : Finset ℝ).erase 0 = {1} :=
    Finset.erase_insert (Finset.notMem_singleton.mpr h01)
  have herase1 : ({0, 1} : Finset ℝ).erase 1 = {0} := by
    simp [Finset.erase_insert_of_ne h01]
  constructor
  · simpa [herase0] using quadratic_remainder 0 (by simp)
  · simpa [herase1] using quadratic_remainder 1 (by simp)

-- The formula is exact at an interior node for linear data on three nodes.
example :
    (∑ y ∈ ({-1, 0, 1} : Finset ℝ),
      y * (Lagrange.basis {-1, 0, 1} id y).derivative.eval 0) = 1 := by
  let s : Finset ℝ := {-1, 0, 1}
  let I := Icc (-1 : ℝ) 1
  have hab : (-1 : ℝ) < 1 := by norm_num
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hab
  have hneg : (-1 : ℝ) ∉ ({0, 1} : Finset ℝ) := by norm_num
  have h01 : (0 : ℝ) ∉ ({1} : Finset ℝ) := by simp
  have hcard : s.card = 2 + 1 := by
    change ({-1, 0, 1} : Finset ℝ).card = 2 + 1
    rw [Finset.card_insert_of_notMem hneg, Finset.card_insert_of_notMem h01,
      Finset.card_singleton]
  have hmem (y : ℝ) (hy : y ∈ s) : y ∈ I := by
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> norm_num [I, Set.mem_Icc]
  have hleft : IsLeast (↑s : Set ℝ) (-1) := ⟨by simp [s], fun _ hy => (hmem _ hy).1⟩
  have hright : IsGreatest (↑s : Set ℝ) 1 := ⟨by simp [s], fun _ hy => (hmem _ hy).2⟩
  have hf : ContDiffOn ℝ (2 + 1 : ℕ) (id : ℝ → ℝ) I := contDiff_id.contDiffOn
  have hx : (0 : ℝ) ∈ s := by simp [s]
  obtain ⟨ξ, hξ, h⟩ := derivWithin_eq_sum_lagrange_basis_derivative_add_remainder
    (n := 2) (by decide) hcard hab hleft hright hf hx
  have hξI : ξ ∈ I := Ioo_subset_Icc_self hξ
  have hfirst : Set.EqOn (derivWithin (id : ℝ → ℝ) I) (fun _ => 1) I :=
    fun y hy => derivWithin_id y I (hI y hy)
  have hsecond : Set.EqOn (iteratedDerivWithin 2 (id : ℝ → ℝ) I) (fun _ => 0) I := by
    intro y hy
    change iteratedDerivWithin (1 + 1) (id : ℝ → ℝ) I y = 0
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_congr hfirst (hfirst hy)]
    simp
  have hthird : iteratedDerivWithin (2 + 1) (id : ℝ → ℝ) I ξ = 0 := by
    rw [iteratedDerivWithin_succ, derivWithin_congr hsecond (hsecond hξI)]
    simp
  change (∑ y ∈ s, y * (Lagrange.basis s id y).derivative.eval 0) = 1
  have hzero : iteratedDerivWithin (2 + 1) (id : ℝ → ℝ) (Icc (-1 : ℝ) 1) ξ = 0 := hthird
  have hone : derivWithin (id : ℝ → ℝ) (Icc (-1 : ℝ) 1) 0 = 1 := hfirst (hmem _ hx)
  simpa only [hone, hzero, zero_div, zero_mul, add_zero, id_eq] using h.symm

end MetaMathlibExt
