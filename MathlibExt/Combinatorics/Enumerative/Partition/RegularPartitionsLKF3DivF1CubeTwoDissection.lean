/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import MathlibExt.Analysis.SpecialFunctions.QPochhammer
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.Ramanujan
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanProduct
import MathlibExt.NumberTheory.ModularForms.QParamProduct

/-!
# The 2-dissection of `f_3 / f_1^3`

Evaluating Ramanujan's theta product identity at the parameters `(q, q)` and
`(-ωq, -ω²q)`, where `ω` is a primitive cube root of unity, gives the 2-dissection
`f3_div_f1_cube_two_dissection`. The proof writes `f(q, q)`, `f(-ωq, -ω²q)`,
`f(-ω²q², -ωq²)` and `f(-ωq², -ω²q²)` as quotients of Euler products by the Jacobi
triple product. It shows that the product `f(-ω, -ω²q⁴) * f(-ω², -ωq⁴)` equals
`3 * f_12^2`, where the `3` comes from the `n = 0` factor `(1 - ω)(1 - ω²)`. The
identity is then moved from the punctured open unit disk to integer power series.

Statements from Manjil P. Saikia and James A. Sellers, *Generalizing Recent Results of
Kathiravan, Majumdar, Sangale, and Srinivas on `(ℓ, k)`-regular Partitions*, Journal of
Integer Sequences 28 (2025), Article 25.6.1.
-/

open PowerSeries

namespace MetaMathlibExt

local notation "𝔣" => qEulerProduct

open QPochhammer

namespace f3_div_f1_cube_two_dissection

local notation "P" => qPochhammerInfRaw

/-- A primitive cube root of unity. -/
private noncomputable def omega : ℂ := ⟨-1/2, Real.sqrt 3 / 2⟩

private lemma omega_sq : omega ^ 2 + omega + 1 = 0 := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hre : (omega ^ 2 + omega + 1).re = (0 : ℂ).re := by
    simp [omega, pow_two, Complex.add_re, Complex.mul_re]
    nlinarith [h3]
  have him : (omega ^ 2 + omega + 1).im = (0 : ℂ).im := by
    simp [omega, pow_two, Complex.add_im, Complex.mul_im]
    ring
  exact Complex.ext_iff.mpr ⟨hre, him⟩

private lemma omega_cube : omega ^ 3 = 1 := by
  linear_combination (omega - 1) * omega_sq

private lemma omega_add : omega + omega ^ 2 = -1 := by
  linear_combination omega_sq

private lemma norm_pow_lt_one {q : ℂ} (hq : ‖q‖ < 1) {n : ℕ} (hn : n ≠ 0) :
    ‖q ^ n‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hq hn

-- T1 = f(q,q)
private lemma T1_eval {q : ℂ} (h : ‖q‖ < 1) :
    ramanujanThetaRaw q q = P (q ^ 2) (q ^ 2) * P (-q) (q ^ 2) * P (-q) (q ^ 2) := by
  have h2 : ‖q * q‖ < 1 := by
    rw [show q * q = q ^ 2 by ring]
    exact norm_pow_lt_one h two_ne_zero
  rw [ramanujanThetaRaw_eq_qPochhammerInfRaw h2, show q * q = q ^ 2 by ring]

-- T2 = f(-ωq, -ω²q)
private lemma T2_eval {q : ℂ} (h : ‖q‖ < 1) :
    ramanujanThetaRaw (-omega * q) (-omega ^ 2 * q)
      = P (q ^ 2) (q ^ 2) * P (omega * q) (q ^ 2) * P (omega ^ 2 * q) (q ^ 2) := by
  have hab : (-omega * q) * (-omega ^ 2 * q) = q ^ 2 := by
    linear_combination q ^ 2 * omega_cube
  have h2 : ‖(-omega * q) * (-omega ^ 2 * q)‖ < 1 := by
    rw [hab]
    exact norm_pow_lt_one h two_ne_zero
  rw [ramanujanThetaRaw_eq_qPochhammerInfRaw h2, hab]
  have e1 : -(-omega * q) = omega * q := by ring
  have e2 : -(-omega ^ 2 * q) = omega ^ 2 * q := by ring
  rw [e1, e2]

-- T3 = f(-ω²q², -ωq²)
private lemma T3_eval {q : ℂ} (h : ‖q‖ < 1) :
    ramanujanThetaRaw (-omega ^ 2 * q ^ 2) (-omega * q ^ 2)
      = P (q ^ 4) (q ^ 4) * P (omega ^ 2 * q ^ 2) (q ^ 4) * P (omega * q ^ 2) (q ^ 4) := by
  have hab : (-omega ^ 2 * q ^ 2) * (-omega * q ^ 2) = q ^ 4 := by
    linear_combination q ^ 4 * omega_cube
  have h4 : ‖(-omega ^ 2 * q ^ 2) * (-omega * q ^ 2)‖ < 1 := by
    rw [hab]
    exact norm_pow_lt_one h (by decide)
  rw [ramanujanThetaRaw_eq_qPochhammerInfRaw h4, hab]
  have e1 : -(-omega ^ 2 * q ^ 2) = omega ^ 2 * q ^ 2 := by ring
  have e2 : -(-omega * q ^ 2) = omega * q ^ 2 := by ring
  rw [e1, e2]

-- A = f(-ω, -ω²q⁴)
private lemma A_eval {q : ℂ} (h : ‖q‖ < 1) :
    ramanujanThetaRaw (-omega) (-omega ^ 2 * q ^ 4)
      = P (q ^ 4) (q ^ 4) * P omega (q ^ 4) * P (omega ^ 2 * q ^ 4) (q ^ 4) := by
  have hab : (-omega) * (-omega ^ 2 * q ^ 4) = q ^ 4 := by
    linear_combination q ^ 4 * omega_cube
  have h4 : ‖(-omega) * (-omega ^ 2 * q ^ 4)‖ < 1 := by
    rw [hab]
    exact norm_pow_lt_one h (by decide)
  rw [ramanujanThetaRaw_eq_qPochhammerInfRaw h4, hab]
  have e1 : -(-omega) = omega := by ring
  have e2 : -(-omega ^ 2 * q ^ 4) = omega ^ 2 * q ^ 4 := by ring
  rw [e1, e2]

-- B = f(-ω², -ωq⁴)
private lemma B_eval {q : ℂ} (h : ‖q‖ < 1) :
    ramanujanThetaRaw (-omega ^ 2) (-omega * q ^ 4)
      = P (q ^ 4) (q ^ 4) * P (omega ^ 2) (q ^ 4) * P (omega * q ^ 4) (q ^ 4) := by
  have hab : (-omega ^ 2) * (-omega * q ^ 4) = q ^ 4 := by
    linear_combination q ^ 4 * omega_cube
  have h4 : ‖(-omega ^ 2) * (-omega * q ^ 4)‖ < 1 := by
    rw [hab]
    exact norm_pow_lt_one h (by decide)
  rw [ramanujanThetaRaw_eq_qPochhammerInfRaw h4, hab]
  have e1 : -(-omega ^ 2) = omega ^ 2 := by ring
  have e2 : -(-omega * q ^ 4) = omega * q ^ 4 := by ring
  rw [e1, e2]

private lemma omega_mul (X : ℂ) : (1 - omega * X) * (1 - omega ^ 2 * X) = 1 + X + X ^ 2 := by
  linear_combination -X * omega_add + X ^ 2 * omega_cube

private lemma omega_mul_sub (X : ℂ) :
    (1 - omega * X) * (1 - omega ^ 2 * X) * (1 - X) = 1 - X ^ 3 := by
  rw [omega_mul]
  ring

private lemma split_e1 {q : ℂ} (h : ‖q‖ < 1) :
    P q q = P q (q ^ 2) * P (q ^ 2) (q ^ 2) := by
  have hsplit := qPochhammerInfRaw_split q q h 2
  rw [Fin.prod_univ_two] at hsplit
  rw [show (0 : Fin 2).val = 0 from rfl, show (1 : Fin 2).val = 1 from rfl] at hsplit
  rw [pow_zero, pow_one, mul_one, show q * q = q ^ 2 by ring] at hsplit
  exact hsplit

private lemma split_e3 {q : ℂ} (h : ‖q ^ 3‖ < 1) :
    P (q ^ 3) (q ^ 3) = P (q ^ 3) (q ^ 6) * P (q ^ 6) (q ^ 6) := by
  have hsplit := qPochhammerInfRaw_split (q ^ 3) (q ^ 3) h 2
  rw [Fin.prod_univ_two] at hsplit
  rw [show (0 : Fin 2).val = 0 from rfl, show (1 : Fin 2).val = 1 from rfl] at hsplit
  rw [pow_zero, pow_one, mul_one, show (q ^ 3) ^ 2 = q ^ 6 by ring,
    show q ^ 3 * q ^ 3 = q ^ 6 by ring] at hsplit
  exact hsplit

private lemma split_e2 {q : ℂ} (h : ‖q ^ 2‖ < 1) :
    P (q ^ 2) (q ^ 2) = P (q ^ 2) (q ^ 4) * P (q ^ 4) (q ^ 4) := by
  have hsplit := qPochhammerInfRaw_split (q ^ 2) (q ^ 2) h 2
  rw [Fin.prod_univ_two] at hsplit
  rw [show (0 : Fin 2).val = 0 from rfl, show (1 : Fin 2).val = 1 from rfl] at hsplit
  rw [pow_zero, pow_one, mul_one, show (q ^ 2) ^ 2 = q ^ 4 by ring,
    show q ^ 2 * q ^ 2 = q ^ 4 by ring] at hsplit
  exact hsplit

private lemma split_e6 {q : ℂ} (h : ‖q ^ 6‖ < 1) :
    P (q ^ 6) (q ^ 6) = P (q ^ 6) (q ^ 12) * P (q ^ 12) (q ^ 12) := by
  have hsplit := qPochhammerInfRaw_split (q ^ 6) (q ^ 6) h 2
  rw [Fin.prod_univ_two] at hsplit
  rw [show (0 : Fin 2).val = 0 from rfl, show (1 : Fin 2).val = 1 from rfl] at hsplit
  rw [pow_zero, pow_one, mul_one, show (q ^ 6) ^ 2 = q ^ 12 by ring,
    show q ^ 6 * q ^ 6 = q ^ 12 by ring] at hsplit
  exact hsplit

private lemma key_T2 {q : ℂ} (h : ‖q‖ < 1) :
    P (omega * q) (q ^ 2) * P (omega ^ 2 * q) (q ^ 2) * P q (q ^ 2) = P (q ^ 3) (q ^ 6) := by
  have h2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one h two_ne_zero
  have h6 : ‖q ^ 6‖ < 1 := norm_pow_lt_one h (by decide)
  have hp := ((hasProd_qPochhammerInf (omega * q) (q ^ 2) h2).mul
    (hasProd_qPochhammerInf (omega ^ 2 * q) (q ^ 2) h2)).mul
    (hasProd_qPochhammerInf q (q ^ 2) h2)
  have hcongr := hp.congr_fun (g := fun n : ℕ => 1 - (q ^ 3) * (q ^ 6) ^ n) (fun n => ?_)
  · exact hcongr.unique (hasProd_qPochhammerInf (q ^ 3) (q ^ 6) h6)
  · have r1 : (omega * q) * (q ^ 2) ^ n = omega * (q * (q ^ 2) ^ n) := by ring
    have r2 : (omega ^ 2 * q) * (q ^ 2) ^ n = omega ^ 2 * (q * (q ^ 2) ^ n) := by ring
    have h := omega_mul_sub (q * (q ^ 2) ^ n)
    have e : (q * (q ^ 2) ^ n) ^ 3 = (q ^ 3) * (q ^ 6) ^ n := by ring
    rw [r1, r2, h, e]

private lemma key_T3 {q : ℂ} (h : ‖q‖ < 1) :
    P (omega * q ^ 2) (q ^ 4) * P (omega ^ 2 * q ^ 2) (q ^ 4) * P (q ^ 2) (q ^ 4)
      = P (q ^ 6) (q ^ 12) := by
  have h4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one h (by decide)
  have h12 : ‖q ^ 12‖ < 1 := norm_pow_lt_one h (by decide)
  have hp := ((hasProd_qPochhammerInf (omega * q ^ 2) (q ^ 4) h4).mul
    (hasProd_qPochhammerInf (omega ^ 2 * q ^ 2) (q ^ 4) h4)).mul
    (hasProd_qPochhammerInf (q ^ 2) (q ^ 4) h4)
  have hcongr := hp.congr_fun (g := fun n : ℕ => 1 - (q ^ 6) * (q ^ 12) ^ n) (fun n => ?_)
  · exact hcongr.unique (hasProd_qPochhammerInf (q ^ 6) (q ^ 12) h12)
  · have r1 : (omega * q ^ 2) * (q ^ 4) ^ n = omega * ((q ^ 2) * (q ^ 4) ^ n) := by ring
    have r2 : (omega ^ 2 * q ^ 2) * (q ^ 4) ^ n = omega ^ 2 * ((q ^ 2) * (q ^ 4) ^ n) := by ring
    have h := omega_mul_sub ((q ^ 2) * (q ^ 4) ^ n)
    have e : ((q ^ 2) * (q ^ 4) ^ n) ^ 3 = (q ^ 6) * (q ^ 12) ^ n := by ring
    rw [r1, r2, h, e]

private lemma key_T1a {q : ℂ} (h : ‖q‖ < 1) :
    P (-q) (q ^ 2) * P q (q ^ 2) = P (q ^ 2) (q ^ 4) := by
  have h2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one h two_ne_zero
  have h4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one h (by decide)
  have hp := (hasProd_qPochhammerInf (-q) (q ^ 2) h2).mul
    (hasProd_qPochhammerInf q (q ^ 2) h2)
  have hcongr := hp.congr_fun (g := fun n : ℕ => 1 - (q ^ 2) * (q ^ 4) ^ n) (fun n => ?_)
  · exact hcongr.unique (hasProd_qPochhammerInf (q ^ 2) (q ^ 4) h4)
  · have r : (1 - (-q) * (q ^ 2) ^ n) = (1 + q * (q ^ 2) ^ n) := by ring
    have e : (q * (q ^ 2) ^ n) ^ 2 = (q ^ 2) * (q ^ 4) ^ n := by ring
    rw [r, show (1 + q * (q ^ 2) ^ n) * (1 - q * (q ^ 2) ^ n)
      = 1 - (q * (q ^ 2) ^ n) ^ 2 by ring, e]

private lemma key_VV {q : ℂ} (h : ‖q‖ < 1) :
    P (omega * q ^ 4) (q ^ 4) * P (omega ^ 2 * q ^ 4) (q ^ 4) * P (q ^ 4) (q ^ 4)
      = P (q ^ 12) (q ^ 12) := by
  have h4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one h (by decide)
  have h12 : ‖q ^ 12‖ < 1 := norm_pow_lt_one h (by decide)
  have hp := ((hasProd_qPochhammerInf (omega * q ^ 4) (q ^ 4) h4).mul
    (hasProd_qPochhammerInf (omega ^ 2 * q ^ 4) (q ^ 4) h4)).mul
    (hasProd_qPochhammerInf (q ^ 4) (q ^ 4) h4)
  have hcongr := hp.congr_fun (g := fun n : ℕ => 1 - (q ^ 12) * (q ^ 12) ^ n) (fun n => ?_)
  · exact hcongr.unique (hasProd_qPochhammerInf (q ^ 12) (q ^ 12) h12)
  · have r1 : (omega * q ^ 4) * (q ^ 4) ^ n = omega * ((q ^ 4) * (q ^ 4) ^ n) := by ring
    have r2 : (omega ^ 2 * q ^ 4) * (q ^ 4) ^ n = omega ^ 2 * ((q ^ 4) * (q ^ 4) ^ n) := by ring
    have h := omega_mul_sub ((q ^ 4) * (q ^ 4) ^ n)
    have e : ((q ^ 4) * (q ^ 4) ^ n) ^ 3 = (q ^ 12) * (q ^ 12) ^ n := by ring
    rw [r1, r2, h, e]

private lemma peel_W {q : ℂ} (h : ‖q‖ < 1) :
    P omega (q ^ 4) * P (omega ^ 2) (q ^ 4)
      = 3 * (P (omega * q ^ 4) (q ^ 4) * P (omega ^ 2 * q ^ 4) (q ^ 4)) := by
  have h4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one h (by decide)
  have hW : HasProd (fun n : ℕ => 1 + (q ^ 4) ^ n + ((q ^ 4) ^ n) ^ 2)
      (P omega (q ^ 4) * P (omega ^ 2) (q ^ 4)) := by
    have hp := (hasProd_qPochhammerInf omega (q ^ 4) h4).mul
      (hasProd_qPochhammerInf (omega ^ 2) (q ^ 4) h4)
    exact hp.congr_fun (fun n => (omega_mul ((q ^ 4) ^ n)).symm)
  have hShift : HasProd (fun n : ℕ => 1 + (q ^ 4) ^ (n + 1) + ((q ^ 4) ^ (n + 1)) ^ 2)
      (P (omega * q ^ 4) (q ^ 4) * P (omega ^ 2 * q ^ 4) (q ^ 4)) := by
    have hp := (hasProd_qPochhammerInf (omega * q ^ 4) (q ^ 4) h4).mul
      (hasProd_qPochhammerInf (omega ^ 2 * q ^ 4) (q ^ 4) h4)
    apply hp.congr_fun
    intro n
    have r1 : (omega * q ^ 4) * (q ^ 4) ^ n = omega * ((q ^ 4) * (q ^ 4) ^ n) := by ring
    have r2 : (omega ^ 2 * q ^ 4) * (q ^ 4) ^ n = omega ^ 2 * ((q ^ 4) * (q ^ 4) ^ n) := by ring
    have s : (q ^ 4) ^ (n + 1) = (q ^ 4) * (q ^ 4) ^ n := pow_succ' _ _
    rw [r1, r2, s]
    exact (omega_mul ((q ^ 4) * (q ^ 4) ^ n)).symm
  have hpeel := HasProd.zero_mul
    (f := fun k : ℕ => 1 + (q ^ 4) ^ k + ((q ^ 4) ^ k) ^ 2) hShift
  have f0 : (1 + (q ^ 4) ^ (0 : ℕ) + (((q ^ 4) ^ (0 : ℕ)) ^ 2)) = 3 := by norm_num
  rw [f0] at hpeel
  exact hW.unique hpeel

private lemma key_W_full {q : ℂ} (h : ‖q‖ < 1) :
    P omega (q ^ 4) * P (omega ^ 2) (q ^ 4) * P (q ^ 4) (q ^ 4)
      = 3 * P (q ^ 12) (q ^ 12) := by
  have h1 := peel_W h
  have h2 := key_VV h
  linear_combination P (q ^ 4) (q ^ 4) * h1 + 3 * h2

private lemma prod_T1 {q : ℂ} (h : ‖q‖ < 1) :
    ramanujanThetaRaw q q * eulerFunction q ^ 2 * eulerFunction (q ^ 4) ^ 2
      = eulerFunction (q ^ 2) ^ 5 := by
  have h2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one h two_ne_zero
  have h4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one h (by decide)
  have hT := key_T1a h
  rw [T1_eval h, ← qPochhammerInfRaw_eq_eulerFunction h,
    ← qPochhammerInfRaw_eq_eulerFunction h2,
    ← qPochhammerInfRaw_eq_eulerFunction h4, split_e1 h, split_e2 h2]
  linear_combination (P (q ^ 2) (q ^ 4)) ^ 3 * (P (q ^ 4) (q ^ 4)) ^ 5 *
    (P (-q) (q ^ 2) * P q (q ^ 2) + P (q ^ 2) (q ^ 4)) * hT

private lemma prod_T2 {q : ℂ} (h : ‖q‖ < 1) :
    ramanujanThetaRaw (-omega * q) (-omega ^ 2 * q) * eulerFunction q
        * eulerFunction (q ^ 6)
      = eulerFunction (q ^ 2) ^ 2 * eulerFunction (q ^ 3) := by
  have h2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one h two_ne_zero
  have h3 : ‖q ^ 3‖ < 1 := norm_pow_lt_one h (by decide)
  have h6 : ‖q ^ 6‖ < 1 := norm_pow_lt_one h (by decide)
  have hT := key_T2 h
  rw [T2_eval h, ← qPochhammerInfRaw_eq_eulerFunction h,
    ← qPochhammerInfRaw_eq_eulerFunction h2, ← qPochhammerInfRaw_eq_eulerFunction h3,
    ← qPochhammerInfRaw_eq_eulerFunction h6, split_e1 h, split_e3 h3]
  linear_combination (P (q ^ 2) (q ^ 2)) ^ 2 * P (q ^ 6) (q ^ 6) * hT

private lemma prod_T3 {q : ℂ} (h : ‖q‖ < 1) :
    ramanujanThetaRaw (-omega ^ 2 * q ^ 2) (-omega * q ^ 2)
        * eulerFunction (q ^ 2) * eulerFunction (q ^ 12)
      = eulerFunction (q ^ 4) ^ 2 * eulerFunction (q ^ 6) := by
  have h2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one h two_ne_zero
  have h4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one h (by decide)
  have h6 : ‖q ^ 6‖ < 1 := norm_pow_lt_one h (by decide)
  have h12 : ‖q ^ 12‖ < 1 := norm_pow_lt_one h (by decide)
  have hT := key_T3 h
  rw [T3_eval h, ← qPochhammerInfRaw_eq_eulerFunction h2,
    ← qPochhammerInfRaw_eq_eulerFunction h4, ← qPochhammerInfRaw_eq_eulerFunction h6,
    ← qPochhammerInfRaw_eq_eulerFunction h12, split_e2 h2, split_e6 h6]
  linear_combination (P (q ^ 4) (q ^ 4)) ^ 2 * P (q ^ 12) (q ^ 12) * hT

private lemma prod_AB {q : ℂ} (h : ‖q‖ < 1) :
    ramanujanThetaRaw (-omega) (-omega ^ 2 * q ^ 4)
        * ramanujanThetaRaw (-omega ^ 2) (-omega * q ^ 4)
      = 3 * eulerFunction (q ^ 12) ^ 2 := by
  have h12 : ‖q ^ 12‖ < 1 := norm_pow_lt_one h (by decide)
  have hW := key_W_full h
  have hV := key_VV h
  rw [A_eval h, B_eval h, ← qPochhammerInfRaw_eq_eulerFunction h12]
  linear_combination (P (omega ^ 2 * q ^ 4) (q ^ 4) * P (omega * q ^ 4) (q ^ 4)
      * P (q ^ 4) (q ^ 4)) * hW + 3 * P (q ^ 12) (q ^ 12) * hV

private lemma theta_mul {q : ℂ} (hq : q ≠ 0) (h : ‖q‖ < 1) :
    ramanujanThetaRaw q q * ramanujanThetaRaw (-omega * q) (-omega ^ 2 * q)
      = ramanujanThetaRaw (-omega ^ 2 * q ^ 2) (-omega * q ^ 2)
          * ramanujanThetaRaw (-omega * q ^ 2) (-omega ^ 2 * q ^ 2)
        + q * ramanujanThetaRaw (-omega) (-omega ^ 2 * q ^ 4)
          * ramanujanThetaRaw (-omega ^ 2) (-omega * q ^ 4) := by
  have hab : ‖q * q‖ < 1 := by
    rw [show q * q = q ^ 2 by ring]
    exact norm_pow_lt_one h two_ne_zero
  have hmeq : q * q = (-omega * q) * (-omega ^ 2 * q) := by
    linear_combination -(q ^ 2) * omega_cube
  have hmul := ramanujanTheta_mul_of_mul_eq (a := q) (b := q) (c := -omega * q)
    (d := -omega ^ 2 * q) hq hab hmeq
  have e1 : q * (-omega ^ 2 * q) = -omega ^ 2 * q ^ 2 := by ring
  have e2 : q * (-omega * q) = -omega * q ^ 2 := by ring
  have e3 : (-omega * q) / q = -omega := by field_simp
  have e4 : (-omega ^ 2 * q) / q = -omega ^ 2 := by field_simp
  have e5 : q ^ 2 * q * (-omega ^ 2 * q) = -omega ^ 2 * q ^ 4 := by ring
  have e6 : q ^ 2 * q * (-omega * q) = -omega * q ^ 4 := by ring
  rw [e1, e2, e3, e4, e5, e6] at hmul
  exact hmul

private lemma prod_T4 {q : ℂ} (h : ‖q‖ < 1) :
    ramanujanThetaRaw (-omega * q ^ 2) (-omega ^ 2 * q ^ 2)
        * eulerFunction (q ^ 2) * eulerFunction (q ^ 12)
      = eulerFunction (q ^ 4) ^ 2 * eulerFunction (q ^ 6) := by
  rw [ramanujanThetaRaw_symm]
  exact prod_T3 h

private lemma analytic_dissection {q : ℂ} (hq : q ≠ 0) (h : ‖q‖ < 1) :
    eulerFunction (q ^ 3) * eulerFunction (q ^ 2) ^ 9 * eulerFunction (q ^ 12) ^ 2
      = eulerFunction q ^ 3 * eulerFunction (q ^ 4) ^ 6 * eulerFunction (q ^ 6) ^ 3
        + 3 * q * eulerFunction q ^ 3 * eulerFunction (q ^ 2) ^ 2
          * eulerFunction (q ^ 4) ^ 2 * eulerFunction (q ^ 6)
          * eulerFunction (q ^ 12) ^ 4 := by
  have hR := theta_mul hq h
  have h1 := prod_T1 h
  have h2 := prod_T2 h
  have h3 := prod_T3 h
  have h4 := prod_T4 h
  have h5 := prod_AB h
  linear_combination (eulerFunction q ^ 3 * eulerFunction (q ^ 4) ^ 2
      * eulerFunction (q ^ 6) * eulerFunction (q ^ 2) ^ 2 * eulerFunction (q ^ 12) ^ 2) * hR
    + (-(eulerFunction q * eulerFunction (q ^ 6) * eulerFunction (q ^ 2) ^ 2
      * eulerFunction (q ^ 12) ^ 2
      * ramanujanThetaRaw (-omega * q) (-omega ^ 2 * q))) * h1
    + (-(eulerFunction (q ^ 2) ^ 7 * eulerFunction (q ^ 12) ^ 2)) * h2
    + (eulerFunction q ^ 3 * eulerFunction (q ^ 4) ^ 2 * eulerFunction (q ^ 6)
      * eulerFunction (q ^ 2) * eulerFunction (q ^ 12)
      * ramanujanThetaRaw (-omega * q ^ 2) (-omega ^ 2 * q ^ 2)) * h3
    + (eulerFunction q ^ 3 * eulerFunction (q ^ 4) ^ 4 * eulerFunction (q ^ 6) ^ 2) * h4
    + (eulerFunction q ^ 3 * eulerFunction (q ^ 4) ^ 2 * eulerFunction (q ^ 6)
      * eulerFunction (q ^ 2) ^ 2 * eulerFunction (q ^ 12) ^ 2 * q) * h5

open UpperHalfPlane Function

local notation "𝕢" => Periodic.qParam 1

/-- A complex function represented by an integer power series on the punctured unit disk. -/
private def Represents (F : ℤ⟦X⟧) (f : ℂ → ℂ) : Prop :=
  ∀ τ : ℍ, HasSum (fun n : ℕ ↦ (F.coeff n : ℂ) * 𝕢 τ ^ n) (f (𝕢 τ))

private lemma Represents.mul {F G : ℤ⟦X⟧} {f g : ℂ → ℂ}
    (hf : Represents F f) (hg : Represents G g) :
    Represents (F * G) (fun q ↦ f q * g q) := by
  intro τ
  let ι := Int.castRingHom ℂ
  simpa [← map_mul, coeff_map, ι] using
    ModularCurve.hasSum_qParam_mul 1 one_pos (map ι F) (map ι G)
      (fun z ↦ f (𝕢 z)) (fun z ↦ g (𝕢 z))
      (by simpa [coeff_map, ι, Represents] using hf)
      (by simpa [coeff_map, ι, Represents] using hg) τ

private lemma Represents.add {F G : ℤ⟦X⟧} {f g : ℂ → ℂ}
    (hf : Represents F f) (hg : Represents G g) :
    Represents (F + G) (fun q ↦ f q + g q) := by
  intro τ
  simpa [add_mul] using (hf τ).add (hg τ)

private lemma represents_const (c : ℤ) : Represents (C c) (fun _ ↦ (c : ℂ)) := by
  intro τ
  refine (hasSum_ite_eq (0 : ℕ) (c : ℂ)).congr_fun fun n ↦ ?_
  rw [coeff_C]
  split_ifs with h <;> simp_all

private lemma represents_X : Represents X id := by
  intro τ
  simpa +contextual [coeff_X, apply_ite, ite_mul] using hasSum_ite_eq (1 : ℕ) (𝕢 τ)

private lemma Represents.pow {F : ℤ⟦X⟧} {f : ℂ → ℂ} (hf : Represents F f) (n : ℕ) :
    Represents (F ^ n) (fun q ↦ f q ^ n) := by
  induction n with
  | zero => simpa using represents_const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

private lemma represents_euler (k : ℕ) (hk : k ≠ 0) :
    Represents (qEulerProduct k) (fun q ↦ eulerFunction (q ^ k)) := by
  rw [qEulerProduct_eq_expand k hk]
  intro τ
  have lt1 : ‖𝕢 τ‖ < 1 := Periodic.norm_qParam_lt_one one_pos τ.im_pos
  have hk1 : ‖𝕢 τ ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) lt1 hk
  have inj : Function.Injective (k * ·) := mul_right_injective₀ hk
  apply (inj.hasSum_iff ?_).mp
  · refine (hasSum_eulerFunction_pentagonalSeries hk1).congr_fun fun n ↦ ?_
    simp only [Function.comp_apply, coeff_expand_mul, pow_mul]
    congr 1
    by_cases hn : n ∈ Set.range pentagonal
    · obtain ⟨m, rfl⟩ := hn
      simp [coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow]
    · simp [coeff_pentagonalSeries_eq_zero _ hn]
  · intro n hn
    have hd : ¬ k ∣ n := by simpa [dvd_def, eq_comm] using hn
    simp [coeff_expand_of_not_dvd _ _ _ hd]

private lemma Represents.eq_of_eval {F G : ℤ⟦X⟧} {f g : ℂ → ℂ}
    (hf : Represents F f) (hg : Represents G g)
    (heq : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → f q = g q) : F = G := by
  have hzero : cuspFunction 1 (0 : ℍ → ℂ) = 0 := by
    simp [cuspFunction, Pi.zero_comp, Periodic.cuspFunction_zero]
  have han : AnalyticAt ℂ (cuspFunction 1 (0 : ℍ → ℂ)) 0 := hzero ▸ analyticAt_const
  let c (m : ℕ) : ℂ := (F.coeff m : ℂ) - G.coeff m
  have hh := hasFPowerSeriesOnBall_cuspFunction (c := c) one_pos han (fun τ ↦ by
    have he := heq _ (Periodic.qParam_ne_zero _) (Periodic.norm_qParam_lt_one one_pos τ.im_pos)
    simpa [c, smul_eq_mul, sub_mul, he] using (hf τ).sub (hg τ))
  rw [hzero] at hh
  have hz := hh.hasFPowerSeriesAt.eq_zero_of_eventually (Filter.EventuallyEq.refl _ _)
  apply PowerSeries.ext
  intro n
  have hc := (FormalMultilinearSeries.ofScalars_eq_zero (E := ℂ) (c := c) n).mp
    (congrFun hz n)
  simpa [c, sub_eq_zero] using hc

end f3_div_f1_cube_two_dissection

/-- **The 2-dissection of $f_3/f_1^3$.** Write $f_k = (q^k; q^k)_\infty$ for the Euler products. In
the ring of integer power series in $q$,
$$
f_3 f_2^9 f_{12}^2 = f_1^3 f_4^6 f_6^3 + 3q f_1^3 f_2^2 f_4^2 f_6 f_{12}^4.
$$
Since each $f_k$ with $k \ge 1$ has constant term $1$ and is therefore invertible, this is the
identity $f_3 / f_1^3 = f_4^6 f_6^3 / (f_2^9 f_{12}^2) + 3q f_4^2 f_6 f_{12}^2 / f_2^7$ with both
sides multiplied by $f_1^3 f_2^9 f_{12}^2$.

Source: Manjil P. Saikia and James A. Sellers, *Generalizing Recent Results of Kathiravan,
Majumdar, Sangale, and Srinivas on `(ℓ, k)`-regular Partitions*, Journal of Integer Sequences
28 (2025), Article 25.6.1, Lemma 8 (`jis-2025-25.6.1-lem-8`). -/
public theorem f3_div_f1_cube_two_dissection :
    𝔣 3 * 𝔣 2 ^ 9 * 𝔣 12 ^ 2 =
      𝔣 1 ^ 3 * 𝔣 4 ^ 6 * 𝔣 6 ^ 3 + 3 * X * 𝔣 1 ^ 3 * 𝔣 2 ^ 2 * 𝔣 4 ^ 2 * 𝔣 6 * 𝔣 12 ^ 4 := by
  have h1 := f3_div_f1_cube_two_dissection.represents_euler 1 one_ne_zero
  simp only [pow_one] at h1
  have h2 := f3_div_f1_cube_two_dissection.represents_euler 2 two_ne_zero
  have h3 := f3_div_f1_cube_two_dissection.represents_euler 3 (by decide)
  have h4 := f3_div_f1_cube_two_dissection.represents_euler 4 (by decide)
  have h6 := f3_div_f1_cube_two_dissection.represents_euler 6 (by decide)
  have h12 := f3_div_f1_cube_two_dissection.represents_euler 12 (by decide)
  have hc : f3_div_f1_cube_two_dissection.Represents 3 (fun _ ↦ 3) := by
    simpa using f3_div_f1_cube_two_dissection.represents_const 3
  have hlhs := ((h3.mul (h2.pow 9)).mul (h12.pow 2))
  have hrhs1 := (((h1.pow 3).mul (h4.pow 6)).mul (h6.pow 3))
  have hrhs2 := ((((((hc.mul f3_div_f1_cube_two_dissection.represents_X).mul
    (h1.pow 3)).mul (h2.pow 2)).mul (h4.pow 2)).mul h6).mul (h12.pow 4))
  exact hlhs.eq_of_eval (hrhs1.add hrhs2) fun q hq h =>
    f3_div_f1_cube_two_dissection.analytic_dissection hq h

end MetaMathlibExt
