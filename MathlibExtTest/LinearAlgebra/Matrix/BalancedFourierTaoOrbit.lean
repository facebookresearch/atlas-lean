/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.BalancedFourierTaoOrbit
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! # Tests: two distinct Tao values, arbitrary phases, and Fourier vanishing -/

open Finset Matrix

private abbrev E : Matrix (Fin 6) (Fin 6) (Fin 3) :=
  !![0,0,0,0,0,0; 0,0,1,2,2,1; 0,1,0,1,2,2; 0,2,1,0,1,2; 0,2,2,1,0,1; 0,1,2,2,1,0]
private noncomputable abbrev ζ := Complex.exp (2 * Real.pi * Complex.I / 3)
private noncomputable abbrev T : Matrix (Fin 6) (Fin 6) ℂ := fun i j ↦ ζ ^ (E i j).val
private abbrev S : Finset (Fin 6) := {0, 1, 2}
private abbrev q (i : Fin 6) : ℤ := if i ∈ S then 1 else -1
private abbrev b (ρ : Equiv.Perm (Fin 6)) : Fin 3 :=
  if ∃ j, (∑ i, if i ∈ S.map ρ.toEmbedding then E i j else -E i j) = 1 then 1 else 2

example : columnFourierSix T q = (1 + ζ ^ 2) / 2 := by
  have h := (columnFourierSix_tao_orbit T (Equiv.refl _) (Equiv.refl _) (fun _ ↦ 1) (fun _ ↦ 1)
    (by simp) (by simp) S (by decide) (by intro i j; simp [T])).1
  change columnFourierSix T q = (∏ i, (1 : ℂ) ^ q i) * ((1 + ζ ^ (b (.refl _)).val) / 2) at h
  simpa only [_root_.one_zpow, prod_const_one, one_mul,
    show (b (.refl _)).val = 2 by decide] using h

-- Moving one positive row changes which of the two values occurs. The phase on that
-- charge is a genuine complex factor; it is not restricted to a cubic root.
example (a : ℂ) (ha : ‖a‖ = 1) (v : Fin 6 → ℂ) (hv : ∀ j, ‖v j‖ = 1) :
    let u := fun i : Fin 6 ↦ if i = 0 then a else 1
    let H := of fun i j ↦ u i * v j * T (Equiv.swap 2 3 i) (Equiv.swap 0 4 j)
    columnFourierSix H q = a * ((1 + ζ) / 2) := by
  intro u H
  have h := (columnFourierSix_tao_orbit H (Equiv.swap 2 3) (Equiv.swap 0 4) u v
    (fun i ↦ by by_cases e : i = 0 <;> simp [u, e, ha]) hv S (by decide) (fun _ _ ↦ rfl)).1
  have hval (i) : u i ^ q i = (if i = 0 then a else 1) := by
    by_cases e : i = 0 <;> simp [u, e, q, S]
  have hu : (∏ i, u i ^ q i) = a := by simp [hval]
  change columnFourierSix H q = (∏ i, u i ^ q i) * ((1 + ζ ^ (b (Equiv.swap 2 3)).val) / 2) at h
  simpa only [hu, show (b (Equiv.swap 2 3)).val = 1 by decide, pow_one] using h

-- For the actual Fourier matrix of order six, shifting a column by three leaves its
-- entrywise square fixed. The structural criterion handles *every* choice of three rows.
private noncomputable abbrev F : Matrix (ZMod 6) (ZMod 6) ℂ :=
  of fun i j ↦ ZMod.stdAddChar (i * j)

private lemma fourierHadamard : F.IsHadamard := by
  have neg (t : ZMod 6) : star (ZMod.stdAddChar t) = ZMod.stdAddChar (-t) := by
    change (starRingEnd ℂ) (ZMod.toCircle t : ℂ) = (ZMod.toCircle (-t) : ℂ)
    rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  apply IsHadamard.of_mul_conjTranspose
  · intro i j; apply Unitary.mem_iff_self_mul_star.mpr
    change ZMod.stdAddChar _ * star (ZMod.stdAddChar _) = 1
    rw [neg, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  · ext i k
    change (∑ j, ZMod.stdAddChar (i * j) * star (ZMod.stdAddChar (k * j))) = _
    simp_rw [neg, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← sub_mul]
    by_cases e : i = k
    · subst k; simp [ZMod.card]
    · rw [show (∑ j, ZMod.stdAddChar ((i - k) * j)) = 0 from
        AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar 6 (sub_ne_zero.mpr e))]
      simp [e]
  · norm_num [isRegular_iff_ne_zero, ZMod.card]

example (P : Finset (Fin 6)) (hP : P.card = 3) :
    columnFourierSix F (fun i ↦ if i ∈ P then (1 : ℤ) else -1) = 0 := by
  let p := Equiv.addRight (3 : ZMod 6)
  have hs (j : ZMod 6) : ∃ c : ℂ, ∀ i : ZMod 6, F i (p j) ^ 2 = c * F i j ^ 2 := by
    refine ⟨1, fun i ↦ ?_⟩
    simp only [F, of_apply, one_mul]
    rw [show p j = j + 3 by rfl, pow_two, pow_two, ← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul]
    congr 1; exact (show ∀ i j : ZMod 6, i * (j + 3) + i * (j + 3) = i * j + i * j by decide) i j
  exact fourierHadamard.columnFourierSix_eq_zero_of_proportional_squares p (by decide) hs P hP
