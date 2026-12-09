/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.FluidDynamics.ReynoldsLubrication
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests of Reynolds lubrication

A constant gap with a nonzero pressure gradient tests the velocity boundary-value problem
and its nonzero flux. A varying gap tests conservation, failure of conservation, and the pressure
boundary-value problem with distinct end pressures.

Source: R. L. Panton, *Incompressible Flow*, 4th edition, Wiley (2013), for the lubrication
approximation.
-/

open Set MeasureTheory
open scoped ContDiff

namespace MathlibExtTest.Physics.ReynoldsLubrication

private theorem linear_derivative (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    derivWithin (fun s : ℝ => 3 * s) (Icc 0 1) x = 3 := by
  simpa using ((hasDerivAt_id x).const_mul 3).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) x hx)

example :
    let u : ℝ → ℝ := fun Y => 3 / 2 * (Y ^ 2 - Y * 2) + (1 - Y / 2)
    (ContDiffOn ℝ 2 u (Icc 0 2) ∧
      (∀ Y ∈ Ioo 0 2, deriv (deriv u) Y = 3) ∧ u 0 = 1 ∧ u 2 = 0) ∧
    ∀ w : ℝ → ℝ,
      (ContDiffOn ℝ 2 w (Icc 0 2) ∧
        (∀ Y ∈ Ioo 0 2, deriv (deriv w) Y = 3) ∧ w 0 = 1 ∧ w 2 = 0) →
      ∀ Y ∈ Icc 0 2, w Y = u Y := by
  have ht := MathlibExt.Physics.reynolds_lubrication (L := 1) (μ := 1) (U := 1)
    (by norm_num) (by norm_num) (fun _ => 2) (by fun_prop) (by intro x hx; norm_num)
  have hx : (1 / 2 : ℝ) ∈ Icc 0 1 := by norm_num
  have hv := ht.1 (fun s => 3 * s) (by fun_prop) (1 / 2) hx
  dsimp only at hv
  rw [linear_derivative _ hx] at hv
  simpa only [mul_one, one_mul] using hv

example :
    ∫ Y in (0 : ℝ)..2, (3 / 2 * (Y ^ 2 - Y * 2) + (1 - Y / 2)) = -1 := by
  have ht := MathlibExt.Physics.reynolds_lubrication (L := 1) (μ := 1) (U := 1)
    (by norm_num) (by norm_num) (fun _ => 2) (by fun_prop) (by intro x hx; norm_num)
  have hx : (1 / 2 : ℝ) ∈ Icc 0 1 := by norm_num
  convert ht.2.1 (fun s => 3 * s) (by fun_prop) (1 / 2) hx using 1 <;>
    norm_num [linear_derivative _ hx]

example :
    ¬ ∀ x ∈ Icc (0 : ℝ) 1,
      ∫ Y in (0 : ℝ)..(1 + x),
        (derivWithin id (Icc 0 1) x / 2 * (Y ^ 2 - Y * (1 + x)) + (1 - Y / (1 + x))) =
      ∫ Y in (0 : ℝ)..1,
        (derivWithin id (Icc 0 1) 0 / 2 * (Y ^ 2 - Y) + (1 - Y)) := by
  have hh : ContDiffOn ℝ ∞ (fun x : ℝ => 1 + x) (Icc 0 1) := by fun_prop
  have hp : ∀ x ∈ Icc (0 : ℝ) 1, 0 < 1 + x := fun x hx => by linarith [hx.1]
  have ht := MathlibExt.Physics.reynolds_lubrication (L := 1) (μ := 1) (U := 1)
    (by norm_num) (by norm_num) (fun x => 1 + x) hh hp
  have hu := uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)
  have hd (x : ℝ) (hx : x ∈ Icc 0 1) : derivWithin id (Icc 0 1) x = 1 :=
    (hasDerivWithinAt_id x (Icc 0 1)).derivWithin (hu x hx)
  have h0 : (0 : ℝ) ∈ Icc 0 1 := by norm_num
  have hd0 : derivWithin (fun s : ℝ => (1 + s) ^ 3 * derivWithin id (Icc 0 1) s)
      (Icc 0 1) 0 = 3 := by
    have heq : EqOn (fun s : ℝ => (1 + s) ^ 3 * derivWithin id (Icc 0 1) s)
        (fun s : ℝ => (1 + s) ^ 3) (Icc 0 1) := by
      intro s hs
      simp [hd s hs]
    rw [derivWithin_congr heq (heq h0)]
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add 1).fun_pow 3).hasDerivWithinAt.derivWithin
      (hu 0 h0)
  have hh0 : derivWithin (fun s : ℝ => 1 + s) (Icc 0 1) 0 = 1 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).hasDerivWithinAt.derivWithin (hu 0 h0)
  intro hq
  have hq' := (ht.2.2.1 id (by fun_prop)).mp (by simpa using hq)
  have he := hq' 0 h0
  rw [hd0, hh0] at he
  norm_num at he

example :
    ∃ P : ℝ → ℝ,
      ContDiffOn ℝ 2 P (Icc 0 1) ∧ P 0 = 2 ∧ P 1 = 5 ∧
      ∀ x ∈ Icc (0 : ℝ) 1,
        ∫ Y in (0 : ℝ)..(1 + x),
          (derivWithin P (Icc 0 1) x / 2 * (Y ^ 2 - Y * (1 + x)) + (1 - Y / (1 + x))) =
        ∫ Y in (0 : ℝ)..1,
          (derivWithin P (Icc 0 1) 0 / 2 * (Y ^ 2 - Y) + (1 - Y)) := by
  have hh : ContDiffOn ℝ ∞ (fun x : ℝ => 1 + x) (Icc 0 1) := by fun_prop
  have hp : ∀ x ∈ Icc (0 : ℝ) 1, 0 < 1 + x := fun x hx => by linarith [hx.1]
  have ht := MathlibExt.Physics.reynolds_lubrication (L := 1) (μ := 1) (U := 1)
    (by norm_num) (by norm_num) (fun x => 1 + x) hh hp
  obtain ⟨P, hP⟩ := (ht.2.2.2 2 5).1
  refine ⟨P, hP.1, hP.2.1, hP.2.2.1, ?_⟩
  simpa using (ht.2.2.1 P hP.1).mpr hP.2.2.2

example :
    ∃ (P : ℝ → ℝ) (q : ℝ),
      P 0 = 2 ∧ P 1 = 5 ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        derivWithin P (Icc 0 1) x = 6 / (1 + x) ^ 2 - 12 * q / (1 + x) ^ 3) ∧
      3 = ∫ x in (0 : ℝ)..1, (6 * (1 + x)⁻¹ ^ 2 - 12 * q * (1 + x)⁻¹ ^ 3) ∧
      ∀ P' : ℝ → ℝ,
        ContDiffOn ℝ 2 P' (Icc 0 1) → P' 0 = 2 → P' 1 = 5 →
        (∀ x ∈ Icc (0 : ℝ) 1,
          derivWithin (fun s => (1 + s) ^ 3 * derivWithin P' (Icc 0 1) s) (Icc 0 1) x =
            6 * derivWithin (fun s : ℝ => 1 + s) (Icc 0 1) x) →
        ∀ x ∈ Icc (0 : ℝ) 1, derivWithin P' (Icc 0 1) x = derivWithin P (Icc 0 1) x := by
  have hh : ContDiffOn ℝ ∞ (fun x : ℝ => 1 + x) (Icc 0 1) := by fun_prop
  have hp : ∀ x ∈ Icc (0 : ℝ) 1, 0 < 1 + x := fun x hx => by linarith [hx.1]
  have ht := MathlibExt.Physics.reynolds_lubrication (L := 1) (μ := 1) (U := 1)
    (by norm_num) (by norm_num) (fun x => 1 + x) hh hp
  obtain ⟨P, hP⟩ := (ht.2.2.2 2 5).1
  obtain ⟨q, hd, he⟩ := (ht.2.2.2 2 5).2.2 P hP
  refine ⟨P, q, hP.2.1, hP.2.2.1, by simpa using hd,
    by convert he using 1 <;> norm_num [hP.2.1, hP.2.2.1], ?_⟩
  intro P' hC hP0 hP1 hR x hx
  have heq : EqOn P' P (Icc (0 : ℝ) 1) :=
    (ht.2.2.2 2 5).2.1 P' P ⟨hC, hP0, hP1, by simpa using hR⟩ hP
  exact derivWithin_congr heq (heq hx)

end MathlibExtTest.Physics.ReynoldsLubrication
