/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationDynamics.LogisticPatchCharacteristics
import MathlibExt.LinearAlgebra.Matrix.MMatrix
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open AgeStructuredPatch Set Real MeasureTheory Matrix
open scoped Topology

noncomputable section

private def stock (a z : ℝ) := z * exp (-a) / (1 + z * (1 - exp (-a)))

private lemma hden {a z : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z) : 0 < 1 + z * (1 - exp (-a)) := by
  linarith [mul_nonneg hz (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr ha)))]

private lemma stock_deriv {z : ℝ} (hz : 0 ≤ z) {a : ℝ} (ha : 0 ≤ a) :
    HasDerivAt (fun s => stock s z) (-stock a z - stock a z ^ 2) a := by
  have he : HasDerivAt (fun s : ℝ => exp (-s)) (-exp (-a)) a := by
    simpa using (hasDerivAt_id a).neg.exp
  have hd := (((he.const_sub 1).const_mul z).const_add 1)
  convert (he.const_mul z).div hd (hden ha hz).ne' using 1
  · funext s; rfl
  · unfold stock; field_simp [(hden ha hz).ne']

private def patch (r : ℝ) (hr : 0 < r) : LogisticWindow Unit where
  B := 2
  α := 1
  C := 1
  δ := 1
  Q := 1
  G := fun _ _ _ => -1
  q := fun _ _ => 1
  m := fun a _ => 2 * r * max (a - 1) 0 * exp a
  Y := fun a _ _ => exp (-a)
  Φ := fun a x _ => stock a (x ())
  alpha_pos := by norm_num
  alpha_lt := by norm_num
  rate_nonneg := by norm_num
  crowd_pos := by norm_num
  crowd_bounds := by simp
  metzler := by simp
  row_le := by simp
  diag_le := by simp
  fertility_nonneg := fun a _ _ => by positivity
  fertility_cont := fun _ => by fun_prop
  fertility_early := fun a ha => by ext; simp [max_eq_right (sub_nonpos.mpr ha.2.le)]
  linear_zero := fun x => by ext i; cases i; simp [Matrix.mulVec, dotProduct]
  linear_cont := fun x i => by simp only [Matrix.mulVec, dotProduct, Fintype.sum_unique]; fun_prop
  linear_deriv := fun x a _ i => by
    simpa [Matrix.mulVec, dotProduct, mul_assoc] using ((hasDerivAt_id a).neg.exp.mul_const (x ()))
  flow_zero := fun x _ => by ext i; cases i; simp [stock]
  flow_nonneg := fun x hx a ha _ =>
    div_nonneg (mul_nonneg (hx ()) (exp_pos _).le) (hden ha.1 (hx ())).le
  flow_cont := fun x hx i a ha => (stock_deriv (hx ()) ha.1).continuousAt.continuousWithinAt
  flow_deriv := fun x hx a ha i => by
    simpa [Matrix.mulVec, dotProduct] using stock_deriv (hx ()) ha.1.le

private lemma accessible {r : ℝ} (hr : 0 < r) : ∀ i : Unit, ∃ b ∈ Ioo 0 (patch r hr).B,
    ∃ z ∈ Ioo b (patch r hr).B, 0 < (patch r hr).m z i ∧ ∀ j,
      Relation.ReflTransGen (fun k l => 0 < (patch r hr).G b k l) i j := by
  rintro ⟨⟩
  refine ⟨1/2, by norm_num [patch], 3/2, by norm_num [patch], ?_, ?_⟩
  · change 0 < 2 * r * max ((3:ℝ)/2-1) 0 * exp _
    norm_num; positivity
  · rintro ⟨⟩; exact .refl

private lemma reproduction {r : ℝ} (hr : 0 < r) (i j : Unit) :
    nextGeneration (patch r hr).B (patch r hr).m (patch r hr).Y i j = r := by
  change (∫ a in Ioo (0 : ℝ) 2, 2 * r * max (a - 1) 0 * exp a * exp (-a)) = r
  have hh (a : ℝ) : 2 * r * max (a - 1) 0 * exp a * exp (-a) = 2 * r * max (a - 1) 0 := by
    rw [mul_assoc _ (exp a), ← exp_add, add_neg_cancel, exp_zero, mul_one]
  simp_rw [hh]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
  let f (a : ℝ) := 2 * r * max (a - 1) 0
  have hcont : Continuous f := by dsimp [f]; fun_prop
  change (∫ a in (0 : ℝ)..2, f a) = r
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 1)
    (hcont.intervalIntegrable 1 2)]
  have h0 : (∫ a in (0 : ℝ)..1, f a) = 0 := by
    calc _ = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
           apply intervalIntegral.integral_congr; intro a ha
           rw [uIcc_of_le (by norm_num)] at ha
           simp [f, max_eq_right (sub_nonpos.mpr ha.2)]
         _ = 0 := by simp
  rw [h0, zero_add]
  calc (∫ a in (1 : ℝ)..2, f a) = ∫ a in (1 : ℝ)..2, 2 * r * (a - 1) := by
         apply intervalIntegral.integral_congr; intro a ha
         rw [uIcc_of_le (by norm_num)] at ha
         simp [f, max_eq_left (sub_nonneg.mpr ha.1)]
       _ = r * (2 - 1)^2 - r * (1 - 1)^2 := by
         apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun a => r * (a - 1)^2)
         · intro a _
           convert (((hasDerivAt_id a).sub_const 1).pow 2).const_mul r using 1
           · funext t; rfl
           · dsimp; ring
         · exact (show Continuous (fun a : ℝ => 2 * r * (a - 1)) by fun_prop).intervalIntegrable _ _
       _ = r := by ring

example {x : Unit → ℝ} (hx : 0 ≤ x)
    (h : newbornReturn 2 (patch 1 one_pos).m (patch 1 one_pos).Φ x = x) : x = 0 := by
  have H := (patch 1 one_pos).stationary_dichotomy (accessible one_pos)
  apply H.2.1 _ x hx h
  have he : (nextGeneration (patch 1 one_pos).B (patch 1 one_pos).m (patch 1 one_pos).Y).map
      Complex.ofReal = (1 : Matrix Unit Unit ℂ) := by
    ext i j; cases i; cases j; simp [Matrix.map_apply, reproduction]
  simp only [he, spectrum.spectralRadius_one, le_rfl]

example : ∃! x : Unit → ℝ, 0 ≤ x ∧ x ≠ 0 ∧
    newbornReturn 2 (patch 2 (by norm_num)).m (patch 2 (by norm_num)).Φ x = x := by
  let P := patch 2 (by norm_num)
  let K := nextGeneration P.B P.m P.Y
  have hK (i j : Unit) : K i j = 2 := reproduction (by norm_num) i j
  have h := Matrix.le_spectralRadius_of_smul_le_mulVec (K := K) (z := fun _ => 1)
    (r := 2) (fun i j => by rw [hK]; norm_num) (fun _ => zero_le_one)
    (by intro he; have := congrFun he (); norm_num at this) (by norm_num) (by
      intro i; simp [Matrix.mulVec, dotProduct, hK])
  apply ((P.stationary_dichotomy (accessible (by norm_num : (0:ℝ) < 2))).2.2.1).mpr
  exact lt_of_lt_of_le (by norm_num) h
