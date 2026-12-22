/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.IntegratedCoordinatePartials
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.FinCases

open Set MeasureTheory IntegratedCoordinatePartials Metric

-- Jiří Lebl, Basic Analysis II, v6.3, §9.1, Exercise 9.1.5, p. 68, https://www.jirka.org/ra/.
-- Use the exercise's argument order and the interval integral, with continuity needed only on
-- the closed strip and coordinate derivatives only in its open parameter directions.
example {n : ℕ} {U : Set (Fin n → ℝ)} (hu : IsOpen U) (f : ℝ → (Fin n → ℝ) → ℝ)
    (d : Fin n → ℝ → (Fin n → ℝ) → ℝ) (hf : ContinuousOn f.uncurry (Icc 0 1 ×ˢ U))
    (hd : ∀ i, ∀ x ∈ U, ∀ t ∈ Icc 0 1, HasLineDerivAt ℝ (f t) (d i t x) x (Pi.single i 1))
    (hc : ∀ i, ContinuousOn (d i).uncurry (Icc 0 1 ×ˢ U)) :
    ContDiffOn ℝ 1 (fun x => ∫ t in (0 : ℝ)..1, f t x) U := by
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  have swap {g : ℝ → (Fin n → ℝ) → ℝ} (h : ContinuousOn g.uncurry (Icc 0 1 ×ˢ U)) :
      ContinuousOn (Function.uncurry fun x t => g t x) (U ×ˢ Icc 0 1) :=
    h.comp continuous_swap.continuousOn (fun _ hp => ⟨hp.2, hp.1⟩)
  exact (integral_c1 hu isCompact_Icc volume measurableSet_Ioc measure_Ioc_lt_top.ne
    Ioc_subset_Icc_self (swap hf) hd (fun i => swap (hc i))).1

private abbrev P := Fin 2 → ℝ
private noncomputable def f (x : P) (t : ℝ) := x 0 * |t| + x 1 * (1 - |t|)
private noncomputable def d (i : Fin 2) (_ : P) (t : ℝ) := if i = 0 then |t| else 1 - |t|
private abbrev K := Icc (-1 : ℝ) 1

private theorem contF : ContinuousOn f.uncurry (univ ×ˢ K) := by
  unfold Function.uncurry f; fun_prop

private theorem contD (i : Fin 2) : ContinuousOn (d i).uncurry (univ ×ˢ K) := by
  change ContinuousOn (fun p : P × ℝ => if i = 0 then |p.2| else 1 - |p.2|) _
  split_ifs <;> fun_prop

private theorem lineD (i : Fin 2) (x : P) (_ : x ∈ univ) (t : ℝ) (_ : t ∈ K) :
    HasLineDerivAt ℝ (fun z => f z t) (d i x t) x (Pi.single i 1) := by
  let L := fun i : Fin 2 => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i
  have H := (((L 0).hasFDerivAt (x := x)).mul_const |t|).fun_add
    (((L 1).hasFDerivAt (x := x)).mul_const (1 - |t|))
  have h := H.hasLineDerivAt (Pi.single i 1)
  fin_cases i <;> simpa [f, L, d, Pi.single_apply, smul_eq_mul] using h

-- Sample at the kink t=0. Parameter differentiation does not require a t-derivative there.
-- Against the point mass the integrated derivative sends an increment v to its second entry.
example (x v : P) : fderiv ℝ (fun z => ∫ t in K, f z t ∂Measure.dirac 0) x v = v 1 := by
  have h := (integral_c1 isOpen_univ isCompact_Icc (Measure.dirac (0 : ℝ)) measurableSet_Icc
    (measure_ne_top _ _) Subset.rfl contF lineD contD).2 x (mem_univ x)
  rw [h.fderiv]; norm_num [Fin.sum_univ_two, setIntegral_dirac, d, smul_eq_mul, K]

-- Pick the radius before the atom or the integration set: the same radius controls the
-- normalized error for both endpoints and every intervening point mass, even at the kink.
example (p : P) (ε : ℝ) (he : 0 < ε) : ∃ r > 0, ∀ x ∈ ball p r, ∀ y ∈ ball p r,
    ∀ t ∈ K, |f y t - f x t - ∑ i, (y i - x i) * d i p t| ≤ ε * ‖y - x‖ := by
  obtain ⟨r, hr, h⟩ := uniform_remainder isOpen_univ isCompact_Icc (mem_univ p) contF lineD contD he
  refine ⟨r, hr, fun x hx y hy t ht => ?_⟩
  have H := h x hx y hy (Measure.dirac t) K measurableSet_Icc Subset.rfl (measure_ne_top _ _)
  simpa [setIntegral_dirac, ht, Measure.real_def, Measure.dirac_apply' _ measurableSet_Icc,
    Real.norm_eq_abs, smul_eq_mul] using H
