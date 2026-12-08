/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LurothConsecutiveDigitsIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

open Filter MeasureTheory MetaMathlibExt Set
open scoped ENNReal

-- A threshold above a constant function gives zero superlevel integrals in two dimensions.
example : volume {x ∈ Ioc (0 : ℝ) 1 | ∃ᶠ _n : ℕ in atTop, (2 : ℝ) ≤ 1} = 0 := by
  apply (volume_lurothConsecutiveDigits_zero_one_integral (m := 2) (fun _ => 1)
    measurable_const (fun _ _ => zero_lt_one) monotoneOn_const 1
    (by simp) (fun _ => 2)).1
  simp

-- In dimension zero the empty product has mass one. A negative threshold is allowed.
example : volume {x ∈ Ioc (0 : ℝ) 1 | ∃ᶠ _n : ℕ in atTop, (-1 : ℝ) ≤ 1} = 1 := by
  apply (volume_lurothConsecutiveDigits_zero_one_integral (m := 0) (fun _ => 1)
    measurable_const (fun _ _ => zero_lt_one) monotoneOn_const 2
    (by norm_num) (fun _ => -1)).2
  norm_num [MeasureTheory.volume_pi, Measure.pi_univ]

-- A single full block event contributes mass one to the series but nothing to the limsup.
example :
    let S (n : ℕ) : Set (Fin 1 → ℕ) := if n = 0 then univ else ∅
    (∑' n, volume {x ∈ Ioc (0 : ℝ) 1 | (fun i : Fin 1 => lurothDigitSeq x i) ∈ S n}) = 1 ∧
      volume {x ∈ Ioc (0 : ℝ) 1 |
        ∃ᶠ n in atTop, (fun i : Fin 1 => lurothDigitSeq x (n + i)) ∈ S n} = 0 := by
  intro S
  constructor
  · rw [tsum_eq_single 0]
    · simp [S, -mem_Ioc]
    · intro n hn
      simp [S, hn]
  · have hf : ¬ ∃ᶠ n : ℕ in atTop, n = 0 := by
      intro h
      obtain ⟨n, hn, hz⟩ := frequently_atTop.1 h 1
      omega
    have hl : {x ∈ Ioc (0 : ℝ) 1 |
        ∃ᶠ n in atTop, (fun i : Fin 1 => lurothDigitSeq x (n + i)) ∈ S n} = ∅ := by
      ext x
      simp [S, hf]
    rw [hl, measure_empty]

-- Zero-length blocks: full events at even indices, empty events at odd indices.
-- The even indices are cofinal, so the limsup is the whole unit interval, independently
-- of Borel–Cantelli. The masses along the even indices also give a divergent subseries.
example :
    let S (n : ℕ) : Set (Fin 0 → ℕ) := if Even n then univ else ∅
    (∑' n, volume {x ∈ Ioc (0 : ℝ) 1 | (fun i : Fin 0 => lurothDigitSeq x i) ∈ S n}) = ∞ ∧
      {x ∈ Ioc (0 : ℝ) 1 |
        ∃ᶠ n in atTop, (fun i : Fin 0 => lurothDigitSeq x (n + i)) ∈ S n} = Ioc 0 1 := by
  intro S
  let a (n : ℕ) := volume {x ∈ Ioc (0 : ℝ) 1 | (fun i : Fin 0 => lurothDigitSeq x i) ∈ S n}
  have ha (k : ℕ) : a (2 * k) = 1 := by simp [a, S, -mem_Ioc]
  constructor
  · have hinj : Function.Injective (fun k : ℕ => 2 * k) := by
      intro i j hij
      change 2 * i = 2 * j at hij
      omega
    have h := tsum_comp_le_tsum_of_injective hinj a
    simp_rw [ha, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero] at h
    exact top_unique h
  · have he : ∃ᶠ n : ℕ in atTop, Even n :=
      frequently_atTop.2 fun k => ⟨2 * k, by omega, even_two_mul k⟩
    ext x
    simp [S, he]

-- Client: the all-full schedule in block length one gives full measure.
example : volume {x ∈ Ioc (0 : ℝ) 1 |
    ∃ᶠ n in atTop, (fun i : Fin 1 => lurothDigitSeq x (n + i)) ∈ (univ : Set (Fin 1 → ℕ))} = 1 := by
  apply (volume_limsup_lurothPreimage_zero_one (fun _ => univ)).2
  simp [-mem_Ioc]
