/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SIRNonConserving
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Tests for the non-population-conserving SIR model: explicit solutions of both models, the
reduction of the model with imports to the plain model at `ν = 0`, and non-vacuity witnesses for
`closed_form_solution`: with `λ = 2`, `γ = 1`, `S(0) = 9` and `I(0) = 1` (peak at
`T_max = log 9`, peak height `25 / 9`); for the branch of the peak equation whose logarithm has a
negative argument (`λ ≡ 1`, `γ ≡ 2`, peak at `T = 0`); and with imports at `ν = 1` from
`S(0) = I(0) = 1`. -/

open Real Set

namespace DomainsTest.Biology.Epidemiology.SIRNonConserving

open Domains.Biology.Epidemiology.SIRNonConserving

/-- With `λ = γ = 1` and `S(0) = I(0) = 1`, `S(t) = I(t) = e^{-t/2}` solves the SIR-NC model:
the ratio `S / I` stays `1`, so `I' = (λ / 2 - γ) I`. -/
example : IsSolution (fun _ => 1) (fun _ => 1) (fun t => exp (-t / 2)) (fun t => exp (-t / 2))
    where
  hasDerivAt_susceptible t _ := by
    have h : HasDerivAt (fun u => exp (-u / 2)) (exp (-t / 2) * (-1 / 2)) t :=
      ((hasDerivAt_neg t).div_const 2).exp
    convert h using 1
    have := exp_pos (-t / 2)
    field_simp
    ring
  hasDerivAt_infected t _ := by
    have h : HasDerivAt (fun u => exp (-u / 2)) (exp (-t / 2) * (-1 / 2)) t :=
      ((hasDerivAt_neg t).div_const 2).exp
    convert h using 1
    have := exp_pos (-t / 2)
    field_simp
    ring

/-- The disease-free state solves the SIR-NC model for any rates. -/
example (lam γ : ℝ → ℝ) (S₀ : ℝ) : IsSolution lam γ (fun _ => S₀) (fun _ => 0) where
  hasDerivAt_susceptible t _ := by simpa using hasDerivAt_const t S₀
  hasDerivAt_infected t _ := by simpa using hasDerivAt_const t (0 : ℝ)

/-- Without susceptibles, the infectives of the model with imports decay at rate `γ`. -/
example : IsImportSolution 2 1 1 (fun _ => 0) (fun t => exp (-t)) where
  hasDerivAt_susceptible t _ := by simpa using hasDerivAt_const t (0 : ℝ)
  hasDerivAt_infected t _ := by simpa using (hasDerivAt_neg t).exp

/-- Without imports, the model with imports is the SIR-NC model with constant rates. -/
example (lam γ : ℝ) (S I : ℝ → ℝ) :
    IsImportSolution lam γ 0 S I ↔ IsSolution (fun _ => lam) (fun _ => γ) S I :=
  ⟨fun h => ⟨fun t ht => by simpa using h.hasDerivAt_susceptible t ht,
      fun t ht => by simpa using h.hasDerivAt_infected t ht⟩,
    fun h => ⟨fun t ht => by simpa using h.hasDerivAt_susceptible t ht,
      fun t ht => by simpa using h.hasDerivAt_infected t ht⟩⟩

/-- **Non-vacuity witness.** With `λ = 2`, `γ = 1`, `S(0) = 9` and `I(0) = 1`, a solution exists,
an outbreak occurs, the infectives peak at `T_max = log 9 > 0`, where `I'(T_max) = 0`, and the
peak height is `I(log 9) = ((1 + 9 e^{-log 9}) / 10)^{-2} e^{-log 9} = 25 / 9`. -/
example : ∃ S I : ℝ → ℝ, IsSolution (fun _ => 2) (fun _ => 1) S I ∧ S 0 = 9 ∧ I 0 = 1 ∧
    0 < deriv I 0 ∧ 0 < log 9 ∧ HasDerivAt I 0 (log 9) ∧ StrictMonoOn I (Icc 0 (log 9)) ∧
    StrictAntiOn I (Ici (log 9)) ∧ I (log 9) = 25 / 9 := by
  obtain ⟨⟨⟨S, I, h, hS, hI⟩, hall⟩, -, -⟩ :=
    closed_form_solution (lam := 2) (γ := 1) (S₀ := 9) (I₀ := 1) one_pos (by norm_num) one_pos
  obtain ⟨-, -, hout, hform, hpeak, -⟩ := hall S I h hS hI
  have hlog : 0 < log 9 := log_pos (by norm_num)
  have hT : log 9 = posLog (9 / 1 * (2 - 1) / 1) / (2 - 1) := by
    norm_num [Real.posLog, hlog.le]
  obtain ⟨hmono, hanti, -, hd, -⟩ := hpeak (by norm_num) (log 9) hT
  refine ⟨S, I, h, hS, hI, hout.2 (by norm_num), hlog, hd (by norm_num), hmono, hanti, ?_⟩
  rw [(hform (by norm_num) (log 9) hlog.le).1]
  have he : exp (-(2 - 1) * log 9) = 1 / 9 := by
    rw [show -(2 - 1) * log 9 = -log 9 by ring, exp_neg, exp_log (by norm_num)]
    norm_num
  have he' : exp (-1 * log 9) = 1 / 9 := by
    rw [show -1 * log 9 = -log 9 by ring, exp_neg, exp_log (by norm_num)]
    norm_num
  rw [he, he', show -((2 : ℝ) / (2 - 1)) = -(2 : ℕ) by norm_num, rpow_neg (by norm_num),
    rpow_natCast]
  norm_num

/-- **Non-vacuity of the peak equation.** For the constant rates `λ(t) = 2` and `γ(t) = 1`, read as
time-dependent rates, the peak time `log 9` of the solution from `S(0) = 9`, `I(0) = 1` solves
`∫₀^{log 9} (λ - γ) = (log (9 (λ - γ) / γ))⁺`. -/
example : ∃ S I : ℝ → ℝ, IsSolution (fun _ => 2) (fun _ => 1) S I ∧ S 0 = 9 ∧ I 0 = 1 ∧
    ∫ t in (0 : ℝ)..log 9, ((fun _ => (2 : ℝ)) t - (fun _ => (1 : ℝ)) t) =
      if 1 < 9 / 1 * ((2 : ℝ) - 1) / 1 then log (9 / 1 * ((2 : ℝ) - 1) / 1) else 0 := by
  obtain ⟨⟨⟨S, I, h, hS, hI⟩, hall⟩, htime, -⟩ :=
    closed_form_solution (lam := 2) (γ := 1) (S₀ := 9) (I₀ := 1) one_pos (by norm_num) one_pos
  obtain ⟨-, -, -, -, hpeak, -⟩ := hall S I h hS hI
  have hlog : 0 < log 9 := log_pos (by norm_num)
  have hT : log 9 = posLog (9 / 1 * (2 - 1) / 1) / (2 - 1) := by
    norm_num [Real.posLog, hlog.le]
  obtain ⟨-, -, hmax, -, -⟩ := hpeak (by norm_num) (log 9) hT
  obtain ⟨-, huniq⟩ := htime (fun _ => 2) (fun _ => 1) continuous_const continuous_const
  refine ⟨S, I, h, hS, hI, (huniq S I h hS hI).2 (fun _ _ => by norm_num) (log 9) hlog.le
    fun t ht => ?_⟩
  rcases eq_or_ne t (log 9) with rfl | hne
  · exact le_rfl
  · exact (hmax t ht hne).le

/-- **Non-vacuity of the corrected branch of the peak equation.** For the constant rates
`λ(t) = 1` and `γ(t) = 2`, read as time-dependent rates, the solution from `S(0) = 9`, `I(0) = 1`
is largest at `T = 0`, since `λ < γ`. There the argument `9 (λ(0) - γ(0)) / γ(0) = -9 / 2` of the
logarithm is negative, both sides of the peak equation are `0`, and the theorem gives the
equation. -/
example : ∃ S I : ℝ → ℝ, IsSolution (fun _ => 1) (fun _ => 2) S I ∧ S 0 = 9 ∧ I 0 = 1 ∧
    (∀ t, 0 ≤ t → I t ≤ I 0) ∧ 9 / 1 * ((1 : ℝ) - 2) / 2 = -9 / 2 ∧
    ∫ t in (0 : ℝ)..0, ((fun _ => (1 : ℝ)) t - (fun _ => (2 : ℝ)) t) = 0 ∧
    (if 1 < 9 / 1 * ((1 : ℝ) - 2) / 2 then log (9 / 1 * ((1 : ℝ) - 2) / 2) else 0) = 0 ∧
    ∫ t in (0 : ℝ)..0, ((fun _ => (1 : ℝ)) t - (fun _ => (2 : ℝ)) t) =
      if 1 < 9 / 1 * ((1 : ℝ) - 2) / 2 then log (9 / 1 * ((1 : ℝ) - 2) / 2) else 0 := by
  obtain ⟨⟨⟨S, I, h, hS, hI⟩, hall⟩, htime, -⟩ :=
    closed_form_solution (lam := 1) (γ := 2) (S₀ := 9) (I₀ := 1) two_pos (by norm_num) one_pos
  obtain ⟨-, -, -, -, -, hdec⟩ := hall S I h hS hI
  obtain ⟨hanti, -⟩ := hdec (by norm_num)
  have hmax : ∀ t, 0 ≤ t → I t ≤ I 0 := fun t ht => by
    rcases ht.eq_or_lt with rfl | hpos
    · exact le_rfl
    · exact (hanti (show (0 : ℝ) ∈ Ici 0 from le_rfl) (show t ∈ Ici 0 from ht) hpos).le
  obtain ⟨-, huniq⟩ := htime (fun _ => 1) (fun _ => 2) continuous_const continuous_const
  exact ⟨S, I, h, hS, hI, hmax, by norm_num, by simp, by norm_num,
    (huniq S I h hS hI).2 (fun _ _ => by norm_num) 0 le_rfl hmax⟩

/-- **Non-vacuity with imports.** With `λ = 2`, `γ = 1`, `ν = 1` and `S(0) = I(0) = 1`, the
conditions of the clause with imports hold, `C₁ = 1 / 3`, and a solution exists whose susceptibles
are `S(t) = ((1 + e^{-2t} / 3) / (4 / 3))^{-2} e^{-3t}`. -/
example : ∃ S I : ℝ → ℝ, IsImportSolution 2 1 1 S I ∧ S 0 = 1 ∧ I 0 = 1 ∧ ∀ t, 0 ≤ t →
    S t = ((1 + 1 / 3 * exp (-(2 - 1 + 1) * t)) / (1 + 1 / 3)) ^ (-((2 : ℝ) / (2 - 1))) *
      exp (-(2 + 1) * t) := by
  obtain ⟨-, -, himport⟩ :=
    closed_form_solution (lam := 2) (γ := 1) (S₀ := 1) (I₀ := 1) one_pos one_pos one_pos
  obtain ⟨⟨S, I, h, hS, hI⟩, hall⟩ := himport 1 zero_le_one (by norm_num) (by norm_num)
    (by norm_num) (1 / 3) (by norm_num)
  exact ⟨S, I, h, hS, hI, fun t ht => by simpa using (hall S I h hS hI t ht).1⟩

end DomainsTest.Biology.Epidemiology.SIRNonConserving
