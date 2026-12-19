/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-state unfolding equilibrium and the van 't Hoff slope at the melting temperature

In the constant-enthalpy two-state unfolding model `N ⇌ U`, `twoStateUnfolding_vanHoff` proves the
van 't Hoff equation for the equilibrium constant and the unfolded fraction, its integrated form,
when a unique melting temperature exists and its value `ΔH° / ΔS°`, and the slope `ΔH° / (4 R T_m²)`
of the melting curve at the midpoint.
-/

@[expose] public section

namespace Domains.Biology.Biochemistry.TwoStateUnfoldingVanHoff

/-- **Two-state unfolding equilibrium and the van 't Hoff slope at the melting temperature.** Let
`R > 0` be the gas constant and let `ΔH°, ΔS°` be real constants (the constant-enthalpy two-state
unfolding model `N ⇌ U`). For `T > 0` let `ΔG°(T) = ΔH° - T ΔS°`, let
`K_NU(T) = exp (-ΔG°(T) / (R T))` be the equilibrium constant and let
`Θ_U(T) = K_NU(T) / (1 + K_NU(T))` be the unfolded fraction. Then:

1. for every `T > 0`, `d ln K_NU / dT = ΔH° / (R T²)` and
   `dΘ_U / dT = Θ_U(T) (1 - Θ_U(T)) ΔH° / (R T²)`; and for all `T_ref, T > 0`,
   `K_NU(T) = K_NU(T_ref) exp (-(ΔH° / R) (1/T - 1/T_ref))`;
2. for `T > 0`, `Θ_U(T) = 1/2` if and only if `K_NU(T) = 1`, if and only if `ΔG°(T) = 0`. A
   unique `T_m > 0` with `Θ_U(T_m) = 1/2` exists if and only if `ΔS° ≠ 0` and `ΔH° / ΔS° > 0`,
   and when `ΔS° ≠ 0` every such `T_m` equals `ΔH° / ΔS°`. If `ΔH° = ΔS° = 0`, then
   `Θ_U(T) = 1/2` for every `T > 0`; if `ΔS° = 0 ≠ ΔH°`, or if `ΔS° ≠ 0` and `ΔH° / ΔS° ≤ 0`, then
   `Θ_U(T) ≠ 1/2` for every `T > 0`;
3. if `ΔS° ≠ 0` and `T_m = ΔH° / ΔS° > 0`, then `K_NU(T) = exp (-(ΔH° / R) (1/T - 1/T_m))` for
   every `T > 0`, and `dΘ_U / dT = ΔH° / (4 R T_m²)` at `T = T_m`.

Sources: J. Seelig and A. Seelig, "Protein unfolding—thermodynamic perspectives and unfolding
models", International Journal of Molecular Sciences 24(6) (2023), 5457,
https://doi.org/10.3390/ijms24065457, Section 2.2.1, Eqs. (4)–(7) and (11); P. Masson and
S. Lushchekina, "Conformational stability and denaturation processes of proteins investigated by
electrophoresis under extreme conditions", Molecules 27(20) (2022), 6861,
https://doi.org/10.3390/molecules27206861, Section 6.1, Eqs. (18), (23) and (24). -/
theorem twoStateUnfolding_vanHoff {R ΔH ΔS : ℝ} (hR : 0 < R) :
    let K : ℝ → ℝ := fun T => Real.exp (-(ΔH - T * ΔS) / (R * T))
    let Θ : ℝ → ℝ := fun T => K T / (1 + K T)
    ((∀ T : ℝ, 0 < T →
        HasDerivAt (fun T => Real.log (K T)) (ΔH / (R * T ^ 2)) T ∧
          HasDerivAt Θ (Θ T * (1 - Θ T) * (ΔH / (R * T ^ 2))) T) ∧
      ∀ Tref T : ℝ, 0 < Tref → 0 < T →
        K T = K Tref * Real.exp (-(ΔH / R) * (1 / T - 1 / Tref))) ∧
    ((∀ T : ℝ, 0 < T → (Θ T = 1 / 2 ↔ K T = 1) ∧ (K T = 1 ↔ ΔH - T * ΔS = 0)) ∧
      ((∃! Tm : ℝ, 0 < Tm ∧ Θ Tm = 1 / 2) ↔ ΔS ≠ 0 ∧ 0 < ΔH / ΔS) ∧
      (∀ Tm : ℝ, 0 < Tm → Θ Tm = 1 / 2 → ΔS ≠ 0 → Tm = ΔH / ΔS) ∧
      (ΔH = 0 → ΔS = 0 → ∀ T : ℝ, 0 < T → Θ T = 1 / 2) ∧
      ((ΔS = 0 ∧ ΔH ≠ 0) ∨ (ΔS ≠ 0 ∧ ΔH / ΔS ≤ 0) → ∀ T : ℝ, 0 < T → Θ T ≠ 1 / 2)) ∧
    (ΔS ≠ 0 → 0 < ΔH / ΔS →
      (∀ T : ℝ, 0 < T → K T = Real.exp (-(ΔH / R) * (1 / T - 1 / (ΔH / ΔS)))) ∧
        HasDerivAt Θ (ΔH / (4 * R * (ΔH / ΔS) ^ 2)) (ΔH / ΔS)) := by
  intro K Θ
  -- The exponent `g T = -(ΔH - T ΔS) / (R T)` and its derivative.
  set g : ℝ → ℝ := fun T => -(ΔH - T * ΔS) / (R * T) with hg
  have hKg (T : ℝ) : K T = Real.exp (g T) := rfl
  have hKpos (T : ℝ) : 0 < K T := Real.exp_pos _
  have hgd (T : ℝ) (hT : 0 < T) : HasDerivAt g (ΔH / (R * T ^ 2)) T := by
    have h1 : HasDerivAt (fun T : ℝ => -(ΔH - T * ΔS)) ΔS T := by
      have h := ((hasDerivAt_id T).mul_const ΔS).sub_const ΔH
      convert h using 1
      · funext x
        simp only [id]
        ring
      · simp
    have h2 : HasDerivAt (fun T : ℝ => R * T) R T := by
      simpa using (hasDerivAt_id T).const_mul R
    have h3 := h1.div h2 (by positivity)
    convert h3 using 1
    field_simp
    ring
  have hgval (T : ℝ) (hT : 0 < T) : g T = -(ΔH / R) / T + ΔS / R := by
    simp only [g]
    field_simp
    ring
  -- Part 1.
  have hlog (T : ℝ) (hT : 0 < T) :
      HasDerivAt (fun T => Real.log (K T)) (ΔH / (R * T ^ 2)) T := by
    have : (fun T => Real.log (K T)) = g := funext fun T => Real.log_exp _
    rw [this]
    exact hgd T hT
  have hΘd (T : ℝ) (hT : 0 < T) :
      HasDerivAt Θ (Θ T * (1 - Θ T) * (ΔH / (R * T ^ 2))) T := by
    have hK : HasDerivAt K (K T * (ΔH / (R * T ^ 2))) T := by
      have := (hgd T hT).exp
      simpa [hKg, mul_comm] using this
    have h1 : (1 + K T) ≠ 0 := by have := hKpos T; positivity
    have h2 : HasDerivAt (fun x => 1 + K x) (K T * (ΔH / (R * T ^ 2))) T := hK.const_add 1
    have h := hK.div h2 h1
    convert h using 1
    simp only [Θ]
    field_simp
  have href (Tref T : ℝ) (hTref : 0 < Tref) (hT : 0 < T) :
      K T = K Tref * Real.exp (-(ΔH / R) * (1 / T - 1 / Tref)) := by
    rw [hKg, hKg, ← Real.exp_add, hgval T hT, hgval Tref hTref]
    congr 1
    ring
  -- Part 2.
  have hhalf (T : ℝ) (hT : 0 < T) : (Θ T = 1 / 2 ↔ K T = 1) ∧ (K T = 1 ↔ ΔH - T * ΔS = 0) := by
    have hK1 : 0 < 1 + K T := by linarith [hKpos T]
    constructor
    · simp only [Θ]
      rw [div_eq_iff hK1.ne']
      constructor <;> intro h <;> linarith
    · rw [hKg, Real.exp_eq_one_iff]
      simp only [g]
      rw [div_eq_zero_iff, neg_eq_zero]
      constructor
      · rintro (h | h)
        · exact h
        · exact absurd h (by positivity)
      · intro h
        exact Or.inl h
  have hmid (T : ℝ) (hT : 0 < T) : Θ T = 1 / 2 ↔ ΔH = T * ΔS := by
    rw [(hhalf T hT).1, (hhalf T hT).2, sub_eq_zero]
  have hTm (Tm : ℝ) (hTm : 0 < Tm) (h : Θ Tm = 1 / 2) (hS : ΔS ≠ 0) : Tm = ΔH / ΔS := by
    rw [hmid Tm hTm] at h
    field_simp
    linarith
  refine ⟨⟨fun T hT => ⟨hlog T hT, hΘd T hT⟩, href⟩, ⟨hhalf, ?_, hTm, ?_, ?_⟩, ?_⟩
  · constructor
    · rintro ⟨Tm, ⟨hTm0, hTmh⟩, huniq⟩
      have hS : ΔS ≠ 0 := by
        intro hS
        have hH : ΔH = 0 := by rw [hmid Tm hTm0, hS, mul_zero] at hTmh; exact hTmh
        have h2 : 0 < 2 * Tm := by linarith
        have := huniq (2 * Tm) ⟨h2, by rw [hmid _ h2, hS, hH, mul_zero]⟩
        linarith
      refine ⟨hS, ?_⟩
      rw [← hTm Tm hTm0 hTmh hS]
      exact hTm0
    · rintro ⟨hS, hpos⟩
      refine ⟨ΔH / ΔS, ⟨hpos, ?_⟩, fun T hT => hTm T hT.1 hT.2 hS⟩
      rw [hmid _ hpos]
      field_simp
  · intro hH hS T hT
    rw [hmid T hT, hH, hS, mul_zero]
  · rintro (⟨hS, hH⟩ | ⟨hS, hle⟩) T hT h
    · rw [hmid T hT, hS, mul_zero] at h
      exact hH h
    · have := hTm T hT h hS
      linarith
  -- Part 3.
  · intro hS hpos
    have hK1 : K (ΔH / ΔS) = 1 :=
      (hhalf _ hpos).2.mpr (by rw [div_mul_cancel₀ ΔH hS, sub_self])
    refine ⟨fun T hT => ?_, ?_⟩
    · rw [href (ΔH / ΔS) T hpos hT, hK1, one_mul]
    · have hΘ : Θ (ΔH / ΔS) = 1 / 2 := (hhalf _ hpos).1.mpr hK1
      convert hΘd _ hpos using 1
      rw [hΘ]
      field_simp
      ring

end Domains.Biology.Biochemistry.TwoStateUnfoldingVanHoff
