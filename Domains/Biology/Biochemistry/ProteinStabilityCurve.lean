/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Protein stability curve with constant heat-capacity change

In the two-state unfolding model with a constant heat-capacity change, `proteinStabilityCurve`
integrates the enthalpy and entropy from a melting temperature, giving the Gibbs–Helmholtz
stability curve, and proves the temperature-dependent van 't Hoff equation.
-/

@[expose] public section

namespace Domains.Biology.Biochemistry.ProteinStabilityCurve

/-- **Protein stability curve with constant heat-capacity change.** Let `R > 0` be the gas
constant and `ΔC_p` a real constant, and let `ΔH°, ΔS° : ℝ → ℝ` be the unfolding enthalpy and
entropy, with `dΔH°/dT = ΔC_p` and `dΔS°/dT = ΔC_p / T` at every `T > 0`. Let
`ΔG°(T) = ΔH°(T) - T ΔS°(T)` and `K_NU(T) = exp (-ΔG°(T) / (R T))`, and suppose that
`ΔG°(T_m) = 0` at a melting temperature `T_m > 0`; write `ΔH₀ = ΔH°(T_m)`. Then:

1. for every `T > 0`, `ΔH°(T) = ΔH₀ + ΔC_p (T - T_m)`,
   `ΔS°(T) = ΔH₀ / T_m + ΔC_p ln (T / T_m)`, and
   `ΔG°(T) = -R T ln K_NU(T) = ΔH₀ (1 - T / T_m) + ΔC_p (T - T_m - T ln (T / T_m))`; when
   `ΔC_p = 0`, `ΔG°(T) = ΔH₀ (1 - T / T_m)`;
2. for every `T > 0`, `d ln K_NU / dT = ΔH°(T) / (R T²)`.

Sources: J. Seelig and A. Seelig, "Protein unfolding—thermodynamic perspectives and unfolding
models", International Journal of Molecular Sciences 24(6) (2023), 5457,
https://doi.org/10.3390/ijms24065457, Section 2.2.1, Eqs. (8)–(10); P. Masson and
S. Lushchekina, "Conformational stability and denaturation processes of proteins investigated by
electrophoresis under extreme conditions", Molecules 27(20) (2022), 6861,
https://doi.org/10.3390/molecules27206861, Section 6.1, Eq. (18). -/
theorem proteinStabilityCurve {R ΔCp Tm : ℝ} (hR : 0 < R) (hTm : 0 < Tm) (ΔH ΔS : ℝ → ℝ)
    (hH : ∀ T : ℝ, 0 < T → HasDerivAt ΔH ΔCp T)
    (hS : ∀ T : ℝ, 0 < T → HasDerivAt ΔS (ΔCp / T) T)
    (hm : ΔH Tm - Tm * ΔS Tm = 0) :
    let ΔH₀ := ΔH Tm
    let ΔG : ℝ → ℝ := fun T => ΔH T - T * ΔS T
    let K : ℝ → ℝ := fun T => Real.exp (-ΔG T / (R * T))
    (∀ T : ℝ, 0 < T →
      ΔH T = ΔH₀ + ΔCp * (T - Tm) ∧ ΔS T = ΔH₀ / Tm + ΔCp * Real.log (T / Tm) ∧
        ΔG T = -(R * T) * Real.log (K T) ∧
        ΔG T = ΔH₀ * (1 - T / Tm) + ΔCp * (T - Tm - T * Real.log (T / Tm))) ∧
    (ΔCp = 0 → ∀ T : ℝ, 0 < T → ΔG T = ΔH₀ * (1 - T / Tm)) ∧
    ∀ T : ℝ, 0 < T → HasDerivAt (fun T => Real.log (K T)) (ΔH T / (R * T ^ 2)) T := by
  intro ΔH₀ ΔG K
  have hopen : IsOpen (Set.Ioi (0 : ℝ)) := isOpen_Ioi
  have hconn : IsPreconnected (Set.Ioi (0 : ℝ)) := isPreconnected_Ioi
  -- Integrating `dΔH°/dT = ΔC_p` from `T_m`.
  have hHval (T : ℝ) (hT : 0 < T) : ΔH T = ΔH₀ + ΔCp * (T - Tm) := by
    have hd (x : ℝ) (hx : 0 < x) : HasDerivAt (fun x => ΔH x - ΔCp * (x - Tm)) 0 x := by
      have := (hH x hx).sub (((hasDerivAt_id' x).sub_const Tm).const_mul ΔCp)
      convert this using 1
      ring
    have := hopen.is_const_of_deriv_eq_zero hconn
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hd x hx).deriv) hT hTm
    simp only [sub_self, mul_zero, sub_zero] at this
    simp only [ΔH₀]
    linarith
  -- Integrating `dΔS°/dT = ΔC_p / T` from `T_m`, where `ΔS°(T_m) = ΔH₀ / T_m`.
  have hSval (T : ℝ) (hT : 0 < T) : ΔS T = ΔH₀ / Tm + ΔCp * Real.log (T / Tm) := by
    have hd (x : ℝ) (hx : 0 < x) :
        HasDerivAt (fun x => ΔS x - ΔCp * Real.log (x / Tm)) 0 x := by
      have hl : HasDerivAt (fun x => Real.log (x / Tm)) (1 / x) x := by
        have := ((hasDerivAt_id' x).div_const Tm).log (by positivity)
        convert this using 1
        field_simp
      have := (hS x hx).sub (hl.const_mul ΔCp)
      convert this using 1
      field_simp
      ring
    have := hopen.is_const_of_deriv_eq_zero hconn
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hd x hx).deriv) hT hTm
    rw [div_self hTm.ne', Real.log_one, mul_zero, sub_zero] at this
    have hSm : ΔS Tm = ΔH₀ / Tm := by
      simp only [ΔH₀]
      field_simp
      linarith
    linarith
  have hG (T : ℝ) (hT : 0 < T) :
      ΔG T = ΔH₀ * (1 - T / Tm) + ΔCp * (T - Tm - T * Real.log (T / Tm)) := by
    simp only [ΔG]
    rw [hHval T hT, hSval T hT]
    generalize Real.log (T / Tm) = L
    field_simp
    ring
  refine ⟨fun T hT => ⟨hHval T hT, hSval T hT, ?_, hG T hT⟩, fun h0 T hT => ?_, fun T hT => ?_⟩
  · simp only [K]
    rw [Real.log_exp]
    field_simp
  · rw [hG T hT, h0]
    ring
  · -- `ln K_NU = -ΔG° / (R T)` and `dΔG°/dT = -ΔS°`.
    have hfun : (fun T => Real.log (K T)) = fun T => -ΔG T / (R * T) :=
      funext fun T => Real.log_exp _
    rw [hfun]
    have hGd : HasDerivAt ΔG (ΔCp - (1 * ΔS T + T * (ΔCp / T))) T :=
      (hH T hT).sub ((hasDerivAt_id' T).mul (hS T hT))
    have h2 : HasDerivAt (fun T : ℝ => R * T) R T := by
      simpa using (hasDerivAt_id T).const_mul R
    have h := hGd.neg.div h2 (by positivity)
    convert h using 1
    simp only [ΔG, Pi.neg_apply]
    field_simp
    ring

end Domains.Biology.Biochemistry.ProteinStabilityCurve
