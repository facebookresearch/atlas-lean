/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.NhdsWithin

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Basic reproduction number of the SARIIqSq model

The new-infection matrix `F` (`infectionMatrix`) and transfer matrix `V` (`transferMatrix`)
of the SARIIqSq quarantine model at the infection-free state, with infected compartments
`(A, I, I_q)`. The main result `R0_eq_and_tendsto_perfect_tracing` states that, with
transmission probability `0 < βs ≤ 1`, traced fraction `0 ≤ ρs < 1`, nonnegative contact,
progression, isolation and recovery rates, positive total exit rates from `A` and `I` and
positive recovery rate from `I_q`, the basic reproduction number `R₀ = ρ(F V⁻¹)` equals
`βs * (1 - ρs) * εs * γa / ((γa + ξa) * (γi + ξi))`, and tends to `0` as the tracing
fraction approaches `1` through `[0, 1)`. The proof inverts `V` explicitly; `F V⁻¹` is
then an outer product, so its spectral radius is the inner product of the two factors,
and the limit follows by continuity of the resulting expression in `ρs`.

Source: K. Sarkar, S. Khajanchi and J. J. Nieto, "Modeling and forecasting the COVID-19
pandemic in India", Chaos, Solitons & Fractals (2020), Section 2, system (1), and
Section 2.1, Equation (3), https://doi.org/10.1016/j.chaos.2020.110049 (PMCID: PMC7321056).
-/

@[expose] public section

namespace WantedExt.Biology.SARIIqSqReproductionNumberWanted

open Filter Topology
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

/-- New-infection matrix `F` of the SARIIqSq model at `S/N = 1`, with infected compartments
ordered `(A, I, I_q)`: `F = !![0, βs * (1 - ρs) * εs, 0; 0, 0, 0; 0, βs * ρs * εs, 0]`, where
`βs` is the transmission probability per contact, `εs` the contact rate and `ρs` the traced
fraction of exposed contacts. Only `I` generates infections: untraced infected contacts enter
`A`, and traced infected contacts enter `I_q` directly.

Source: K. Sarkar, S. Khajanchi and J. J. Nieto, "Modeling and forecasting the COVID-19
pandemic in India", Chaos, Solitons & Fractals (2020), Section 2.1,
https://doi.org/10.1016/j.chaos.2020.110049 (PMCID: PMC7321056). -/
def infectionMatrix (βs ρs εs : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, βs * (1 - ρs) * εs, 0;
     0, 0, 0;
     0, βs * ρs * εs, 0]

/-- Transfer matrix `V` of the SARIIqSq model with natural mortality `δ = 0`, in the order
`(A, I, I_q)`: `V = !![γa + ξa, 0, 0; -γa, γi + ξi, 0; 0, -γi, ξq]`, where `γa` is the
progression rate from `A` to `I`, `γi` the rate from `I` to `I_q`, and `ξa`, `ξi`, `ξq` the
recovery rates of `A`, `I` and `I_q`.

Source: K. Sarkar, S. Khajanchi and J. J. Nieto, "Modeling and forecasting the COVID-19
pandemic in India", Chaos, Solitons & Fractals (2020), Section 2.1,
https://doi.org/10.1016/j.chaos.2020.110049 (PMCID: PMC7321056). -/
def transferMatrix (γa γi ξa ξi ξq : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![γa + ξa, 0, 0;
     -γa, γi + ξi, 0;
     0, -γi, ξq]

private theorem R0_eq
    (βs ρs εs γa γi ξa ξi ξq : ℝ)
    (hβs_pos : 0 < βs) (hρs_lt_one : ρs < 1)
    (hεs : 0 ≤ εs) (hγa : 0 ≤ γa) (hξq : 0 < ξq)
    (hA_exit : 0 < γa + ξa) (hI_exit : 0 < γi + ξi) :
    R0 (infectionMatrix βs ρs εs) (transferMatrix γa γi ξa ξi ξq) =
      βs * (1 - ρs) * εs * γa / ((γa + ξa) * (γi + ξi)) := by
  have hinv :
      (transferMatrix γa γi ξa ξi ξq)⁻¹ =
        !![1 / (γa + ξa), 0, 0;
           γa / ((γa + ξa) * (γi + ξi)), 1 / (γi + ξi), 0;
           γa * γi / ((γa + ξa) * (γi + ξi) * ξq),
             γi / ((γi + ξi) * ξq), 1 / ξq] := by
    apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [transferMatrix, Matrix.mul_apply, Fin.sum_univ_succ] <;>
      field_simp [hA_exit.ne', hI_exit.ne', hξq.ne'] <;> ring
  let wa : ℝ := βs * (1 - ρs) * εs
  let wb : ℝ := βs * ρs * εs
  let r0 : ℝ := γa / ((γa + ξa) * (γi + ξi))
  let r1 : ℝ := 1 / (γi + ξi)
  let u : Fin 3 → ℂ := ![((wa : ℝ) : ℂ), 0, ((wb : ℝ) : ℂ)]
  let v : Fin 3 → ℂ := ![((r0 : ℝ) : ℂ), ((r1 : ℝ) : ℂ), 0]
  have hK :
      ((infectionMatrix βs ρs εs * (transferMatrix γa γi ξa ξi ξq)⁻¹).map
          (algebraMap ℝ ℂ)) = Matrix.vecMulVec u v := by
    rw [hinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [infectionMatrix, Matrix.map_apply, Matrix.vecMulVec, u, v, wa, wb, r0, r1]
  let r : ℝ := wa * r0
  have hr : 0 ≤ r := by
    have h1ρ : 0 ≤ 1 - ρs := sub_nonneg.mpr hρs_lt_one.le
    dsimp [r, wa, r0]
    positivity
  have huv : u ⬝ᵥ v = (r : ℂ) := by
    simp [dotProduct, Fin.sum_univ_succ, u, v, r]
  have hr_eq : r = βs * (1 - ρs) * εs * γa / ((γa + ξa) * (γi + ξi)) := by
    simp [r, wa, r0]
    ring
  have hspec : (spectralRadius ℂ (Matrix.vecMulVec u v)).toReal = r := by
    have hs : spectrum ℂ (Matrix.vecMulVec u v) = {0, (r : ℂ)} := by
      ext z
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_vecMulVec,
        Polynomial.IsRoot]
      simp only [Fintype.card_fin, huv, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_smul, smul_eq_mul, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      rw [show z ^ 3 - (r : ℂ) * z ^ (3 - 1) = z ^ 2 * (z - r) by ring]
      simp only [mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]
    rw [spectralRadius_eq_of_unital, hs, iSup_insert, iSup_singleton]
    simp [abs_of_nonneg hr]
  change (spectralRadius ℂ _).toReal = _
  rw [hK, hspec, hr_eq]

set_option linter.unusedVariables false in
/-- The SARIIqSq basic reproduction number is
`βs * (1 - ρs) * εs * γa / ((γa + ξa) * (γi + ξi))`, and tends to zero as the
tracing fraction approaches one through `[0, 1)`.

This is the infected-subsystem linearization with inflow `Λs = 0`, natural mortality
`δ = 0`, and infection-free state `S/N = 1`, `S_q = A = I = I_q = 0`.
Contact, progression, isolation and recovery rates are nonnegative. Positive total exit
rates from `A` and `I`, and positive recovery rate from `I_q`, ensure that the transfer
matrix is invertible; these regularity conditions are explicit here.

Source: K. Sarkar, S. Khajanchi and J. J. Nieto, "Modeling and forecasting the COVID-19
pandemic in India", Chaos, Solitons & Fractals (2020), Section 2, system (1), and
Section 2.1, Equation (3), https://doi.org/10.1016/j.chaos.2020.110049 (PMCID: PMC7321056). -/
public theorem R0_eq_and_tendsto_perfect_tracing
    (βs ρs εs γa γi ξa ξi ξq : ℝ)
    (hβs_pos : 0 < βs) (hβs_le_one : βs ≤ 1)
    (hρs_nonneg : 0 ≤ ρs) (hρs_lt_one : ρs < 1)
    (hεs : 0 ≤ εs) (hγa : 0 ≤ γa) (hγi : 0 ≤ γi)
    (hξa : 0 ≤ ξa) (hξi : 0 ≤ ξi) (hξq : 0 < ξq)
    (hA_exit : 0 < γa + ξa) (hI_exit : 0 < γi + ξi) :
    R0 (infectionMatrix βs ρs εs) (transferMatrix γa γi ξa ξi ξq) =
      βs * (1 - ρs) * εs * γa / ((γa + ξa) * (γi + ξi)) ∧
    Tendsto
      (fun ρ : ℝ => R0 (infectionMatrix βs ρ εs) (transferMatrix γa γi ξa ξi ξq))
      (𝓝[Set.Ico (0 : ℝ) 1] 1) (𝓝 0) := by
  refine ⟨R0_eq βs ρs εs γa γi ξa ξi ξq hβs_pos hρs_lt_one hεs hγa hξq hA_exit
    hI_exit, ?_⟩
  have hcont : Continuous
      (fun ρ : ℝ => βs * (1 - ρ) * εs * γa / ((γa + ξa) * (γi + ξi))) := by
    refine Continuous.div_const ?_ _
    exact ((continuous_const.mul (continuous_const.sub continuous_id)).mul
      continuous_const).mul continuous_const
  have hlim : Tendsto (fun ρ : ℝ => βs * (1 - ρ) * εs * γa / ((γa + ξa) *
      (γi + ξi))) (𝓝 1) (𝓝 0) := by
    have h := hcont.tendsto 1
    simpa using h
  have heq : (fun ρ : ℝ => R0 (infectionMatrix βs ρ εs)
      (transferMatrix γa γi ξa ξi ξq)) =ᶠ[𝓝[Set.Ico (0 : ℝ) 1] 1]
      (fun ρ : ℝ => βs * (1 - ρ) * εs * γa / ((γa + ξa) * (γi + ξi))) := by
    have hmem : ∀ᶠ ρ in 𝓝[Set.Ico (0 : ℝ) 1] 1, ρ ∈ Set.Ico (0 : ℝ) 1 :=
      self_mem_nhdsWithin
    exact hmem.mono fun ρ hρ => R0_eq βs ρ εs γa γi ξa ξi ξq hβs_pos hρ.2 hεs
      hγa hξq hA_exit hI_exit
  exact Tendsto.congr' heq.symm (tendsto_nhdsWithin_of_tendsto_nhds hlim)

end WantedExt.Biology.SARIIqSqReproductionNumberWanted
