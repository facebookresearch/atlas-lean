/-
Copyright (c) 2025 Sphere Packing Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sphere Packing Lean contributors
-/
/-
Attribution and modification notice (Apache License 2.0, Section 4): this file is adapted
from
`SpherePacking/ModularForms/DimensionFormulas.lean`
in thefundamentaltheor3m/Sphere-Packing-Lean
(https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean) at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef.
Changes made: ported to Lean 4.36 and Mathlib fc4f59e5; moved into the namespace
`MathlibExt.Discriminant`; adapted the proofs to the current Mathlib API; kept only the second
`q`-coefficient of the discriminant, derived from Mathlib's graded-ring identity.
-/

module

public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
public import MathlibExt.NumberTheory.ModularForms.Quasimodular.E2E4E6

/-!
# The second `q`-coefficient of the discriminant

From Mathlib's identity `Δ = (E₄³ - E₆²) / 1728` in the graded ring of level-one modular forms
(`ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq_graded`), this file reads off the second
`q`-coefficient of `Δ`: it is `-24`.
-/

namespace MathlibExt.Discriminant

open MathlibExt.Quasimodular

open scoped CongruenceSubgroup ArithmeticFunction.sigma MatrixGroups

open ModularForm
open UpperHalfPlane

noncomputable section

/-- The `q`-expansion of `Δ` is `(1 / 1728) • (qE₄ ^ 3 - qE₆ ^ 2)`. -/
private lemma qExpansion_Δ_eq_smul :
    qExpansion 1 Δ = (1 / 1728 : ℂ) • (qExpansion 1 E₄ ^ 3 - qExpansion 1 E₆ ^ 2) := by
  have h := congrArg (qExpansionAlgHom 1 one_pos one_mem_strictPeriods_SL)
    discriminant_eq_E₄_cube_sub_E₆_sq_graded
  simpa using h

/-- The second `q`-coefficient of `Δ` is `-24`. -/
public lemma Δ_qExpansion_coeff_two : (qExpansion 1 Δ).coeff 2 = (-24 : ℂ) := by
  rw [qExpansion_Δ_eq_smul]
  have hσ3 : (σ 3 2 : ℕ) = 9 := by decide
  have hσ5 : (σ 5 2 : ℕ) = 33 := by decide
  have hE4_2 : (qExpansion 1 E₄).coeff 2 = (240 : ℂ) * (9 : ℂ) := by
    simpa [hσ3] using congr_fun E4_q_exp 2
  have hE6_2 : (qExpansion 1 E₆).coeff 2 = (-(504 : ℂ)) * (33 : ℂ) := by
    simpa [hσ5] using congr_fun E6_q_exp 2
  have hanti2 : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  have hanti1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  simp [smul_eq_mul, map_sub, pow_three, pow_two, PowerSeries.coeff_mul, hanti2, hanti1,
    E4_q_exp_zero, E₄_qExpansion_coeff_one, hE4_2, E6_q_exp_zero, E₆_qExpansion_coeff_one,
    hE6_2]
  norm_num

end
end MathlibExt.Discriminant
