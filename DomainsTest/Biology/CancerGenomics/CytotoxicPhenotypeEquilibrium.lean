/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.CytotoxicPhenotypeEquilibrium
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for the equilibrium phenotype distribution under a constant cytotoxic drug

The main parameter set is `β = 1`, `γ = 15 / 4`, `η = 1`, `d = 1` and `C = 3`, for which
`γ_C = 3`, `η_C = 4`, `x̄_C = 3 / 4`, `(β η_C)^{1/2} = 2`, `ρ̄_C = 1` and `σ̄_C^2 = 1 / 2`; with
`γ = 11 / 4` instead, `γ_C = 2 = (β η_C)^{1/2}` (the extinction regime).
-/

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.CytotoxicPhenotypeEquilibrium

open MeasureTheory Filter Topology Real Set
open Domains.Biology.CancerGenomics.CytotoxicPhenotypeEquilibrium

/-- The Gaussian equilibrium for the main parameter set. -/
local notation "nbar" => equilibriumDensity 1 (15 / 4) 1 1 3

/-- `√4 = 2`. -/
theorem sqrt_four : √(4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- `γ_C = 15 / 4 - 3 / 4 = 3` for the main parameter set. -/
theorem maxFitness_main : effectiveMaxFitness (15 / 4) 1 3 = 3 := by
  norm_num [effectiveMaxFitness]

/-- `η_C = 4` for the main parameter set. -/
theorem gradient_main : effectiveGradient 1 3 = 4 := by
  norm_num [effectiveGradient]

/-- `x̄_C = 3 / 4` for the main parameter set. -/
theorem selected_main : selectedPhenotype 1 3 = 3 / 4 := by
  norm_num [selectedPhenotype]

/-- `ρ̄_C = 1` for the main parameter set. -/
theorem size_main : equilibriumSize 1 (15 / 4) 1 1 3 = 1 := by
  rw [equilibriumSize, maxFitness_main, gradient_main, one_mul, sqrt_four]
  norm_num

/-- `(β η_C)^{1/2} = 2 < γ_C = 3` for the main parameter set. -/
theorem supra_main : √(1 * effectiveGradient 1 3) < effectiveMaxFitness (15 / 4) 1 3 := by
  rw [maxFitness_main, gradient_main, one_mul, sqrt_four]
  norm_num

/-- The Gaussian `n̄_C` is an equilibrium for the main parameter set. -/
theorem isEquilibrium_main : IsEquilibrium 1 (15 / 4) 1 1 3 nbar :=
  isEquilibrium_equilibriumDensity one_pos (by norm_num) one_ne_zero

/-- The Gaussian `n̄_C` is positive for the main parameter set. -/
theorem nbar_pos (x : ℝ) : 0 < nbar x :=
  (equilibriumDensity_pos one_pos (by norm_num) one_pos supra_main).2 x

/-! ### The fitness and the effective parameters -/

/-- The fitness at `ρ = 1`, `x = 0` is `15 / 4 - 1 - 3 = -1 / 4`. -/
example : fitness (15 / 4) 1 1 3 1 0 = -1 / 4 := by
  norm_num [fitness]

/-- The fitness is largest at the selected phenotype: `R(3 / 4) = 2 > R(0) = -1 / 4`, and the
drug-free fitness `γ - η x^2 - d ρ` at `x = 0` (value `11 / 4`) differs from it. -/
example : fitness (15 / 4) 1 1 3 1 (3 / 4) = 2 ∧ fitness (15 / 4) 1 1 3 1 0 < 2 ∧
    fitness (15 / 4) 1 1 3 1 0 ≠ fitness (15 / 4) 1 1 0 1 0 := by
  refine ⟨by norm_num [fitness], by norm_num [fitness], by norm_num [fitness]⟩

/-- The completed square at `x = 0`: `γ_C - η_C x̄_C^2 - d ρ = 3 - 4 · 9 / 16 - 1 = -1 / 4`. -/
example : effectiveMaxFitness (15 / 4) 1 3 - effectiveGradient 1 3 * (0 - selectedPhenotype 1 3) ^ 2
    - 1 * 1 = fitness (15 / 4) 1 1 3 1 0 := by
  rw [fitness_eq (by norm_num)]

/-- The effective parameters: `γ_C = 3`, `η_C = 4`, `x̄_C = 3 / 4`, and they differ from the
drug-free ones `γ_0 = 15 / 4`, `η_0 = 1`, `x̄_0 = 0`. -/
example : effectiveMaxFitness (15 / 4) 1 3 = 3 ∧ effectiveGradient 1 3 = 4 ∧
    selectedPhenotype 1 3 = 3 / 4 ∧
    effectiveMaxFitness (15 / 4) 1 3 ≠ effectiveMaxFitness (15 / 4) 1 0 ∧
    effectiveGradient 1 3 ≠ effectiveGradient 1 0 ∧
    selectedPhenotype 1 3 ≠ selectedPhenotype 1 0 := by
  refine ⟨maxFitness_main, gradient_main, selected_main, ?_, ?_, ?_⟩ <;>
    norm_num [effectiveMaxFitness, effectiveGradient, selectedPhenotype]

/-- Lean's convention at `η + C = 0`: `γ_C = γ` and `x̄_C = 0`. -/
example : effectiveMaxFitness 2 1 (-1) = 2 ∧ selectedPhenotype 1 (-1) = 0 := by
  norm_num [effectiveMaxFitness, selectedPhenotype]

/-! ### Equilibrium size, variance and density -/

/-- `ρ̄_C = (3 - 2) / 1 = 1`, while the drug-free size is `ρ̄_0 = (15 / 4 - 1) / 1 = 11 / 4`. -/
example : equilibriumSize 1 (15 / 4) 1 1 3 = 1 ∧ equilibriumSize 1 (15 / 4) 1 1 0 = 11 / 4 := by
  refine ⟨size_main, ?_⟩
  rw [(drugFree 1 (15 / 4) 1 1).2.2.2.1, one_mul, Real.sqrt_one]
  norm_num

/-- In the extinction regime `γ = 11 / 4`, `ρ̄_C = 0`, and below it (`γ = 2`) `ρ̄_C < 0`. -/
example : equilibriumSize 1 (11 / 4) 1 1 3 = 0 ∧ equilibriumSize 1 2 1 1 3 < 0 := by
  have h1 : effectiveMaxFitness (11 / 4) 1 3 = 2 := by norm_num [effectiveMaxFitness]
  have h2 : effectiveMaxFitness 2 1 3 = 5 / 4 := by norm_num [effectiveMaxFitness]
  refine ⟨?_, ?_⟩
  · rw [equilibriumSize, h1, gradient_main, one_mul, sqrt_four]
    norm_num
  · rw [equilibriumSize, h2, gradient_main, one_mul, sqrt_four]
    norm_num

/-- `σ̄_C^2 = (1 / 4)^{1/2} = 1 / 2`, which differs from the drug-free value `1`. -/
example : equilibriumVariance 1 1 3 = 1 / 2 ∧ equilibriumVariance 1 1 0 = 1 := by
  refine ⟨?_, ?_⟩
  · rw [equilibriumVariance, gradient_main, show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  · simp [equilibriumVariance, effectiveGradient]

/-- The density at its mode `x̄_C = 3 / 4` is `√2 / √(2π)`. -/
example : nbar (3 / 4) = √2 / √(2 * π) := by
  rw [equilibriumDensity, size_main, gradient_main, selected_main]
  simp [sqrt_four]

/-- The density is strictly smaller away from its mode: `n̄_C(0) < n̄_C(3 / 4)`, and it is
positive. -/
example : 0 < nbar 0 ∧ nbar 0 < nbar (3 / 4) := by
  refine ⟨nbar_pos 0, ?_⟩
  rw [equilibriumDensity, equilibriumDensity, size_main, gradient_main, selected_main]
  have hK : 0 < 1 * √(√(4 / 1)) / √(2 * π) := by positivity
  refine mul_lt_mul_of_pos_left ?_ hK
  apply exp_lt_exp.2
  have : 0 < √(4 / 1 : ℝ) := by positivity
  nlinarith

/-- The density integrates to `ρ̄_C = 1`. -/
example : totalNumber nbar = 1 := by
  rw [totalNumber_equilibriumDensity one_pos (by norm_num), size_main]

/-- The mean phenotype of `n̄_C` is `x̄_C = 3 / 4`, not the drug-free optimum `0`. -/
example : meanPhenotype nbar = 3 / 4 ∧ meanPhenotype nbar ≠ 0 := by
  rw [meanPhenotype_equilibriumDensity one_pos (by norm_num) (by rw [size_main]; norm_num),
    selected_main]
  norm_num

/-- The phenotypic variance of `n̄_C` is `1 / 2`, not the drug-free value `1`. -/
example : phenotypeVariance nbar = 1 / 2 ∧ phenotypeVariance nbar ≠ 1 := by
  rw [phenotypeVariance_equilibriumDensity one_pos (by norm_num) (by rw [size_main]; norm_num),
    equilibriumVariance, gradient_main, show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

/-! ### Total number, mean and variance of other densities -/

/-- The constant density `1` is not integrable on `ℝ`, so its total number is `0` by the
Bochner-integral convention, and so are its mean and variance. -/
example : totalNumber (fun _ => 1) = 0 ∧ meanPhenotype (fun _ => 1) = 0 ∧
    phenotypeVariance (fun _ => 1) = 0 := by
  have h : totalNumber (fun _ => (1 : ℝ)) = 0 := by
    simp [totalNumber, measureReal_def]
  refine ⟨h, ?_, ?_⟩
  · simp [meanPhenotype, h]
  · simp [phenotypeVariance, meanPhenotype, h]

/-- Twice the equilibrium has total number `2`, mean `3 / 4` and variance `1 / 2`. -/
example : totalNumber (fun x => 2 * nbar x) = 2 ∧ meanPhenotype (fun x => 2 * nbar x) = 3 / 4 ∧
    phenotypeVariance (fun x => 2 * nbar x) = 1 / 2 := by
  have hρ : totalNumber nbar = 1 := by
    rw [totalNumber_equilibriumDensity one_pos (by norm_num), size_main]
  have hμ := meanPhenotype_equilibriumDensity (γ := 15 / 4) (d := 1) one_pos
    (show (0 : ℝ) < 1 + 3 by norm_num) (by rw [size_main]; norm_num)
  have hσ := phenotypeVariance_equilibriumDensity (γ := 15 / 4) (d := 1) one_pos
    (show (0 : ℝ) < 1 + 3 by norm_num) (by rw [size_main]; norm_num)
  have h2 : totalNumber (fun x => 2 * nbar x) = 2 := by
    unfold totalNumber at hρ ⊢
    rw [integral_const_mul, hρ, mul_one]
  rw [meanPhenotype, hρ, selected_main, div_one] at hμ
  rw [phenotypeVariance, meanPhenotype, hρ, div_one, div_one, equilibriumVariance, gradient_main,
    show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hσ
  refine ⟨h2, ?_, ?_⟩
  · rw [meanPhenotype, h2]
    simp_rw [show ∀ x : ℝ, x * (2 * nbar x) = 2 * (x * nbar x) from fun x => by ring]
    rw [integral_const_mul, hμ]
    norm_num
  · rw [phenotypeVariance, meanPhenotype, h2]
    simp_rw [show ∀ x : ℝ, x * (2 * nbar x) = 2 * (x * nbar x) from fun x => by ring,
      show ∀ x : ℝ, x ^ 2 * (2 * nbar x) = 2 * (x ^ 2 * nbar x) from fun x => by ring]
    rw [integral_const_mul, integral_const_mul, hμ]
    rw [hμ] at hσ
    linarith

/-! ### Equilibria -/

/-- The Gaussian `n̄_C` is an equilibrium. -/
example : IsEquilibrium 1 (15 / 4) 1 1 3 nbar :=
  isEquilibrium_main

/-- The zero density is an equilibrium (the trivial one). -/
example : IsEquilibrium 1 (15 / 4) 1 1 3 (fun _ => 0) := by
  refine ⟨contDiff_const, integrable_zero _ _ _, fun q => ?_, fun x => by simp⟩
  have h : iteratedDeriv q (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by
    induction q with
    | zero => simp
    | succ q ih => rw [iteratedDeriv_succ, ih]; funext x; simp
  rw [h]
  exact tendsto_const_nhds

/-- The drug-free Gaussian (centred at `0`, of mass `11 / 4`) is not an equilibrium under the
dose `C = 3`. -/
example : ¬ IsEquilibrium 1 (15 / 4) 1 1 3 (equilibriumDensity 1 (15 / 4) 1 1 0) := by
  intro h
  have hsupra0 : √(1 * effectiveGradient 1 0) < effectiveMaxFitness (15 / 4) 1 0 := by
    rw [(drugFree 1 (15 / 4) 1 1).2.1, (drugFree 1 (15 / 4) 1 1).2.2.1, one_mul, Real.sqrt_one]
    norm_num
  have hpos0 := equilibriumDensity_pos one_pos (by norm_num) one_pos hsupra0
  obtain ⟨-, -, heq⟩ := eq_equilibriumDensity_of_isEquilibrium (C := 3) one_pos (by norm_num)
    one_pos h (fun x => (hpos0.2 x).le) (hpos0.2 0).ne'
  have hμ0 := meanPhenotype_equilibriumDensity (γ := 15 / 4) (d := 1) (C := 0) one_pos
    (by norm_num) hpos0.1.ne'
  rw [heq, meanPhenotype_equilibriumDensity one_pos (by norm_num) (by rw [size_main]; norm_num),
    selected_main, (drugFree 1 (15 / 4) 1 1).1] at hμ0
  norm_num at hμ0

/-- Twice the Gaussian is not an equilibrium: the competition term `d ∫ n` sees the mass. -/
example : ¬ IsEquilibrium 1 (15 / 4) 1 1 3 (fun x => 2 * nbar x) := by
  intro h
  obtain ⟨-, -, heq⟩ := eq_equilibriumDensity_of_isEquilibrium one_pos (by norm_num) one_pos h
    (fun x => by have := nbar_pos x; positivity) (by have := nbar_pos 0; positivity)
  have h1 := congrFun heq (3 / 4)
  have h2 := nbar_pos (3 / 4)
  linarith

/-- With `γ = 15 / 4` a nonnegative equilibrium that is not identically zero exists; in the
extinction regime `γ = 11 / 4` (where `γ_C = (β η_C)^{1/2} = 2`) none exists. -/
example : (∃ n : ℝ → ℝ, IsEquilibrium 1 (15 / 4) 1 1 3 n ∧ (∀ x, 0 ≤ n x) ∧ ∃ x₀, n x₀ ≠ 0) ∧
    ¬ ∃ n : ℝ → ℝ, IsEquilibrium 1 (11 / 4) 1 1 3 n ∧ (∀ x, 0 ≤ n x) ∧ ∃ x₀, n x₀ ≠ 0 := by
  refine ⟨(exists_isEquilibrium_iff one_pos (by norm_num) one_pos).2 supra_main, ?_⟩
  rw [exists_isEquilibrium_iff one_pos (by norm_num) one_pos, gradient_main, one_mul, sqrt_four,
    show effectiveMaxFitness (11 / 4) 1 3 = 2 by norm_num [effectiveMaxFitness]]
  exact lt_irrefl 2

/-! ### Solutions -/

/-- The stationary extension of `n̄_C` solves the model with initial datum `n̄_C`. -/
example : IsSolution 1 (15 / 4) 1 1 3 nbar (fun x _ => nbar x) :=
  isSolution_of_isEquilibrium isEquilibrium_main fun x => (nbar_pos x).le

/-- The zero density solves the model with the zero initial datum. -/
example : IsSolution 1 (15 / 4) 1 1 3 (fun _ => 0) (fun _ _ => 0) := by
  have h : IsEquilibrium 1 (15 / 4) 1 1 3 (fun _ => 0) := by
    refine ⟨contDiff_const, integrable_zero _ _ _, fun q => ?_, fun x => by simp⟩
    have h : iteratedDeriv q (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by
      induction q with
      | zero => simp
      | succ q ih => rw [iteratedDeriv_succ, ih]; funext x; simp
    rw [h]
    exact tendsto_const_nhds
  exact isSolution_of_isEquilibrium h fun _ => le_rfl

/-- The stationary extension of `n̄_C` does not take the initial datum `0`: its `L¹` distance to
`0` stays `ρ̄_C = 1`. -/
example : ¬ IsSolution 1 (15 / 4) 1 1 3 (fun _ => 0) (fun x _ => nbar x) := by
  intro h
  have hlim := h.2.2.2.2.2.2
  have hc : (fun t : ℝ => ∫ x, |(fun x (_ : ℝ) => nbar x) x t - (fun _ => (0 : ℝ)) x|) =
      fun _ => 1 := by
    funext t
    simp only [sub_zero]
    rw [integral_congr_ae (ae_of_all _ fun x => abs_of_pos (nbar_pos x))]
    change totalNumber nbar = 1
    rw [totalNumber_equilibriumDensity one_pos (by norm_num), size_main]
  rw [hc] at hlim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- Twice the stationary `n̄_C` is not a solution: at every time it would be a nonzero
nonnegative equilibrium of mass `2 ≠ ρ̄_C`. -/
example : ¬ IsSolution 1 (15 / 4) 1 1 3 (fun x => 2 * nbar x) (fun x _ => 2 * nbar x) := by
  intro h
  obtain ⟨-, -, hint, -, hpde, hdec, -⟩ := h
  have heq : IsEquilibrium 1 (15 / 4) 1 1 3 (fun x => 2 * nbar x) := by
    refine ⟨contDiff_const.mul isEquilibrium_main.1, hint 1 one_pos, hdec 1 one_pos,
      fun x => ?_⟩
    have := hpde x 1 one_pos
    simp only [deriv_const] at this
    linarith
  obtain ⟨-, -, hfun⟩ := eq_equilibriumDensity_of_isEquilibrium one_pos (by norm_num) one_pos heq
    (fun x => by have := nbar_pos x; positivity) (by have := nbar_pos 0; positivity)
  have h1 := congrFun hfun (3 / 4)
  have h2 := nbar_pos (3 / 4)
  linarith

/-! ### Dependence on the dose -/

/-- The selected phenotype increases with the dose (`x̄_1 = 1 / 2 < x̄_3 = 3 / 4`), stays in
`(0, 1)` and tends to `1`. -/
example : selectedPhenotype 1 1 = 1 / 2 ∧ selectedPhenotype 1 1 < selectedPhenotype 1 3 ∧
    selectedPhenotype 1 3 ∈ Ioo 0 1 ∧ Tendsto (selectedPhenotype 1) atTop (𝓝 1) := by
  refine ⟨by norm_num [selectedPhenotype], strictMonoOn_selectedPhenotype one_pos
    (by norm_num : (1 : ℝ) ∈ Ici 0) (by norm_num : (3 : ℝ) ∈ Ici 0) (by norm_num),
    selectedPhenotype_mem_Ioo one_pos (by norm_num), tendsto_selectedPhenotype one_pos⟩

/-- The equilibrium variance and the equilibrium size decrease with the dose:
`σ̄_3^2 = 1 / 2 < σ̄_0^2 = 1` and `ρ̄_3 = 1 < ρ̄_0 = 11 / 4`. -/
example : equilibriumVariance 1 1 3 < equilibriumVariance 1 1 0 ∧
    equilibriumSize 1 (15 / 4) 1 1 3 < equilibriumSize 1 (15 / 4) 1 1 0 :=
  ⟨strictAntiOn_equilibriumVariance one_pos one_pos (by norm_num : (0 : ℝ) ∈ Ici 0)
      (by norm_num : (3 : ℝ) ∈ Ici 0) (by norm_num),
    strictAntiOn_equilibriumSize one_pos one_pos one_pos (by norm_num : (0 : ℝ) ∈ Ici 0)
      (by norm_num : (3 : ℝ) ∈ Ici 0) (by norm_num)⟩

/-- At `η = 1` and `C = 1`, `dγ_C / dC = -1 / 4`. -/
example : HasDerivAt (effectiveMaxFitness 5 1) (-(1 / 4)) 1 := by
  have h := hasDerivAt_effectiveMaxFitness 5 (η := 1) (C := 1) (by norm_num)
  norm_num at h
  exact h

/-- The drug-free extinction condition: with `γ = 1`, `β = η = 1` it holds (`γ² = β η`), and with
`γ = 2` it fails. -/
example : (effectiveMaxFitness 1 1 0 ≤ √(1 * effectiveGradient 1 0)) ∧
    ¬ (effectiveMaxFitness 2 1 0 ≤ √(1 * effectiveGradient 1 0)) := by
  rw [(drugFree 1 1 1 1).2.2.2.2 one_pos zero_le_one zero_le_one,
    (drugFree 1 2 1 1).2.2.2.2 two_pos zero_le_one zero_le_one]
  norm_num

/-! ### A second parameter set with non-unit values

With `β = 2`, `γ = 15 / 2`, `η = 2`, `d = 4` and `C = 6`: `γ_C = 6`, `η_C = 8`, `x̄_C = 3 / 4`,
`(β η_C)^{1/2} = 4`, `ρ̄_C = 1 / 2` and `σ̄_C^2 = 1 / 2`. No parameter equals `1`, so these values
separate `η x^2` from `η^2 x^2`, `d ρ` from `d ρ^2` and `d` from `d^2`.
-/

/-- The Gaussian equilibrium for the second parameter set. -/
local notation "nbar₂" => equilibriumDensity 2 (15 / 2) 2 4 6

/-- `√16 = 4`. -/
theorem sqrt_sixteen : √(16 : ℝ) = 4 := by
  rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- `γ_C = 15 / 2 - 2 · 6 / 8 = 6` for the second parameter set. -/
theorem maxFitness_two : effectiveMaxFitness (15 / 2) 2 6 = 6 := by
  norm_num [effectiveMaxFitness]

/-- `η_C = 8` for the second parameter set. -/
theorem gradient_two : effectiveGradient 2 6 = 8 := by
  norm_num [effectiveGradient]

/-- `x̄_C = 6 / 8 = 3 / 4` for the second parameter set. -/
theorem selected_two : selectedPhenotype 2 6 = 3 / 4 := by
  norm_num [selectedPhenotype]

/-- `(β η_C)^{1/2} = √16 = 4` for the second parameter set. -/
theorem sqrt_gradient_two : √(2 * effectiveGradient 2 6) = 4 := by
  rw [gradient_two, show (2 : ℝ) * 8 = 16 by norm_num, sqrt_sixteen]

/-- `ρ̄_C = (6 - 4) / 4 = 1 / 2` for the second parameter set. -/
theorem size_two : equilibriumSize 2 (15 / 2) 2 4 6 = 1 / 2 := by
  rw [equilibriumSize, maxFitness_two, sqrt_gradient_two]
  norm_num

/-- `σ̄_C^2 = (2 / 8)^{1/2} = 1 / 2` for the second parameter set. -/
theorem variance_two : equilibriumVariance 2 2 6 = 1 / 2 := by
  rw [equilibriumVariance, gradient_two, show (2 : ℝ) / 8 = (1 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- The effective parameters of the second set: `γ_C = 6`, `η_C = 8`, `x̄_C = 3 / 4` and
`(β η_C)^{1/2} = 4`; replacing `η` by `η^2` in `γ_C` would give `15 / 2 - 24 / 8 = 9 / 2`. -/
example : effectiveMaxFitness (15 / 2) 2 6 = 6 ∧ effectiveGradient 2 6 = 8 ∧
    selectedPhenotype 2 6 = 3 / 4 ∧ √(2 * effectiveGradient 2 6) = 4 ∧
    effectiveMaxFitness (15 / 2) 2 6 ≠ 15 / 2 - 2 ^ 2 * 6 / (2 + 6) :=
  ⟨maxFitness_two, gradient_two, selected_two, sqrt_gradient_two, by
    rw [maxFitness_two]; norm_num⟩

/-- `ρ̄_C = 1 / 2` and `σ̄_C^2 = 1 / 2` for the second set; `ρ̄_C` differs from the values
`(6 - 4) / 4^2 = 1 / 8` (with `d^2` for `d`) and `1` (the first set). -/
example : equilibriumSize 2 (15 / 2) 2 4 6 = 1 / 2 ∧ equilibriumVariance 2 2 6 = 1 / 2 ∧
    equilibriumSize 2 (15 / 2) 2 4 6 ≠ (6 - 4) / 4 ^ 2 ∧ equilibriumSize 2 (15 / 2) 2 4 6 ≠ 1 := by
  refine ⟨size_two, variance_two, ?_, ?_⟩ <;> rw [size_two] <;> norm_num

/-- The fitness of the second set at `ρ = ρ̄_C = 1 / 2`: `R(0) = 15 / 2 - 2 - 6 = -1 / 2` and
`R(3 / 4) = γ_C - d ρ = 4`; with `η^2 x^2` for `η x^2` the value at `3 / 4` would be `23 / 8`,
and with `d ρ^2` for `d ρ` the value at `0` would be `1 / 2`. -/
example : fitness (15 / 2) 2 4 6 (1 / 2) 0 = -1 / 2 ∧ fitness (15 / 2) 2 4 6 (1 / 2) (3 / 4) = 4 ∧
    fitness (15 / 2) 2 4 6 (1 / 2) (3 / 4) ≠
      15 / 2 - 2 ^ 2 * (3 / 4) ^ 2 - 4 * (1 / 2) - 6 * (3 / 4 - 1) ^ 2 ∧
    fitness (15 / 2) 2 4 6 (1 / 2) 0 ≠ 15 / 2 - 2 * 0 ^ 2 - 4 * (1 / 2) ^ 2 - 6 * (0 - 1) ^ 2 := by
  refine ⟨by norm_num [fitness], by norm_num [fitness], by norm_num [fitness],
    by norm_num [fitness]⟩

/-- The completed square of the second set at `x = 0`:
`γ_C - η_C x̄_C^2 - d ρ = 6 - 8 · 9 / 16 - 2 = -1 / 2 = R(0)`. -/
example : effectiveMaxFitness (15 / 2) 2 6 - effectiveGradient 2 6 * (0 - selectedPhenotype 2 6) ^ 2
    - 4 * (1 / 2) = -1 / 2 := by
  rw [maxFitness_two, gradient_two, selected_two]
  norm_num

/-- The density of the second set at its mode `x̄_C = 3 / 4` is `(1 / 2) √2 / √(2π)`, half the
value of the first set. -/
example : nbar₂ (3 / 4) = 1 / 2 * √2 / √(2 * π) ∧ nbar₂ (3 / 4) ≠ nbar (3 / 4) := by
  have h2 : nbar₂ (3 / 4) = 1 / 2 * √2 / √(2 * π) := by
    rw [equilibriumDensity, size_two, gradient_two, selected_two,
      show (8 : ℝ) / 2 = 4 by norm_num, sqrt_four]
    simp
  have h1 : nbar (3 / 4) = √2 / √(2 * π) := by
    rw [equilibriumDensity, size_main, gradient_main, selected_main]
    simp [sqrt_four]
  refine ⟨h2, ?_⟩
  rw [h1, h2]
  have : 0 < √2 / √(2 * π) := by positivity
  intro h
  rw [mul_div_assoc] at h
  linarith

/-- The Gaussian of the second set is an equilibrium, with total number `1 / 2`, mean phenotype
`3 / 4` and variance `1 / 2`. -/
example : IsEquilibrium 2 (15 / 2) 2 4 6 nbar₂ ∧ totalNumber nbar₂ = 1 / 2 ∧
    meanPhenotype nbar₂ = 3 / 4 ∧ phenotypeVariance nbar₂ = 1 / 2 := by
  have hηC : (0 : ℝ) < 2 + 6 := by norm_num
  have hρ : equilibriumSize 2 (15 / 2) 2 4 6 ≠ 0 := by rw [size_two]; norm_num
  refine ⟨isEquilibrium_equilibriumDensity two_pos hηC (by norm_num), ?_, ?_, ?_⟩
  · rw [totalNumber_equilibriumDensity two_pos hηC, size_two]
  · rw [meanPhenotype_equilibriumDensity two_pos hηC hρ, selected_two]
  · rw [phenotypeVariance_equilibriumDensity two_pos hηC hρ, variance_two]

end DomainsTest.Biology.CancerGenomics.CytotoxicPhenotypeEquilibrium
