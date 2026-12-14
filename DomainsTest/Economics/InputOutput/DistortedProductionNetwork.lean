/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.InputOutput.DistortedProductionNetwork
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Tests for the production network with distortions

The functions `F_i = G_i = C = √(v₀ v₁)` on two inputs, `U(C) = √C` and `V(L) = L²` meet every
condition of the definition, so economies with two sectors exist. The reduced-form distortion,
wasted distortion, net output and effective productivity are evaluated in a sample state.
-/

namespace DomainsTest.Economics.InputOutput.DistortedProductionNetwork

open Set Filter Topology Domains.Economics.InputOutput.DistortedProductionNetwork

private theorem deriv_sqrt_mul {l r : ℝ} (hl : 0 < l) (hr : 0 ≤ r) :
    deriv (fun l' => √(l' * r)) l = √r / (2 * √l) := by
  have heq : (fun l' => √(l' * r)) = fun l' => √l' * √r :=
    funext fun l' => Real.sqrt_mul' l' hr
  rw [heq, ((Real.hasDerivAt_sqrt hl.ne').mul_const √r).deriv]
  field_simp

private theorem deriv_deriv_sqrt_mul_neg {l r : ℝ} (hl : 0 < l) (hr : 0 < r) :
    deriv (fun l => deriv (fun l' => √(l' * r)) l) l < 0 := by
  have hev : (fun l => deriv (fun l' => √(l' * r)) l) =ᶠ[𝓝 l] fun l => √r / (2 * √l) :=
    eventually_of_mem (Ioi_mem_nhds hl) fun l' hl' => deriv_sqrt_mul hl' hr.le
  rw [hev.deriv_eq]
  have hd : HasDerivAt (fun l => 2 * √l) (2 * (1 / (2 * √l))) l :=
    (Real.hasDerivAt_sqrt hl.ne').const_mul 2
  have h2 : (2 : ℝ) * √l ≠ 0 := by have := Real.sqrt_pos.2 hl; positivity
  have hdiv : HasDerivAt (fun l => √r / (2 * √l))
      ((0 * (2 * √l) - √r * (2 * (1 / (2 * √l)))) / (2 * √l) ^ 2) l :=
    (hasDerivAt_const l √r).div hd h2
  rw [hdiv.deriv]
  have hsl : 0 < √l := Real.sqrt_pos.2 hl
  have hsr : 0 < √r := Real.sqrt_pos.2 hr
  apply div_neg_of_neg_of_pos _ (by positivity)
  have : 0 < √r * (2 * (1 / (2 * √l))) := by positivity
  linarith

-- `√(v₀ v₁)` on two inputs.
private noncomputable def sqrtProd (v : Fin 2 → ℝ) : ℝ := √(v 0 * v 1)

-- Along coordinate `j`, `√(v₀ v₁)` is `t ↦ √(t r)` with `r` the other coordinate.
private theorem sqrtProd_update (x : Fin 2 → ℝ) (j : Fin 2) :
    (fun t => sqrtProd (Function.update x j t)) = fun t => √(t * x (1 - j)) := by
  funext t
  fin_cases j
  · simp [sqrtProd]
  · simp [sqrtProd, mul_comm]

private theorem isNeoclassical_sqrtProd : IsNeoclassical sqrtProd where
  nonneg _ _ := Real.sqrt_nonneg _
  homogeneous t x ht _ := by
    simp only [sqrtProd, Pi.smul_apply, smul_eq_mul]
    rw [show t * x 0 * (t * x 1) = t ^ 2 * (x 0 * x 1) by ring, Real.sqrt_mul (sq_nonneg t),
      Real.sqrt_sq ht.le]
  contDiffOn x hx := by
    have hmul : ContDiff ℝ 2 fun v : Fin 2 → ℝ => v 0 * v 1 := by fun_prop
    exact ((Real.contDiffAt_sqrt (mul_pos (hx 0) (hx 1)).ne').comp x
      hmul.contDiffAt).contDiffWithinAt
  deriv_pos x hx j := by
    rw [sqrtProd_update, deriv_sqrt_mul (hx j) (hx _).le]
    have := Real.sqrt_pos.2 (hx j)
    have := Real.sqrt_pos.2 (hx (1 - j))
    positivity
  deriv_deriv_neg x hx j := by
    rw [sqrtProd_update]
    exact deriv_deriv_sqrt_mul_neg (hx j) (hx _)
  map_zero := by simp [sqrtProd]

private theorem tendsto_deriv_sqrt_zero :
    Tendsto (deriv fun l : ℝ => √(l * 1)) (𝓝[>] 0) atTop := by
  have hev : (fun l : ℝ => 1 / 2 * (√l)⁻¹) =ᶠ[𝓝[>] 0] deriv fun l : ℝ => √(l * 1) :=
    eventually_nhdsWithin_of_forall fun l hl => by
      rw [deriv_sqrt_mul hl zero_le_one, Real.sqrt_one]
      field_simp
  refine Tendsto.congr' hev ?_
  have h₁ : Tendsto (fun l : ℝ => √l) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨(Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun l hl => Real.sqrt_pos.2 hl⟩
  exact (tendsto_inv_nhdsGT_zero.comp h₁).const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)

private theorem tendsto_deriv_sqrt_atTop :
    Tendsto (deriv fun l : ℝ => √(l * 1)) atTop (𝓝 0) := by
  have hev : (fun l : ℝ => 1 / 2 * (√l)⁻¹) =ᶠ[atTop] deriv fun l : ℝ => √(l * 1) :=
    eventually_atTop.2 ⟨1, fun l hl => by
      rw [deriv_sqrt_mul (by linarith) zero_le_one, Real.sqrt_one]
      field_simp⟩
  refine Tendsto.congr' hev ?_
  have h := (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul (1 / 2 : ℝ)
  rw [mul_zero] at h
  exact h

private theorem deriv_sq : deriv (fun l : ℝ => l ^ 2) = fun l => 2 * l := by
  funext l
  simp

-- The economy with two sectors, `F_i = G_i = C = √(v₀ v₁)`, `U(C) = √C` and `V(L) = L²`.
private noncomputable def sqrtEconomy : Economy (Fin 2) where
  U c := √(c * 1)
  V l := l ^ 2
  F _ := sqrtProd
  G _ := sqrtProd
  C := sqrtProd
  U_nonneg _ _ := Real.sqrt_nonneg _
  U_contDiffOn c hc :=
    ((Real.contDiffAt_sqrt (by simpa using (ne_of_gt hc))).comp c
      (contDiff_id.mul contDiff_const).contDiffAt).contDiffWithinAt
  U_deriv_pos c hc := by
    rw [deriv_sqrt_mul hc zero_le_one, Real.sqrt_one]
    have := Real.sqrt_pos.2 hc
    positivity
  U_deriv_deriv_neg _ hc := deriv_deriv_sqrt_mul_neg hc one_pos
  U_tendsto_deriv_zero := tendsto_deriv_sqrt_zero
  U_tendsto_deriv_atTop := tendsto_deriv_sqrt_atTop
  V_nonneg l _ := sq_nonneg l
  V_contDiffOn := (contDiff_id.pow 2).contDiffOn
  V_deriv_pos l hl := by rw [deriv_sq]; positivity
  V_deriv_deriv_pos _ _ := by
    rw [deriv_sq, show (fun l : ℝ => 2 * l) = fun l => 2 * id l from rfl, deriv_const_mul _
      differentiableAt_id, deriv_id]
    norm_num
  V_tendsto_deriv_zero := by
    rw [deriv_sq]
    have h : Tendsto (fun l : ℝ => 2 * l) (𝓝 0) (𝓝 (2 * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  V_tendsto_deriv_atTop := by
    rw [deriv_sq]
    exact tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  F_isNeoclassical _ := isNeoclassical_sqrtProd
  G_isNeoclassical _ := isNeoclassical_sqrtProd
  C_isNeoclassical := isNeoclassical_sqrtProd

-- A state with `θ_i = 2`, `τ_i = 1 / 2`, `δ_i = 1 / 2` and `z_i = 4`.
private noncomputable def sampleState : State (Fin 2) where
  z _ := 4
  τ _ := 1 / 2
  θ _ := 2
  δ _ := 1 / 2
  one_lt_θ _ := by norm_num
  δ_nonneg _ := by norm_num
  δ_lt_one _ := by norm_num

-- `φ_i = (1/2) (1/2) / (3/4) = 1/3`.
example (i : Fin 2) : (productionNetworkWithDistortions sqrtEconomy).φ sampleState i = 1 / 3 := by
  simp only [productionNetworkWithDistortions, sampleState]
  norm_num

-- `ψ_i = 1 - (1/2)(1/2) = 3/4`.
example (i : Fin 2) : (productionNetworkWithDistortions sqrtEconomy).ψ sampleState i = 3 / 4 := by
  simp only [productionNetworkWithDistortions, sampleState]
  norm_num

-- `q_i = ψ_i y_i` and `a_i = ψ_i z_i = 3`.
example (A : Allocation (Fin 2)) (i : Fin 2) :
    (productionNetworkWithDistortions sqrtEconomy).q sampleState A i =
      (productionNetworkWithDistortions sqrtEconomy).ψ sampleState i * A.y i := rfl

example (i : Fin 2) : (productionNetworkWithDistortions sqrtEconomy).a sampleState i = 3 := by
  simp only [productionNetworkWithDistortions, sampleState]
  norm_num

-- An equilibrium has positive sectoral prices and clears the labor market.
example (s : State (Fin 2)) (P : Prices (Fin 2)) (A : Allocation (Fin 2))
    (h : (productionNetworkWithDistortions sqrtEconomy).IsEquilibrium s P A) :
    (∀ i, 0 < P.p i) ∧ A.L = ∑ i, ∫ k in Icc (0 : ℝ) 1, A.ℓk i k :=
  ⟨h.1, h.2.2.2.2.2.2.1⟩

-- Without a price system whose bundles of final consumption cost at least one unit, there is no
-- equilibrium: with all sectoral prices zero, the numeraire condition fails.
example (s : State (Fin 2)) (P : Prices (Fin 2)) (A : Allocation (Fin 2)) (hP : ∀ i, P.p i = 0) :
    ¬ (productionNetworkWithDistortions sqrtEconomy).IsEquilibrium s P A := by
  intro h
  have := h.1 0
  rw [hP] at this
  exact lt_irrefl 0 this

end DomainsTest.Economics.InputOutput.DistortedProductionNetwork
