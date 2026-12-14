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

The functions `F_i = G_i = C = √(v₀ v₁)` on two inputs, `U(C) = √C` and `V(L) = (3/512) L²` meet
every condition of the definition, so economies with two sectors exist. In the state with
`z_i = 4`, `τ_i = 1/2`, `θ_i = 2` and `δ_i = 1/4`, the prices `p_i = p_{i,k} = 1/2`, the wage
`W = 1/16` and the allocation `y_i = y_{i,k} = ℓ_{i,k} = 4/3`, `x_{ij,k} = 1/12`, `c_i = 1`,
`h_i = 1/6`, `C = 1`, `L = 8/3` form an equilibrium. The reduced-form distortion, wasted
distortion, net output and effective productivity are evaluated in that state.
-/

namespace DomainsTest.Economics.InputOutput.DistortedProductionNetwork

open MeasureTheory Set Filter Topology Domains.Economics.InputOutput.DistortedProductionNetwork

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

-- The arithmetic–geometric mean inequality `√(a b) ≤ (a + b) / 2`.
private theorem sqrt_mul_le_half_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a * b) ≤ (a + b) / 2 := by
  rw [show (a + b) / 2 = √(((a + b) / 2) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (a - b)])

-- `√(v₀ v₁)` on two inputs.
private noncomputable def sqrtProd (v : Fin 2 → ℝ) : ℝ := √(v 0 * v 1)

private theorem sqrtProd_const {a : ℝ} (ha : 0 ≤ a) : sqrtProd (fun _ => a) = a := by
  simp [sqrtProd, Real.sqrt_mul_self ha]

private theorem sqrtProd_pair (a b : ℝ) : sqrtProd ![a, b] = √(a * b) := by
  simp [sqrtProd]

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
  continuousOn :=
    (Real.continuous_sqrt.comp
      (by fun_prop : Continuous fun v : Fin 2 → ℝ => v 0 * v 1)).continuousOn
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

private theorem deriv_V : deriv (fun l : ℝ => 3 / 512 * l ^ 2) = fun l => 3 / 256 * l := by
  funext l
  have h := (hasDerivAt_pow 2 l).const_mul (3 / 512 : ℝ)
  rw [h.deriv]
  push_cast
  ring

private theorem deriv_deriv_V (l : ℝ) : deriv (deriv fun l : ℝ => 3 / 512 * l ^ 2) l = 3 / 256 := by
  rw [deriv_V, ((hasDerivAt_id' l).const_mul (3 / 256 : ℝ)).deriv, mul_one]

-- The economy with two sectors, `F_i = G_i = C = √(v₀ v₁)`, `U(C) = √C` and `V(L) = (3/512) L²`.
private noncomputable def sqrtEconomy : Economy (Fin 2) where
  U c := √(c * 1)
  V l := 3 / 512 * l ^ 2
  F _ := sqrtProd
  G _ := sqrtProd
  C := sqrtProd
  U_nonneg _ _ := Real.sqrt_nonneg _
  U_continuousOn := (Real.continuous_sqrt.comp (continuous_id.mul continuous_const)).continuousOn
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
  V_nonneg l _ := by positivity
  V_continuousOn := (by fun_prop : Continuous fun l : ℝ => 3 / 512 * l ^ 2).continuousOn
  V_contDiffOn := (by fun_prop : ContDiff ℝ 2 fun l : ℝ => 3 / 512 * l ^ 2).contDiffOn
  V_deriv_pos l hl := by rw [deriv_V]; positivity
  V_deriv_deriv_pos l _ := by rw [deriv_deriv_V]; norm_num
  V_tendsto_deriv_zero := by
    rw [deriv_V]
    have h : Tendsto (fun l : ℝ => 3 / 256 * l) (𝓝 0) (𝓝 (3 / 256 * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  V_tendsto_deriv_atTop := by
    rw [deriv_V]
    exact tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 3 / 256)
  F_isNeoclassical _ := isNeoclassical_sqrtProd
  G_isNeoclassical _ := isNeoclassical_sqrtProd
  C_isNeoclassical := isNeoclassical_sqrtProd

-- The state with `z_i = 4`, `τ_i = 1/2`, `θ_i = 2` and `δ_i = 1/4`.
private noncomputable def eqState : State (Fin 2) where
  z _ := 4
  τ _ := 1 / 2
  θ _ := 2
  δ _ := 1 / 4
  one_lt_θ _ := by norm_num
  δ_nonneg _ := by norm_num
  δ_lt_one _ := by norm_num

-- The prices `p_i = p_{i,k} = 1/2` and the wage `W = 1/16`.
private noncomputable def eqPrices : Prices (Fin 2) where
  pk _ _ := 1 / 2
  p _ := 1 / 2
  W := 1 / 16

-- The allocation `y_i = y_{i,k} = ℓ_{i,k} = 4/3`, `x_{ij,k} = 1/12`, `c_i = 1`, `h_i = 1/6`,
-- `C = 1` and `L = 8/3`.
private noncomputable def eqAlloc : Allocation (Fin 2) where
  yk _ _ := 4 / 3
  ℓk _ _ := 4 / 3
  xk _ _ _ := 1 / 12
  y _ := 4 / 3
  c _ := 1
  h _ := 1 / 6
  Cons := 1
  L := 8 / 3

private theorem integral_Icc_const (c : ℝ) : ∫ _ in Icc (0 : ℝ) 1, c = c := by simp

private theorem firmProfit_eq (i : Fin 2) (k : ℝ) :
    firmProfit eqState eqPrices eqAlloc i k = 1 / 6 := by
  simp only [firmProfit, eqState, eqPrices, eqAlloc, Fin.sum_univ_two]
  norm_num

private theorem aggregatorProfit_eq (i : Fin 2) : aggregatorProfit eqPrices eqAlloc i = 0 := by
  simp only [aggregatorProfit, eqPrices, eqAlloc, integral_Icc_const]
  norm_num

private theorem nonwageIncome_eq : nonwageIncome eqState eqPrices eqAlloc = 5 / 6 := by
  simp only [nonwageIncome, firmProfit_eq, aggregatorProfit_eq, integral_Icc_const,
    Fin.sum_univ_two]
  simp only [eqState, eqPrices, eqAlloc]
  norm_num

private theorem firmDemand_eq (i : Fin 2) {p' : ℝ} (hp : 0 < p') :
    firmDemand eqState eqPrices eqAlloc i p' = 1 / (3 * p' ^ 2) := by
  simp only [firmDemand, eqState, eqPrices, eqAlloc]
  rw [Real.rpow_neg (by positivity), Real.rpow_two]
  field_simp
  ring

/-- **An equilibrium.** The prices `p_i = p_{i,k} = 1/2` and `W = 1/16` and the allocation with
`y_i = y_{i,k} = ℓ_{i,k} = 4/3`, `x_{ij,k} = 1/12`, `c_i = 1`, `h_i = 1/6`, `C = 1`, `L = 8/3` form
an equilibrium in the state `z_i = 4`, `τ_i = 1/2`, `θ_i = 2`, `δ_i = 1/4`. Firms earn `1/6`, the
rebate is `1/2` and the household's budget `1 = W L + 5/6` binds. -/
example :
    (productionNetworkWithDistortions sqrtEconomy).IsEquilibrium eqState eqPrices eqAlloc := by
  dsimp only [productionNetworkWithDistortions]
  refine ⟨fun _ => by norm_num [eqPrices], fun _ _ _ => by norm_num [eqPrices], ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · -- firms
    intro i k _
    refine ⟨by norm_num [eqAlloc], fun _ => by norm_num [eqAlloc], ?_, ?_, ?_⟩
    · show (4 / 3 : ℝ) = 4 * sqrtProd ![4 / 3, sqrtProd fun _ => 1 / 12]
      rw [sqrtProd_const (by norm_num), sqrtProd_pair,
        show (4 / 3 : ℝ) * (1 / 12) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    · rw [firmDemand_eq i (by norm_num [eqPrices])]
      norm_num [eqAlloc, eqPrices]
    · intro p' ℓ' x' hp hℓ hx hD
      rw [firmDemand_eq i hp] at hD ⊢
      rw [firmProfit_eq, Fin.sum_univ_two]
      have hD' : 1 / (3 * p' ^ 2) ≤ 4 * √(ℓ' * √(x' 0 * x' 1)) := by
        have h := hD
        simp only [eqState, sqrtEconomy, sqrtProd_pair] at h
        simpa [sqrtProd] using h
      show (1 - 1 / 2) * p' * (1 / (3 * p' ^ 2)) - 1 / 16 * ℓ' - (1 / 2 * x' 0 + 1 / 2 * x' 1) ≤
        1 / 6
      set g := √(x' 0 * x' 1)
      have hg0 : 0 ≤ g := Real.sqrt_nonneg _
      have hg : g ≤ (x' 0 + x' 1) / 2 := sqrt_mul_le_half_add (hx 0) (hx 1)
      have hF : √(ℓ' * g) ≤ ℓ' / 8 + 2 * g := by
        rw [show ℓ' / 8 + 2 * g = √((ℓ' / 8 + 2 * g) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (ℓ' / 8 - 2 * g)])
      have hdp : 1 / (3 * p' ^ 2) * p' ^ 2 = 1 / 3 := by field_simp
      have hd0 : 0 < 1 / (3 * p' ^ 2) := by positivity
      nlinarith [mul_nonneg hd0.le (sq_nonneg (2 * p' - 1))]
  · -- aggregators
    intro i
    refine ⟨?_, ?_⟩
    · show (4 / 3 : ℝ) = cesAggregate 2 fun _ => 4 / 3
      unfold cesAggregate
      rw [integral_Icc_const, ← Real.rpow_mul (by norm_num)]
      norm_num
    · intro y' hy' hint hint'
      rw [aggregatorProfit_eq]
      unfold cesAggregate
      show (1 / 2 : ℝ) * (∫ k in Icc (0 : ℝ) 1, y' k ^ (((2 : ℝ) - 1) / 2)) ^ ((2 : ℝ) / (2 - 1)) -
        ∫ k in Icc (0 : ℝ) 1, 1 / 2 * y' k ≤ 0
      have he : ((2 : ℝ) - 1) / 2 = 1 / 2 := by norm_num
      have he' : (2 : ℝ) / (2 - 1) = 2 := by norm_num
      rw [he, he', Real.rpow_two]
      simp only [← Real.sqrt_eq_rpow]
      have hint₀ : IntegrableOn (fun k => y' k ^ (((2 : ℝ) - 1) / 2)) (Icc 0 1) := hint
      have hsqint : IntegrableOn (fun k => √(y' k)) (Icc 0 1) := by
        rw [he] at hint₀
        simp only [← Real.sqrt_eq_rpow] at hint₀
        exact hint₀
      have hint₁ : IntegrableOn (fun k => 1 / 2 * y' k) (Icc 0 1) := hint'
      have hint₂ : IntegrableOn (fun k => 2 * (1 / 2 * y' k)) (Icc 0 1) := hint₁.const_mul 2
      have hyint : IntegrableOn y' (Icc 0 1) :=
        hint₂.congr_fun (fun k _ => by ring) measurableSet_Icc
      set A := ∫ k in Icc (0 : ℝ) 1, √(y' k)
      have hconst : IntegrableOn (fun _ : ℝ => A ^ 2) (Icc (0 : ℝ) 1) :=
        continuous_const.integrableOn_Icc
      have hpt : ∀ k ∈ Icc (0 : ℝ) 1, 2 * A * √(y' k) ≤ y' k + A ^ 2 := fun k hk => by
        have hs := Real.sq_sqrt (hy' k hk)
        nlinarith [sq_nonneg (√(y' k) - A)]
      have hmono := setIntegral_mono_on (hsqint.const_mul (2 * A))
        (hyint.add hconst) measurableSet_Icc hpt
      rw [integral_const_mul] at hmono
      simp only [Pi.add_apply] at hmono
      rw [integral_add hyint hconst, integral_Icc_const] at hmono
      rw [integral_const_mul]
      nlinarith
  · -- the household
    refine ⟨fun _ => by norm_num [eqAlloc], by norm_num [eqAlloc], ?_, ?_, ?_⟩
    · show (1 : ℝ) = sqrtProd fun _ => 1
      rw [sqrtProd_const zero_le_one]
    · rw [nonwageIncome_eq, Fin.sum_univ_two]
      norm_num [eqPrices, eqAlloc]
    · intro c' L' hc hL hbud
      rw [nonwageIncome_eq, Fin.sum_univ_two] at hbud
      have hb : 1 / 2 * c' 0 + 1 / 2 * c' 1 ≤ 1 / 16 * L' + 5 / 6 := hbud
      show √(sqrtProd c' * 1) - 3 / 512 * L' ^ 2 ≤ √((1 : ℝ) * 1) - 3 / 512 * (8 / 3) ^ 2
      rw [mul_one, mul_one, Real.sqrt_one]
      have hu0 : 0 ≤ sqrtProd c' := Real.sqrt_nonneg _
      have hu : sqrtProd c' ≤ (c' 0 + c' 1) / 2 := sqrt_mul_le_half_add (hc 0) (hc 1)
      have hs := Real.sq_sqrt hu0
      have hsu : √(sqrtProd c') ≤ (1 + sqrtProd c') / 2 := by
        nlinarith [sq_nonneg (√(sqrtProd c') - 1), Real.sqrt_nonneg (sqrtProd c')]
      nlinarith [sq_nonneg (L' - 8 / 3)]
  · -- goods markets clear
    intro i
    simp only [eqState, eqAlloc, integral_Icc_const, Fin.sum_univ_two]
    norm_num
  · -- the labor market clears
    simp only [eqAlloc, integral_Icc_const, Fin.sum_univ_two]
    norm_num
  · -- the final good is the numeraire
    refine ⟨⟨fun _ => 1, fun _ => zero_le_one, ?_, ?_⟩, ?_⟩
    · show (1 : ℝ) ≤ sqrtProd fun _ => 1
      rw [sqrtProd_const zero_le_one]
    · rw [Fin.sum_univ_two]
      norm_num [eqPrices]
    · rintro e ⟨c', hc, hC, rfl⟩
      rw [Fin.sum_univ_two]
      have hC' : 1 ≤ √(c' 0 * c' 1) := hC
      have h := sqrt_mul_le_half_add (hc 0) (hc 1)
      show 1 ≤ 1 / 2 * c' 0 + 1 / 2 * c' 1
      linarith
  · -- integrability over the firms of each sector
    intro i
    have hπ : firmProfit eqState eqPrices eqAlloc i = fun _ => 1 / 6 := funext (firmProfit_eq i)
    rw [hπ]
    simp only [eqState, eqPrices, eqAlloc]
    exact ⟨continuous_const.integrableOn_Icc, continuous_const.integrableOn_Icc,
      continuous_const.integrableOn_Icc, fun _ => continuous_const.integrableOn_Icc,
      continuous_const.integrableOn_Icc⟩

-- `φ_i = (1/2) (1/2) / (7/8) = 2/7`.
example (i : Fin 2) : (productionNetworkWithDistortions sqrtEconomy).φ eqState i = 2 / 7 := by
  simp only [productionNetworkWithDistortions, eqState]
  norm_num

-- `ψ_i = 1 - (1/4)(1/2) = 7/8`.
example (i : Fin 2) : (productionNetworkWithDistortions sqrtEconomy).ψ eqState i = 7 / 8 := by
  simp only [productionNetworkWithDistortions, eqState]
  norm_num

-- `q_i = ψ_i y_i = 7/6` and `a_i = ψ_i z_i = 7/2`.
example (i : Fin 2) :
    (productionNetworkWithDistortions sqrtEconomy).q eqState eqAlloc i = 7 / 6 := by
  simp only [productionNetworkWithDistortions, eqState, eqAlloc]
  norm_num

example (i : Fin 2) : (productionNetworkWithDistortions sqrtEconomy).a eqState i = 7 / 2 := by
  simp only [productionNetworkWithDistortions, eqState]
  norm_num

-- Goods market clearing counts the purchases `x_{ji}` of good `i` by every sector `j`.
example (s : State (Fin 2)) (P : Prices (Fin 2)) (A : Allocation (Fin 2))
    (h : (productionNetworkWithDistortions sqrtEconomy).IsEquilibrium s P A) :
    A.y 0 = A.c 0 + A.h 0 +
      ((∫ k in Icc (0 : ℝ) 1, A.xk 0 k 0) + ∫ k in Icc (0 : ℝ) 1, A.xk 1 k 0) := by
  have h0 := (h.2.2.2.2.2.1 0).2
  rwa [Fin.sum_univ_two] at h0

-- With a zero sectoral price there is no equilibrium: prices must be positive.
example (s : State (Fin 2)) (P : Prices (Fin 2)) (A : Allocation (Fin 2)) (hP : ∀ i, P.p i = 0) :
    ¬ (productionNetworkWithDistortions sqrtEconomy).IsEquilibrium s P A := by
  intro h
  have := h.1 0
  rw [hP] at this
  exact lt_irrefl 0 this

end DomainsTest.Economics.InputOutput.DistortedProductionNetwork
