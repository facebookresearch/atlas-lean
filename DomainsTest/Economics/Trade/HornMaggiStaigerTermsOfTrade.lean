/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Trade.HornMaggiStaigerTermsOfTrade
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for subsidy constraints and the terms of trade in the Horn–Maggi–Staiger model

The linear–linear sector of the tests of the Horn–Maggi–Staiger model: Home's demand `α - p` and
supply `q`, and Foreign's supply `p*` and demand `4 - p*`, so that Foreign's export supply is
`E*(p*) = 2p* - 4`. With `α = 12` and `σ = γ = 1`, the consumer price is `p(m; s) = (12 - s - m)/2`,
the world price `P*(m) = (m + 4)/2`, and Home's welfare
`W(m; s) = -3m²/4 + 3m + c(s)` for some `c(s)`, so that Home's choice of import volume is `2` for
every subsidy near `0`, the noncooperative subsidy `σ - γ`.

* The import volume `2` is Home's choice for every subsidy in `(-10, 10)`: the prices are positive
  there, and `W(m; s) - W(2; s) = -3(m - 2)²/4`.
* `∂²W/∂m² = -3/2` at the noncooperative choice.
* The theorem applies to the sector's model, with the state `(1, 1, 12)` almost surely: the choice,
  the terms of trade and Foreign's welfare have the derivative `0` at the noncooperative subsidy.
-/

namespace DomainsTest.Economics.HornMaggiStaigerTermsOfTrade

open Domains.Economics.HornMaggiStaiger Domains.Economics.HornMaggiStaiger.Economy Filter Topology
open MeasureTheory Set

-- The technology `f(L) = √2 √L = √(2L)`.
noncomputable def tech (L : ℝ) : ℝ := Real.sqrt 2 * Real.sqrt L

theorem concaveOn_tech : ConcaveOn ℝ (Ici 0) tech := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  have h := Real.strictConcaveOn_sqrt.concaveOn.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h ⊢
  simp only [tech]
  nlinarith [mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg 2)]

-- At a positive price `q`, the labor input `q²/2` maximizes the profit `q f(L) - L`, with output
-- `q` and profit `q²/2`.
theorem isProfitMax_tech {q : ℝ} (hq : 0 < q) : ∃ L, 0 ≤ L ∧ q = tech L ∧
    q ^ 2 / 2 = q * tech L - L ∧ ∀ L', 0 ≤ L' → q * tech L' - L' ≤ q ^ 2 / 2 := by
  have hout : tech (q ^ 2 / 2) = q := by
    rw [tech, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), show 2 * (q ^ 2 / 2) = q ^ 2 by ring,
      Real.sqrt_sq hq.le]
  refine ⟨q ^ 2 / 2, by positivity, hout.symm, by rw [hout]; ring, fun L' hL' => ?_⟩
  have hy : tech L' ^ 2 = 2 * L' := by
    rw [tech, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hL']
  nlinarith [sq_nonneg (q - tech L')]

-- The utility `ac - c²/2` is concave.
theorem concaveOn_quadUtility (a : ℝ) : ConcaveOn ℝ univ fun c : ℝ => a * c - c ^ 2 / 2 := by
  refine ⟨convex_univ, fun x _ y _ t u ht hu htu => ?_⟩
  obtain rfl : u = 1 - t := by linarith
  simp only [smul_eq_mul]
  nlinarith [mul_nonneg (mul_nonneg ht hu) (sq_nonneg (x - y))]

-- With the utility `ac - c²/2`, the demand `a - p` maximizes utility net of expenditure.
theorem isUtilityMax_quad (a p c : ℝ) :
    a * c - c ^ 2 / 2 - p * c ≤ a * (a - p) - (a - p) ^ 2 / 2 - p * (a - p) := by
  nlinarith [sq_nonneg (a - p - c)]

theorem monotoneOn_half_sq : MonotoneOn (fun q : ℝ => q ^ 2 / 2) (Ioi 0) := by
  intro a ha b hb hab
  have ha' : 0 < a := ha
  simp only
  nlinarith

-- The linear–linear economy.
noncomputable def economy : Economy where
  technology := tech
  concaveOn_technology := concaveOn_tech
  supply q := q
  profit q := q ^ 2 / 2
  isProfitMax q hq := isProfitMax_tech hq
  monotoneOn_supply := fun _ _ _ _ h => h
  monotoneOn_profit := monotoneOn_half_sq
  foreignTechnology := tech
  concaveOn_foreignTechnology := concaveOn_tech
  foreignSupply q := q
  foreignProfit q := q ^ 2 / 2
  isProfitMax_foreign q hq := isProfitMax_tech hq
  monotoneOn_foreignSupply := fun _ _ _ _ h => h
  monotoneOn_foreignProfit := monotoneOn_half_sq
  utility α c := α * c - c ^ 2 / 2
  concaveOn_utility α := concaveOn_quadUtility α
  demand α p := α - p
  isUtilityMax α p _ c := isUtilityMax_quad α p c
  antitoneOn_demand α := fun _ _ _ _ h => by simp only; linarith
  foreignUtility c := 4 * c - c ^ 2 / 2
  concaveOn_foreignUtility := concaveOn_quadUtility 4
  foreignDemand p := 4 - p
  isUtilityMax_foreign p _ c := isUtilityMax_quad 4 p c
  antitoneOn_foreignDemand := fun _ _ _ _ h => by simp only; linarith
  worldPrice α τ s := (α + 4 - 2 * τ - s) / 4
  clears α τ s := by ring

theorem worldPrice_eq (α τ s : ℝ) : economy.worldPrice α τ s = (α + 4 - 2 * τ - s) / 4 := rfl

theorem imports_eq (α τ s : ℝ) : economy.imports α τ s = (α - 4 - 2 * τ - s) / 2 := by
  simp only [Economy.imports, Economy.consumerPrice, Economy.producerPrice, economy]
  ring

-- Home's welfare, in closed form.
theorem homeWelfare_eq (σ γ α τ s : ℝ) : economy.homeWelfare σ γ α τ s =
    (α - ((α + 4 - 2 * τ - s) / 4 + τ)) ^ 2 / 2 + ((α + 4 - 2 * τ - s) / 4 + τ + s) ^ 2 / 2 +
      τ * ((α - 4 - 2 * τ - s) / 2) - s * ((α + 4 - 2 * τ - s) / 4 + τ + s) +
      σ * ((α + 4 - 2 * τ - s) / 4 + τ + s) - γ * (α - ((α + 4 - 2 * τ - s) / 4 + τ)) := by
  simp only [Economy.homeWelfare, Economy.consumerSurplus, Economy.imports,
    Economy.consumerPrice, Economy.producerPrice, economy]
  ring

-- Global welfare, in closed form.
theorem globalWelfare_eq (σ γ α τ s : ℝ) : economy.globalWelfare σ γ α τ s =
    economy.homeWelfare σ γ α τ s + (4 - (α + 4 - 2 * τ - s) / 4) ^ 2 / 2 +
      ((α + 4 - 2 * τ - s) / 4) ^ 2 / 2 := by
  simp only [Economy.globalWelfare, Economy.foreignWelfare, Economy.foreignConsumerSurplus,
    economy]
  ring

theorem concaveOn_homeWelfare (σ γ α : ℝ) :
    ConcaveOn ℝ univ fun x : ℝ × ℝ => economy.homeWelfare σ γ α x.1 x.2 := by
  refine ⟨convex_univ, fun x _ y _ t u ht hu htu => ?_⟩
  obtain rfl : u = 1 - t := by linarith
  simp only [smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    homeWelfare_eq]
  nlinarith [mul_nonneg (mul_nonneg ht hu) (sq_nonneg (x.1 - y.1 + (x.2 - y.2) / 2)),
    mul_nonneg (mul_nonneg ht hu) (sq_nonneg (x.2 - y.2))]

theorem concaveOn_globalWelfare (σ γ α : ℝ) :
    ConcaveOn ℝ univ fun x : ℝ × ℝ => economy.globalWelfare σ γ α x.1 x.2 := by
  refine ⟨convex_univ, fun x _ y _ t u ht hu htu => ?_⟩
  obtain rfl : u = 1 - t := by linarith
  simp only [smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    globalWelfare_eq, homeWelfare_eq]
  nlinarith [mul_nonneg (mul_nonneg ht hu) (sq_nonneg (x.1 - y.1 + (x.2 - y.2) / 2)),
    mul_nonneg (mul_nonneg ht hu) (sq_nonneg (x.2 - y.2))]

-- The state `(σ, γ, α) = (1, 1, 12)`.
def state : ℝ × ℝ × ℝ := (1, 1, 12)

-- The model with the state `(1, 1, 12)` almost surely and the contracting costs `cs` and `cp`.
noncomputable def model (cs cp : ℝ) : Model where
  economy := economy
  concaveOn_homeWelfare σ γ α _ _ := concaveOn_homeWelfare σ γ α
  concaveOn_globalWelfare σ γ α _ _ := concaveOn_globalWelfare σ γ α
  stateDist := Measure.dirac state
  isProbabilityMeasure_stateDist := inferInstance
  ae_pos := by
    rw [ae_dirac_eq]
    simp [state]
  ae_naturalImporter := by
    rw [ae_dirac_eq]
    simp only [Filter.eventually_pure, state, imports_eq]
    norm_num
  stateCost := cs
  policyCost := cp

-- The consumer price `p(m; s) = (12 - s - m)/2`, the world price `P*(m) = (m + 4)/2`, and Home's
-- choice of import volume `2`.
noncomputable def price (m s : ℝ) : ℝ := (12 - s - m) / 2
noncomputable def worldPriceOf (m : ℝ) : ℝ := (m + 4) / 2
def choice (_ : ℝ) : ℝ := 2

theorem demand_eq : economy.demand 12 = fun p => 12 - p := rfl

theorem supply_eq : economy.supply = fun q => q := rfl

theorem exportSupply_eq : economy.exportSupply = fun p => p - (4 - p) := rfl

theorem contDiff_demand : ContDiff ℝ 2 (economy.demand 12) := by
  rw [demand_eq]; fun_prop

theorem contDiff_supply : ContDiff ℝ 2 economy.supply := by
  rw [supply_eq]; fun_prop

theorem contDiff_exportSupply : ContDiff ℝ 2 economy.exportSupply := by
  rw [exportSupply_eq]; fun_prop

theorem deriv_demand (p : ℝ) : deriv (economy.demand 12) p = -1 := by
  rw [demand_eq]
  exact ((hasDerivAt_id' p).const_sub 12).deriv

theorem deriv_supply (q : ℝ) : deriv economy.supply q = 1 := by
  rw [supply_eq]
  exact (hasDerivAt_id' q).deriv

theorem deriv_exportSupply (p : ℝ) : deriv economy.exportSupply p = 2 := by
  rw [exportSupply_eq]
  have h : HasDerivAt (fun p : ℝ => p - (4 - p)) 2 p := by
    convert (hasDerivAt_id' p).sub ((hasDerivAt_id' p).const_sub 4) using 1
    norm_num
  exact h.deriv

theorem price_eq (m s : ℝ) :
    economy.demand 12 (price m s) - economy.supply (price m s + s) = m := by
  simp only [demand_eq, supply_eq, price]
  ring

theorem worldPriceOf_eq (m : ℝ) : economy.exportSupply (worldPriceOf m) = m := by
  simp only [exportSupply_eq, worldPriceOf]
  ring

-- Home's welfare, in closed form.
theorem importWelfare_eq (m s : ℝ) : economy.importWelfare 1 1 12 price worldPriceOf m s =
    (12 + s + m) ^ 2 / 8 + (12 + s - m) ^ 2 / 8 + m * (8 - s - 2 * m) / 2 -
      (s - 1) * (12 + s - m) / 2 - (12 + s + m) / 2 := by
  simp only [importWelfare, consumerSurplus, economy, price, worldPriceOf]
  ring

theorem importWelfare_sub (m s : ℝ) : economy.importWelfare 1 1 12 price worldPriceOf m s -
    economy.importWelfare 1 1 12 price worldPriceOf 2 s = -(3 / 4) * (m - 2) ^ 2 := by
  rw [importWelfare_eq, importWelfare_eq]
  ring

-- The import volume `2` is Home's choice for every subsidy in `(-10, 10)`.
theorem isImportChoice_two {s : ℝ} (hs : s ∈ Ioo (-10 : ℝ) 10) :
    economy.IsImportChoice 1 1 12 price worldPriceOf s 2 := by
  refine ⟨⟨?_, ?_, ?_⟩, fun m _ => ?_, fun m _ heq => ?_⟩
  · simp only [price]; linarith [hs.2]
  · simp only [price]; linarith [hs.1]
  · simp only [worldPriceOf]; norm_num
  · have h := importWelfare_sub m s
    nlinarith [sq_nonneg (m - 2)]
  · have h := importWelfare_sub m s
    rw [heq, sub_self] at h
    have h2 : (m - 2) ^ 2 = 0 := by linarith
    have h3 : m - 2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
    linarith

-- `∂²W/∂m² = -3/2` at the noncooperative choice.
theorem deriv_deriv_importWelfare :
    deriv (fun m => deriv (fun m' => economy.importWelfare 1 1 12 price worldPriceOf m' (1 - 1)) m)
      2 = -3 / 2 := by
  have hW : (fun m' => economy.importWelfare 1 1 12 price worldPriceOf m' (1 - 1)) =
      fun m' => 36 + 3 * m' - 3 / 4 * m' ^ 2 := by
    funext m'
    rw [importWelfare_eq]
    ring
  have hd : (fun m => deriv (fun m' => economy.importWelfare 1 1 12 price worldPriceOf m' (1 - 1))
      m) = fun m => 3 - 3 / 2 * m := by
    funext m
    rw [hW]
    have h : HasDerivAt (fun m' : ℝ => 36 + 3 * m' - 3 / 4 * m' ^ 2) (3 - 3 / 2 * m) m := by
      convert (((hasDerivAt_id' m).const_mul 3).const_add 36).sub
        ((hasDerivAt_pow 2 m).const_mul (3 / 4)) using 1
      norm_num
      ring
    exact h.deriv
  rw [hd]
  have h : HasDerivAt (fun m : ℝ => 3 - 3 / 2 * m) (-3 / 2) 2 := by
    convert ((hasDerivAt_id' (2 : ℝ)).const_mul (3 / 2)).const_sub 3 using 1
    norm_num
  exact h.deriv

-- The theorem applies to the linear–linear sector.
theorem deriv_demand_neg (p : ℝ) : deriv (economy.demand 12) p < 0 := by
  rw [deriv_demand]; norm_num

theorem deriv_supply_pos (q : ℝ) : 0 < deriv economy.supply q := by
  rw [deriv_supply]; norm_num

theorem deriv_exportSupply_pos (p : ℝ) : 0 < deriv economy.exportSupply p := by
  rw [deriv_exportSupply]; norm_num

theorem hasDerivAt_choice :
    HasDerivAt choice 0 (1 - 1) ∧ HasDerivAt (fun s => worldPriceOf (choice s)) 0 (1 - 1) ∧
      HasDerivAt (fun s => economy.foreignWelfareAt (worldPriceOf (choice s))) 0 (1 - 1) := by
  refine Model.hasDerivAt_importChoice (model 0 0) one_pos one_pos contDiff_demand
    deriv_demand_neg contDiff_supply deriv_supply_pos contDiff_exportSupply
    deriv_exportSupply_pos price_eq worldPriceOf_eq ?_ ?_
  · have hmem : Ioo (-10 : ℝ) 10 ∈ 𝓝 ((1 : ℝ) - 1) := Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [hmem] with s hs
    exact isImportChoice_two hs
  · change deriv (fun m => deriv (fun m' => economy.importWelfare 1 1 12 price worldPriceOf m'
      (1 - 1)) m) 2 < 0
    rw [deriv_deriv_importWelfare]
    norm_num

end DomainsTest.Economics.HornMaggiStaigerTermsOfTrade
