/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.InputOutput.LoveOfVarietyEconomy
import Mathlib.Tactic

/-!
# Tests for the production network with entry and love of variety

* the composite of equal quantities: with `ε = 2`, `M = 4` and `a = 3`, the Dixit–Stiglitz composite
  (`φ = 0`) is `4 ^ 2 * 3 = 48` and the composite without love of variety (`φ = 1 / 2`) is
  `4 * 3 = 12`;
* in the economy `oneSector` with one industry, `β = 1`, `Ω = 0`, `α = 1`, `ε = 2`, `σ = 2`,
  `f = 0` and `φ = 0`, with `M = 1`, `z = 1` and the constant markup `2`: the supplier and consumer
  centralities are `β` and `μ ^ (1 - σ) M̃ ^ (σ - 1) α z ^ (σ - 1) = 1 / 2`, and the allocation
  with price `2`, wage `1`, consumption, output and labor `1` and no inputs is a general
  equilibrium;
* for `σ < 1`, in the economy `twoSectorLow` with two industries, `β = (1, 1)`, `Ω = 1`,
  `α = (1, 1)`, `ε = (2, 2)`, `σ = 1 / 2`, `f = 0` and `φ = 0`: the utility is `1 / 2` when both
  industries consume `1` and `0`, not larger, when one industry is dropped, and a firm without
  labor has no output.
-/

open MeasureTheory Matrix
open Domains.Economics.InputOutput.LoveOfVarietyEconomy

namespace DomainsTest.Economics.InputOutput.LoveOfVarietyEconomy

example : varietyComposite 2 0 4 (fun _ => 3) = 48 := by
  rw [varietyComposite_const_dixitStiglitz (by norm_num) (by norm_num) (by norm_num)]
  norm_num

example : varietyComposite 2 (1 / 2) 4 (fun _ => 3) = 12 := by
  rw [varietyComposite_const_noLoveOfVariety (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- One industry: `β = 1`, `Ω = 0`, `α = 1`, `ε = 2`, `σ = 2`, `f = 0`, `φ = 0`. -/
def oneSector : Economy 1 where
  β := fun _ => 1
  Ω := 0
  α := fun _ => 1
  ε := fun _ => 2
  σ := 2
  f := fun _ => 0
  φ := fun _ => 0
  β_nonneg := fun _ => zero_le_one
  Ω_nonneg := fun _ _ => le_rfl
  α_pos := fun _ => one_pos
  one_lt_ε := fun _ => by norm_num
  σ_pos := by norm_num
  σ_ne_one := by norm_num
  f_nonneg := fun _ => le_rfl

-- With `Ω = 0` the supplier matrix is the identity, so the supplier centrality is `β`.
example (M μ : Fin 1 → ℝ) : oneSector.supplierCentrality M μ = oneSector.β := by
  have h : oneSector.supplierMatrix M μ = 1 := by
    simp [Economy.supplierMatrix, oneSector]
  simp [Economy.supplierCentrality, h]

-- The consumer centrality is `μ ^ (1 - σ) M̃ ^ (σ - 1) α z ^ (σ - 1)`, here `1 / 2` for `μ = 2`.
example (M z : Fin 1 → ℝ) (hM : M = fun _ => 1) (hz : z = fun _ => 1) :
    oneSector.consumerCentrality M (fun _ => 2) z = fun _ => 1 / 2 := by
  have h : oneSector.consumerMatrix M (fun _ => 2) = 1 := by
    simp [Economy.consumerMatrix, oneSector]
  subst hM hz
  unfold Economy.consumerCentrality
  rw [h, inv_one, Matrix.one_mul]
  ext k
  have hk : k = 0 := Subsingleton.elim _ _
  subst hk
  simp [oneSector, Economy.massTilde, Matrix.mulVec, dotProduct]
  norm_num

/-- The allocation with price `2`, wage `1`, consumption, output and labor `1` and no inputs. -/
noncomputable def oneSectorAllocation : Allocation 1 where
  price := fun _ _ => 2
  wage := 1
  cons := fun _ _ => 1
  output := fun _ _ => 1
  labor := fun _ _ => 1
  input := fun _ _ _ _ => 0

-- With `Ω = 0` and `z = 1`, a firm's output is its labor.
theorem oneSector_production (M : Fin 1 → ℝ) (l : ℝ) (hl : 0 ≤ l) (x : Fin 1 → ℝ → ℝ) :
    oneSector.production M (fun _ => 1) 0 l x = l := by
  unfold Economy.production ces
  rw [ite_eq_right (by norm_num [oneSector]), Fintype.sum_option]
  simp [oneSector]
  rw [← Real.rpow_mul hl]
  norm_num

-- Integrals of constants over `[0, 1]`.
theorem integral_const_Icc (c : ℝ) : ∫ _ in Set.Icc (0 : ℝ) 1, c = c := by simp

theorem integrableOn_const_Icc (c : ℝ) : IntegrableOn (fun _ : ℝ => c) (Set.Icc (0 : ℝ) 1) :=
  integrableOn_const (by simp) (by simp)

-- The household's utility is the square of the integral of `c ^ (1 / 2)`.
theorem oneSector_utility (c : Fin 1 → ℝ → ℝ) :
    oneSector.utility (fun _ => 1) c = (∫ i in Set.Icc (0 : ℝ) 1, c 0 i ^ ((1 : ℝ) / 2)) ^ 2 := by
  unfold Economy.utility ces varietyComposite
  rw [ite_eq_right (by norm_num [oneSector])]
  simp [oneSector]
  norm_num
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (sq_nonneg _)]

-- The household's utility is at most `1` for a plan within the budget `∫ 2 c ≤ 2`.
theorem oneSector_utility_le (c : Fin 1 → ℝ → ℝ)
    (hc : oneSector.IsConsumptionPlan (fun _ => 1) (fun _ _ => 2) c)
    (hb : expenditure (fun _ => 1) (fun _ _ => 2) c ≤ 2) :
    oneSector.utility (fun _ => 1) c ≤ 1 := by
  rw [oneSector_utility]
  obtain ⟨hnn, hi, hp⟩ := hc 0
  have hi' : IntegrableOn (fun i => c 0 i ^ ((1 : ℝ) / 2)) (Set.Icc (0 : ℝ) 1) := by
    have h := hi
    norm_num [oneSector] at h ⊢
    exact h
  have hp' : IntegrableOn (fun i => 2 * c 0 i) (Set.Icc (0 : ℝ) 1) := by
    simpa using hp
  have hc1 : IntegrableOn (c 0) (Set.Icc (0 : ℝ) 1) := by
    have h := hp'.const_mul (1 / 2 : ℝ)
    simp at h
    exact h
  have hexp : expenditure (fun _ => 1) (fun _ _ => 2) c = 2 * ∫ i in Set.Icc (0 : ℝ) 1, c 0 i := by
    simp [expenditure, integral_const_mul]
  have hle : ∫ i in Set.Icc (0 : ℝ) 1, c 0 i ^ ((1 : ℝ) / 2) ≤
      ∫ i in Set.Icc (0 : ℝ) 1, (c 0 i + 1) / 2 := by
    refine setIntegral_mono_on hi' ((hc1.add (integrableOn_const_Icc 1)).div_const 2)
      measurableSet_Icc fun i hi0 => ?_
    have h0 := hnn i (by simpa using hi0)
    rw [← Real.sqrt_eq_rpow]
    nlinarith [Real.sq_sqrt h0, sq_nonneg (Real.sqrt (c 0 i) - 1)]
  have hint : ∫ i in Set.Icc (0 : ℝ) 1, (c 0 i + 1) / 2 =
      ((∫ i in Set.Icc (0 : ℝ) 1, c 0 i) + 1) / 2 := by
    rw [integral_div, integral_add hc1 (integrableOn_const_Icc 1), integral_const_Icc]
  have hs0 : 0 ≤ ∫ i in Set.Icc (0 : ℝ) 1, c 0 i ^ ((1 : ℝ) / 2) :=
    setIntegral_nonneg measurableSet_Icc fun i hi0 =>
      Real.rpow_nonneg (hnn i (by simpa using hi0)) _
  have hmain : ∫ i in Set.Icc (0 : ℝ) 1, c 0 i ≤ 1 := by linarith
  nlinarith

-- The allocation `oneSectorAllocation` is a general equilibrium of `oneSector` for `M = 1`,
-- `z = 1` and the constant markup `2`: a one-sector economy with a household and firms that
-- satisfy every condition of `Economy.IsGeneralEquilibrium`.
theorem oneSector_equilibrium :
    oneSector.IsGeneralEquilibrium (fun _ => 1) (fun _ => 1) (fun _ _ _ => 2)
      oneSectorAllocation := by
  have hcost : ∀ (l : ℝ) (x : Fin 1 → ℝ → ℝ),
      inputCost (fun _ => (1 : ℝ)) oneSectorAllocation.price oneSectorAllocation.wage l x =
        l + ∫ j in Set.Icc (0 : ℝ) 1, 2 * x 0 j := by
    intro l x
    simp [inputCost, oneSectorAllocation]
  have hcost1 : inputCost (fun _ => (1 : ℝ)) oneSectorAllocation.price oneSectorAllocation.wage 1
      (fun _ _ => 0) = 1 := by
    rw [hcost]
    simp
  have hprofit : ∀ i, oneSector.profit (fun _ => 1) oneSectorAllocation 0 i = 1 := by
    intro i
    have h := hcost1
    simp only [Economy.profit]
    rw [show oneSectorAllocation.labor 0 i = 1 from rfl,
      show oneSectorAllocation.input 0 i = fun _ _ => 0 from rfl, h]
    simp [oneSectorAllocation, oneSector]
    norm_num
  have hincome : oneSector.income (fun _ => 1) oneSectorAllocation = 2 := by
    simp only [Economy.income, Fin.sum_univ_one, hprofit]
    simp [oneSectorAllocation]
    norm_num
  have hexp : expenditure (fun _ => 1) oneSectorAllocation.price oneSectorAllocation.cons = 2 := by
    simp [expenditure, oneSectorAllocation]
  refine
    { mass_pos := fun _ => one_pos
      productivity_pos := fun _ => one_pos
      wage_eq_one := rfl
      price_pos := fun _ _ _ => two_pos
      firm_plan := ?_
      output_eq := ?_
      cost_min := ?_
      markup_pricing := ?_
      household_plan := ?_
      budget := ?_
      utility_max := ?_
      profit_integrable := ?_
      labor_integrable := ?_
      demand_integrable := ?_
      goods_clear := ?_
      labor_clear := ?_ }
  · intro k i _
    refine ⟨zero_le_one, fun m => ⟨fun j _ => le_rfl, ?_, ?_⟩⟩
    · have : oneSectorAllocation.input k i = fun _ _ => 0 := rfl
      simp [this]
    · simp [oneSectorAllocation]
  · intro k i _
    have hk : k = 0 := Subsingleton.elim _ _
    subst hk
    show (1 : ℝ) = oneSector.production (fun _ => 1) (fun _ => 1) 0 1 (fun _ _ => 0)
    rw [oneSector_production _ _ zero_le_one]
  · intro k i _ l' x' hplan hout
    have hk : k = 0 := Subsingleton.elim _ _
    subst hk
    have hl : 1 ≤ l' := by
      have h := hout
      change (1 : ℝ) ≤ _ at h
      rwa [oneSector_production _ _ hplan.1] at h
    have hnn : 0 ≤ ∫ j in Set.Icc (0 : ℝ) 1, 2 * x' 0 j :=
      setIntegral_nonneg measurableSet_Icc fun j hj => by
        have := (hplan.2 0).1 j (by simpa using hj)
        positivity
    have h1 : inputCost (fun _ => (1 : ℝ)) oneSectorAllocation.price oneSectorAllocation.wage
        (oneSectorAllocation.labor 0 i) (oneSectorAllocation.input 0 i) = 1 := hcost1
    rw [h1, hcost]
    linarith
  · intro k i _
    have hk : k = 0 := Subsingleton.elim _ _
    subst hk
    have h1 : inputCost (fun _ => (1 : ℝ)) oneSectorAllocation.price oneSectorAllocation.wage
        (oneSectorAllocation.labor 0 i) (oneSectorAllocation.input 0 i) = 1 := hcost1
    rw [h1]
    simp [oneSectorAllocation]
  · intro k
    refine ⟨fun i _ => zero_le_one, ?_, ?_⟩ <;> simp [oneSectorAllocation, oneSector]
  · show expenditure (fun _ => 1) oneSectorAllocation.price oneSectorAllocation.cons ≤ _
    rw [hexp, hincome]
  · intro c' hc' hb
    refine (oneSector_utility_le c' hc' (hb.trans hincome.le)).trans ?_
    show 1 ≤ oneSector.utility (fun _ => 1) (fun _ _ => 1)
    rw [oneSector_utility]
    simp
  · intro k
    have hk : k = 0 := Subsingleton.elim _ _
    subst hk
    have : oneSector.profit (fun _ => 1) oneSectorAllocation 0 = fun _ => 1 := funext hprofit
    rw [this]
    exact integrableOn_const_Icc 1
  · intro k
    exact integrableOn_const_Icc 1
  · intro k i _ l
    exact integrableOn_const_Icc 0
  · intro k i _
    simp [oneSectorAllocation]
  · simp [oneSectorAllocation, oneSector]

/-- Two industries with `σ = 1 / 2`: `β = (1, 1)`, `Ω = 1`, `α = (1, 1)`, `ε = (2, 2)`, `f = 0`
and `φ = 0`. -/
noncomputable def twoSectorLow : Economy 2 where
  β := fun _ => 1
  Ω := 1
  α := fun _ => 1
  ε := fun _ => 2
  σ := 1 / 2
  f := fun _ => 0
  φ := fun _ => 0
  β_nonneg := fun _ => zero_le_one
  Ω_nonneg := fun k l => by
    rw [Matrix.one_apply]
    split_ifs <;> norm_num
  α_pos := fun _ => one_pos
  one_lt_ε := fun _ => by norm_num
  σ_pos := by norm_num
  σ_ne_one := by norm_num
  f_nonneg := fun _ => le_rfl

-- The composite of the quantity `1` over the mass `1` is `1`, and of the quantity `0` is `0`.
theorem composite_one : varietyComposite 2 0 1 (fun _ => 1) = 1 := by
  rw [varietyComposite_const_dixitStiglitz (by norm_num) (by norm_num) (by norm_num)]
  simp

theorem composite_zero : varietyComposite 2 0 1 (fun _ => 0) = 0 := by
  rw [varietyComposite_const_dixitStiglitz (by norm_num) (by norm_num) (le_refl _)]
  simp

-- With both industries consumed, the utility is `(1 + 1) ^ (-1) = 1 / 2`.
theorem twoSectorLow_utility_both :
    twoSectorLow.utility (fun _ => 1) (fun _ _ => 1) = 1 / 2 := by
  unfold Economy.utility ces
  simp only [twoSectorLow, composite_one]
  rw [ite_eq_right (by norm_num)]
  norm_num

-- With one industry dropped, the utility is the limit `0`, not larger than with both: without
-- the limit value, `0 ^ (-1) = 0` in Lean would make it `1`.
theorem twoSectorLow_utility_dropped :
    twoSectorLow.utility (fun _ => 1) (fun k _ => if k = 0 then 1 else 0) = 0 := by
  unfold Economy.utility ces
  have h1 : varietyComposite (twoSectorLow.ε 1) (twoSectorLow.φ 1) 1
      (fun _ => if (1 : Fin 2) = 0 then (1 : ℝ) else 0) = 0 := by
    simpa [twoSectorLow] using composite_zero
  rw [ite_eq_left]
  refine ⟨by norm_num [twoSectorLow], 1, by norm_num [twoSectorLow], ?_⟩
  simpa using h1

-- A firm of industry `0` without labor has no output, however many inputs it buys.
theorem twoSectorLow_production_no_labor :
    twoSectorLow.production (fun _ => 1) (fun _ => 1) 0 0 (fun _ _ => 1) = 0 := by
  unfold Economy.production ces
  rw [ite_eq_left]
  exact ⟨by norm_num [twoSectorLow], none, by norm_num [twoSectorLow], by simp⟩

end DomainsTest.Economics.InputOutput.LoveOfVarietyEconomy
