/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Finance.MultipleBlockholders
import Mathlib.Tactic.NormNum

/-! # Tests for the Edmans–Manso model of multiple blockholders

Two instances of the model, with stakes `α = β = 1/4`:

* one blockholder (Kyle's model), `φ_a = 12`, `φ_b = 8`, `σ_η = 2`, `σ_ε = 1`: for the
  conjectures `â = 0`, `b̂ = 0`, the unique linear trading equilibrium has the order
  `x(v) = v / 2` and the price `p = y`, so `λ = σ_η / (2 σ_ε) = 1` and `γ = σ_ε / σ_η = 1/2`; the
  expected trading profit is `1` and price informativeness `1/2`. Ordering `v` instead is no
  linear equilibrium.
* four blockholders, `φ_a = 8`, `φ_b = 20`, `σ_η = 3`, `σ_ε = 2`: for the conjectures `â = 1`,
  `b̂ = 0`, so that `μ = 8 log 2`, the unique linear trading equilibrium has the orders
  `xᵢ(v) = (v - 8 log 2) / 3` and the price `p = 8 log 2 + 3 y / 5`; the expected trading profit
  is `3/5` and price informativeness `4/5`.
-/

open MeasureTheory
open scoped NNReal

namespace Domains.Economics.Finance.MultipleBlockholdersTest

open Domains.Economics.Finance

-- One blockholder: `I = 1`, `α = β = 1/4`, `φ_a = 12`, `φ_b = 8`, `σ_η = 2`, `σ_ε = 1`.
private noncomputable def kyle : BlockholderModel where
  I := 1
  α := 1 / 4
  β := 1 / 4
  φa := 12
  φb := 8
  ση := 2
  σε := 1
  one_le_I := le_rfl
  add_lt_one := by norm_num
  φa_pos := by norm_num
  φb_pos := by norm_num
  ση_pos := by norm_num
  σε_pos := by norm_num
  one_lt_manager := by norm_num
  one_lt_blockholders := by norm_num

-- Four blockholders: `I = 4`, `α = β = 1/4`, `φ_a = 8`, `φ_b = 20`, `σ_η = 3`, `σ_ε = 2`.
private noncomputable def four : BlockholderModel where
  I := 4
  α := 1 / 4
  β := 1 / 4
  φa := 8
  φb := 20
  ση := 3
  σε := 2
  one_le_I := by norm_num
  add_lt_one := by norm_num
  φa_pos := by norm_num
  φb_pos := by norm_num
  ση_pos := by norm_num
  σε_pos := by norm_num
  one_lt_manager := by norm_num
  one_lt_blockholders := by norm_num

private theorem sqrt_four : √(4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-! ### One blockholder -/

private theorem kyle_μ : kyle.φa * Real.log (1 + ((0 : ℝ≥0) : ℝ)) +
    kyle.φb * Real.log (1 + ∑ i, (((0 : Fin kyle.I → ℝ≥0) i : ℝ≥0) : ℝ)) = 0 := by
  simp

private theorem kyle_γ : 1 / √(kyle.I : ℝ) * (kyle.σε / kyle.ση) = 1 / 2 := by
  simp [kyle]

private theorem kyle_lam : √(kyle.I : ℝ) / (kyle.I + 1) * (kyle.ση / kyle.σε) = 1 := by
  norm_num [kyle]

private theorem kyle_iff (x : Fin kyle.I → ℝ → ℝ) (P : ℝ → ℝ) :
    kyle.IsLinearTradingEquilibrium 0 0 x P ↔ (∀ i v, x i v = v / 2) ∧ ∀ y, P y = y := by
  rw [(kyle.kyle_trading_equilibrium 0 0).1 x P, kyle_μ, kyle_γ, kyle_lam]
  constructor
  · rintro ⟨hx, hP⟩
    exact ⟨fun i v => by rw [hx]; ring, fun y => by rw [hP]; ring⟩
  · rintro ⟨hx, hP⟩
    exact ⟨fun i v => by rw [hx]; ring, fun y => by rw [hP]; ring⟩

-- Kyle's equilibrium: the order `v / 2` and the price `y`.
example : kyle.IsLinearTradingEquilibrium 0 0 (fun _ v => v / 2) (fun y => y) :=
  (kyle_iff _ _).2 ⟨fun _ _ => rfl, fun _ => rfl⟩

-- Ordering the whole firm value is no linear equilibrium.
example (P : ℝ → ℝ) : ¬ kyle.IsLinearTradingEquilibrium 0 0 (fun _ v => v) P := by
  intro h
  have := ((kyle_iff _ _).1 h).1 ⟨0, by decide⟩ 1
  norm_num at this

-- The expected trading profit `σ_η σ_ε / 2 = 1` and price informativeness `1/2`.
example (a : ℝ≥0) (b : Fin kyle.I → ℝ≥0) :
    kyle.tradingProfit (fun _ v => v / 2) (fun y => y) 0 0 ⟨0, by decide⟩ = 1 ∧
      kyle.priceInformativeness (fun _ v => v / 2) (fun y => y) a b = 1 / 2 := by
  obtain ⟨-, hprofit, hinfo⟩ := kyle.kyle_trading_equilibrium 0 0
  simp only [kyle_μ, kyle_γ, kyle_lam, sub_zero, zero_add, one_mul] at hprofit hinfo
  have hx : (fun (_ : Fin kyle.I) (v : ℝ) => 1 / 2 * v) = fun _ v => v / 2 := by
    funext _ v
    ring
  rw [hx] at hprofit hinfo
  refine ⟨?_, ?_⟩
  · rw [hprofit]
    norm_num [kyle]
  · rw [hinfo]
    norm_num [kyle]

/-! ### Four blockholders -/

private theorem four_μ : four.φa * Real.log (1 + ((1 : ℝ≥0) : ℝ)) +
    four.φb * Real.log (1 + ∑ i, (((0 : Fin four.I → ℝ≥0) i : ℝ≥0) : ℝ)) = 8 * Real.log 2 := by
  norm_num [four]

private theorem four_γ : 1 / √(four.I : ℝ) * (four.σε / four.ση) = 1 / 3 := by
  norm_num [four, sqrt_four]

private theorem four_lam : √(four.I : ℝ) / (four.I + 1) * (four.ση / four.σε) = 3 / 5 := by
  norm_num [four, sqrt_four]

private theorem four_iff (x : Fin four.I → ℝ → ℝ) (P : ℝ → ℝ) :
    four.IsLinearTradingEquilibrium 1 0 x P ↔
      (∀ i v, x i v = (v - 8 * Real.log 2) / 3) ∧ ∀ y, P y = 8 * Real.log 2 + 3 / 5 * y := by
  rw [(four.kyle_trading_equilibrium 1 0).1 x P, four_μ, four_γ, four_lam]
  constructor
  · rintro ⟨hx, hP⟩
    exact ⟨fun i v => by rw [hx]; ring, fun y => by rw [hP]⟩
  · rintro ⟨hx, hP⟩
    exact ⟨fun i v => by rw [hx]; ring, fun y => by rw [hP]⟩

-- The symmetric equilibrium: every blockholder orders `(v - μ) / 3`, the price is
-- `μ + 3 y / 5`, with `μ = 8 log 2`.
example : four.IsLinearTradingEquilibrium 1 0 (fun _ v => (v - 8 * Real.log 2) / 3)
    (fun y => 8 * Real.log 2 + 3 / 5 * y) :=
  (four_iff _ _).2 ⟨fun _ _ => rfl, fun _ => rfl⟩

-- An asymmetric profile, in which the first blockholder does not trade, is no linear
-- equilibrium.
example (P : ℝ → ℝ) : ¬ four.IsLinearTradingEquilibrium 1 0
    (fun i v => if i = ⟨0, by decide⟩ then 0 else (v - 8 * Real.log 2) / 3) P := by
  intro h
  have := ((four_iff _ _).1 h).1 ⟨0, by decide⟩ (8 * Real.log 2 + 3)
  norm_num at this

-- The expected trading profit `σ_η σ_ε / (√I (I + 1)) = 3/5` and price informativeness `4/5`.
example (a : ℝ≥0) (b : Fin four.I → ℝ≥0) :
    four.tradingProfit (fun _ v => (v - 8 * Real.log 2) / 3)
        (fun y => 8 * Real.log 2 + 3 / 5 * y) 1 0 ⟨2, by decide⟩ = 3 / 5 ∧
      four.priceInformativeness (fun _ v => (v - 8 * Real.log 2) / 3)
        (fun y => 8 * Real.log 2 + 3 / 5 * y) a b = 4 / 5 := by
  obtain ⟨-, hprofit, hinfo⟩ := four.kyle_trading_equilibrium 1 0
  simp only [four_μ, four_γ, four_lam] at hprofit hinfo
  have hx : (fun (_ : Fin four.I) (v : ℝ) => 1 / 3 * (v - 8 * Real.log 2)) =
      fun _ v => (v - 8 * Real.log 2) / 3 := by
    funext _ v
    ring
  rw [hx] at hprofit hinfo
  refine ⟨?_, ?_⟩
  · rw [hprofit]
    norm_num [four, sqrt_four]
  · rw [hinfo]
    norm_num [four]

end Domains.Economics.Finance.MultipleBlockholdersTest
