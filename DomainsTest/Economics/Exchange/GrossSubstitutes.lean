/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Exchange.GrossSubstitutes
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

open Filter Topology
open MathlibExt.Economics

namespace MathlibExtTest.Economics.Exchange.GrossSubstitutes

/-! ## Weak but not strict gross substitutes: no trade -/

/-- Two consumers who always demand their own endowments. -/
def noTrade : ExchangeEquilibriumExistence.ExchangeEconomy (Fin 2) (Fin 2) where
  endowment := ![![1, 0], ![0, 1]]
  demand := fun i _ => ![![1, 0], ![0, 1]] i

theorem noTrade_excessDemand : noTrade.excessDemand = fun _ => 0 := by
  funext p
  simp [ExchangeEquilibriumExistence.ExchangeEconomy.excessDemand, noTrade]

/-- Zero excess demand has weak gross substitutes, but not gross substitutes. -/
theorem noTrade_wgs_not_gs :
    IsWeakGrossSubstitutes noTrade.excessDemand ∧ ¬ IsGrossSubstitutes noTrade.excessDemand := by
  rw [noTrade_excessDemand]
  exact ⟨isWeakGrossSubstitutes_const 0, not_isGrossSubstitutes_const 0⟩

/-- Weak gross substitutes does not give unique prices: every relative price `q` clears both
markets, so `(1, 1)` and `(2, 1)` are distinct normalized equilibrium prices. -/
theorem noTrade_nonunique :
    IsWeakGrossSubstitutes noTrade.excessDemand ∧
      noTrade.excessDemand (normalizedPrice 1) = 0 ∧
      noTrade.excessDemand (normalizedPrice 2) = 0 ∧ (1 : ℝ) ≠ 2 := by
  refine ⟨noTrade_wgs_not_gs.1, ?_, ?_, by norm_num⟩ <;> rw [noTrade_excessDemand]

/-! ## Fixed expenditure shares need not be equal -/

/-- At prices `(2, 1)` the endowment `(1, 2)` is worth `4`. With shares `(1/4, 3/4)`,
quantities are `(1/2, 3)` and expenditures are `(1, 3)`. -/
example : let p : Fin 2 → ℝ := ![2, 1]; let e : Fin 2 → ℝ := ![1, 2];
    let x := shareDemand ![1 / 4, 3 / 4] e p;
    x 0 = 1 / 2 ∧ x 1 = 3 ∧ p 0 * x 0 = 1 ∧ p 1 * x 1 = 3 := by
  norm_num [shareDemand, dotProduct, Fin.sum_univ_two]

/-! ## Equal-share demand: a nontrivial gross-substitutes example -/

/-- Equal expenditure shares. -/
noncomputable def half : Fin 2 → ℝ := ![1 / 2, 1 / 2]

theorem half_sum : ∑ l, half l = 1 := by
  simp [half, Fin.sum_univ_two]
  norm_num

theorem half_pos : ∀ l, 0 < half l := by
  intro l
  fin_cases l <;> norm_num [half]

theorem gs_shareDemand_one_one : IsGrossSubstitutes (shareDemand half ![1, 1]) :=
  isGrossSubstitutes_shareDemand half_pos (by intro l; fin_cases l <;> norm_num)

/-- The strict increase on a concrete pair: raising the price of good `1` from `1` to `2` raises
the demand for good `0` from `1` to `3/2`. -/
theorem shareDemand_values :
    shareDemand half ![1, 1] ![1, 1] 0 = 1 ∧ shareDemand half ![1, 1] ![1, 2] 0 = 3 / 2 := by
  constructor <;> simp [shareDemand, half, dotProduct, Fin.sum_univ_two] <;> norm_num

/-- Gross substitutes implies weak gross substitutes, here for the excess demand. -/
theorem wgs_shareExcess :
    IsWeakGrossSubstitutes (fun p => shareDemand half ![1, 1] p - ![1, 1]) :=
  (gs_shareDemand_one_one.sub_const _).isWeakGrossSubstitutes

/-- **Boundary check.** The definition quantifies over strictly positive prices only. Allowing a
zero price breaks the strict inequality for equal-share demand: at `(0, 1)` and `(0, 2)` the
demand for the free good `0` is `0` in Lean's division convention at both prices. -/
theorem shareDemand_boundary :
    ¬ ∀ p p' : Fin 2 → ℝ, (∀ l, 0 ≤ p l) → p ≤ p' → p ≠ p' → ∀ j, p' j = p j →
      shareDemand half ![1, 1] p j < shareDemand half ![1, 1] p' j := by
  intro h
  have := h ![0, 1] ![0, 2] (by intro l; fin_cases l <;> norm_num)
    (by intro l; fin_cases l <;> norm_num)
    (by intro he; have := congrFun he 1; norm_num at this) 0 rfl
  simp [shareDemand] at this

/-! ## Aggregation and the unique bisection limit -/

/-- Two equal-share consumers with endowments `(1, 2)` and `(2, 1)`. -/
noncomputable def shareEcon : ExchangeEquilibriumExistence.ExchangeEconomy (Fin 2) (Fin 2) where
  endowment := ![![1, 2], ![2, 1]]
  demand := fun i => shareDemand half (![![1, 2], ![2, 1]] i)

theorem shareEcon_gs : IsGrossSubstitutes shareEcon.excessDemand := by
  have hgs : ∀ i, IsGrossSubstitutes (shareEcon.demand i) := by
    intro i
    apply isGrossSubstitutes_shareDemand half_pos
    intro l
    fin_cases i <;> fin_cases l <;> norm_num
  exact shareEcon.isGrossSubstitutes_excessDemand (fun i => (hgs i).isWeakGrossSubstitutes) 0
    (hgs 0)

theorem shareEcon_excess {q : ℝ} (hq : 0 < q) :
    shareEcon.excessDemand (normalizedPrice q) 0 = 3 / (2 * q) - 3 / 2 := by
  simp only [ExchangeEquilibriumExistence.ExchangeEconomy.excessDemand, Finset.sum_apply,
    Fin.sum_univ_two, Pi.sub_apply,
    shareEcon, shareDemand, normalizedPrice_dotProduct, normalizedPrice_zero, half]
  simp
  field_simp
  ring

theorem shareEcon_budget {q : ℝ} (hq : 0 < q) (i : Fin 2) :
    normalizedPrice q ⬝ᵥ shareEcon.demand i (normalizedPrice q) =
      normalizedPrice q ⬝ᵥ shareEcon.endowment i :=
  dotProduct_shareDemand half_sum _ (normalizedPrice_pos hq)

/-- **Exercise.** Under gross substitutes the bracketed search on `[1/2, 2]` has a unique limit:
`1` is the only positive relative price clearing both markets, and every bisection run converges
to it with error at most `(3/2)/2^(n+1)`. -/
theorem shareEcon_bisection :
    shareEcon.excessDemand (normalizedPrice 1) = 0 ∧
      (∀ c, 0 < c → shareEcon.excessDemand (normalizedPrice c) = 0 → c = 1) ∧
      ∀ u v : ℕ → ℝ, MetaMathlibExt.IsBisectionSequence
          (fun q => -shareEcon.excessDemand (normalizedPrice q) 0) (1 / 2) 2 u v →
        Tendsto (fun n => (u n + v n) / 2) atTop (𝓝 1) ∧
          ∀ n, |(u n + v n) / 2 - 1| ≤ (2 - 1 / 2) / (2 : ℝ) ^ (n + 1) := by
  have hsub : ∀ q ∈ Set.Icc (1 / 2 : ℝ) 2, 0 < q := fun q hq =>
    lt_of_lt_of_le (by norm_num) hq.1
  have hcont : ContinuousOn (fun q => shareEcon.excessDemand (normalizedPrice q) 0)
      (Set.Icc (1 / 2) 2) := by
    have : ContinuousOn (fun q : ℝ => 3 / (2 * q) - 3 / 2) (Set.Icc (1 / 2) 2) :=
      (ContinuousOn.div continuousOn_const (by fun_prop) fun q hq => by
        have := hsub q hq
        positivity).sub continuousOn_const
    exact this.congr fun q hq => shareEcon_excess (hsub q hq)
  obtain ⟨c, -, hzero, huniq, hrun⟩ :=
    shareEcon.bisection_unique_of_isGrossSubstitutes shareEcon_gs (by norm_num) (by norm_num)
      hcont (by rw [shareEcon_excess (by norm_num)]; norm_num)
      (by rw [shareEcon_excess (by norm_num)]; norm_num)
      (fun q hq i => shareEcon_budget (hsub q hq) i)
  have h1 : shareEcon.excessDemand (normalizedPrice 1) = 0 :=
    shareEcon.excessDemand_eq_zero_of_excessDemand_zero (shareEcon_budget one_pos)
      (by rw [shareEcon_excess one_pos]; norm_num)
  obtain rfl := huniq 1 one_pos h1
  exact ⟨h1, huniq, hrun⟩

end MathlibExtTest.Economics.Exchange.GrossSubstitutes
