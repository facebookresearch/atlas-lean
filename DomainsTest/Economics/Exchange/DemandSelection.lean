/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Exchange.DemandSelection
public import Domains.Economics.Exchange.PriceNormalization
public import Domains.Economics.Exchange.WalrasLaw
public import Domains.Economics.Consumer.MarshallianDemand
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Fin

/-! Exercises for `Domains.Economics.Exchange.DemandSelection` and the foundational exchange
lessons it builds on, each kernel checked.

* Bundles and feasibility: no trade and a swap are feasible; at prices `(1, 2)` the swapped
  bundle is unaffordable for consumer `0`, so the swap is not an equilibrium allocation at
  `(1, 2)`, while at prices `(1, 1)` it is one; a nonnegative allocation can be infeasible.
* Budgets: the budget at prices `(2, 3)` and income `6` is nonempty, and with utility `y₀ + y₁`
  a demand exists there by compactness, `(3, 0)` being one; at prices `(1, 0)` the budget is
  unbounded in good `1` for every income `w ≥ 0`, and the utility `y₁` has no maximizer there for
  any income `w`.
* Tied demand: with utility `y₀ + y₁`, prices `(1, 1)` and income `1`, every split `(a, 1 - a)`
  with `0 ≤ a ≤ 1` is demanded. Scaling prices and income by `2` preserves demand; scaling
  prices alone does not.
* Walras' law without clearing, and slack expenditure under constant utility.
* A zero-price good in excess supply at a Walrasian equilibrium at prices `(1, 0)`, through the
  free-disposal bridge applied to a constant demand schedule that is optimal at `(1, 0)` (only
  that price is checked), and invariance under price scaling.
* Existence from a continuous Marshallian selection on the closed simplex (Leontief utilities):
  some normalized price gives a Walrasian equilibrium whose allocation is Pareto efficient; and
  the failure of the selection hypothesis for utility `y₁`, which has no demand at `(1, 0)`.
* First welfare theorem as a test: a feasible but inefficient allocation is not an equilibrium.
* Balanced transfers, and a zero-wealth quasi-equilibrium with a nonzero supporting price that is
  not an equilibrium with transfers.

Related base tests:
`MathlibExtTest.Economics.Exchange.WalrasLaw.WalrasLawExamples.overdemand_walras` (Walras'
law without clearing at `(1, 1)`),
`MathlibExtTest.Economics.Consumer.MarshallianDemand.BudgetExamples.no_demand_zero_price`
(no demand at `(0, 1)`), `MathlibExtTest.Economics.ExchangeEquilibriumExistence.E2_equil`,
`E2_no_clear` and `E3_no_equil` (boundary slack and discontinuity), and
`MathlibExtTest.Economics.FirstWelfare.exLin_isWalrasian`, `exLin_isPareto`,
`exSat_isWalrasian`, `exSat_notPareto` (first welfare theorem). The examples here are
independent of them. -/

namespace MathlibExtTest.Economics.Exchange.DemandSelection

open MathlibExt.Economics MathlibExt.Economics.ExchangeEconomy
open MathlibExt.Economics.ExchangeEquilibriumExistence (priceSimplex)
open MathlibExt.Economics.SecondWelfareTheorem (consumptionSet)

/-- Shifting every coordinate up by any positive amount strictly raises utility, so the utility
is locally nonsatiated on the nonnegative orthant. -/
theorem lns_of_shift {L : Type*} [Fintype L] {u : (L → ℝ) → ℝ}
    (hu : ∀ x : L → ℝ, ∀ c : ℝ, 0 < c → u x < u (fun l => x l + c)) :
    Consumer.LocallyNonsatiated u {z | 0 ≤ z} := by
  intro x hx ε hε
  refine ⟨fun l => x l + ε / 2, ?_, ?_, hu x (ε / 2) (by linarith)⟩
  · intro l
    show 0 ≤ x l + ε / 2
    have hxl : 0 ≤ x l := hx l
    linarith
  · rw [dist_pi_lt_iff hε]
    intro l
    show dist (x l + ε / 2) (x l) < ε
    rw [Real.dist_eq, show x l + ε / 2 - x l = ε / 2 by ring, abs_of_pos (by linarith)]
    linarith

theorem dot_fin_two (p y : Fin 2 → ℝ) : p ⬝ᵥ y = p 0 * y 0 + p 1 * y 1 := by
  simp [dotProduct, Fin.sum_univ_two]

/-! ### Bundles, endowments and trade -/

/-- Consumer `0` owns good `0`, consumer `1` owns good `1`. -/
def endow2 : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]

theorem endow2_nonneg (i l : Fin 2) : 0 ≤ endow2 i l := by
  fin_cases i <;> fin_cases l <;> simp [endow2]

/-- Two consumers with linear utility. -/
def swapEcon : ExchangeEconomy (Fin 2) (Fin 2) where
  endowment := endow2
  utility := fun _ y => y 0 + y 1

/-- The consumers swap their endowments. -/
def swapAlloc : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![1, 0]]

theorem noTrade_isFeasible : swapEcon.IsFeasible endow2 :=
  ⟨fun i => Pi.le_def.mpr (endow2_nonneg i), le_rfl⟩

theorem swap_isFeasible : swapEcon.IsFeasible swapAlloc := by
  refine ⟨fun i => Pi.le_def.mpr fun l => ?_, Pi.le_def.mpr fun l => ?_⟩
  · fin_cases i <;> fin_cases l <;> simp [swapAlloc]
  · fin_cases l <;> simp [swapAlloc, swapEcon, endow2, Fin.sum_univ_two]

/-- At prices `(1, 2)` consumer `0`'s endowment is worth `1` but the swapped bundle costs `2`. -/
theorem swap_unaffordable :
    (![1, 2] : Fin 2 → ℝ) ⬝ᵥ endow2 0 < ![1, 2] ⬝ᵥ swapAlloc 0 := by
  rw [dot_fin_two, dot_fin_two]
  norm_num [endow2, swapAlloc]

/-- A feasible allocation need not be a Walrasian allocation at a given price: at `(1, 2)` the
swap is unaffordable for consumer `0`, so it is not an equilibrium allocation at `(1, 2)`. -/
theorem swap_not_isWalrasian : ¬ swapEcon.IsWalrasianEquilibrium ![1, 2] swapAlloc := by
  intro h
  have hcost : (![1, 2] : Fin 2 → ℝ) ⬝ᵥ swapAlloc 0 ≤ ![1, 2] ⬝ᵥ endow2 0 :=
    (h.2.2.2.2 0).1.2
  exact absurd hcost (not_le.mpr swap_unaffordable)

/-- At prices `(1, 1)` each swapped bundle costs `1`, the owner's endowment value, and maximizes
`y₀ + y₁` on that budget: the swap is a Walrasian allocation at `(1, 1)`. -/
theorem swap_isWalrasian_11 : swapEcon.IsWalrasianEquilibrium ![1, 1] swapAlloc := by
  refine ⟨Pi.le_def.mpr fun l => ?_, fun h => ?_, swap_isFeasible, fun l _ => ?_,
    fun i => ⟨⟨swap_isFeasible.1 i, ?_⟩, fun y hy => ?_⟩⟩
  · fin_cases l <;> simp
  · have h0 := congrFun h 0
    simp at h0
  · fin_cases l <;> simp [swapAlloc, swapEcon, endow2, Fin.sum_univ_two]
  · rw [dot_fin_two, dot_fin_two]
    fin_cases i <;> simp [swapAlloc, swapEcon, endow2]
  · have hc : (![1, 1] : Fin 2 → ℝ) ⬝ᵥ y ≤ ![1, 1] ⬝ᵥ swapEcon.endowment i := hy.2
    rw [dot_fin_two, dot_fin_two] at hc
    show y 0 + y 1 ≤ swapAlloc i 0 + swapAlloc i 1
    fin_cases i <;> simp [swapAlloc, swapEcon, endow2] at hc ⊢ <;> linarith

/-- A nonnegative allocation is not enough: both consumers taking `(1, 1)` exceeds the
endowment. -/
theorem nonneg_not_isFeasible :
    (∀ i, 0 ≤ (fun _ => ![1, 1] : Fin 2 → Fin 2 → ℝ) i) ∧
      ¬ swapEcon.IsFeasible (fun _ => ![1, 1]) := by
  refine ⟨fun i => Pi.le_def.mpr fun l => ?_, fun h => ?_⟩
  · fin_cases l <;> simp
  · have h0 := h.2 0
    norm_num [swapEcon, endow2, Fin.sum_univ_two] at h0

/-! ### Budgets at interior and boundary prices -/

theorem budget_23_6_iff (x : Fin 2 → ℝ) :
    x ∈ Consumer.budgetSet (consumptionSet (Fin 2)) ![2, 3] 6 ↔
      0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 2 * x 0 + 3 * x 1 ≤ 6 := by
  have hdot : (![2, 3] : Fin 2 → ℝ) ⬝ᵥ x = 2 * x 0 + 3 * x 1 := by
    rw [dot_fin_two]
    simp
  constructor
  · rintro ⟨hx, hc⟩
    have h0 : 0 ≤ x 0 := hx 0
    have h1 : 0 ≤ x 1 := hx 1
    exact ⟨h0, h1, hdot ▸ hc⟩
  · rintro ⟨h0, h1, hc⟩
    exact ⟨Fin.forall_fin_two.mpr ⟨h0, h1⟩, hdot ▸ hc⟩

theorem budget_23_6_vertices :
    ![3, 0] ∈ Consumer.budgetSet (consumptionSet (Fin 2)) ![2, 3] 6 ∧
      ![0, 2] ∈ Consumer.budgetSet (consumptionSet (Fin 2)) ![2, 3] 6 ∧
      ![3, 1] ∉ Consumer.budgetSet (consumptionSet (Fin 2)) ![2, 3] 6 := by
  simp only [budget_23_6_iff]
  norm_num

/-- At prices `(2, 3)` and income `6` the budget is nonempty (it contains `(3, 0)`), prices are
strictly positive and `y₀ + y₁` is continuous, so a demand exists by compactness. -/
theorem exists_demand_23_6 :
    ∃ x, Consumer.IsMarshallianDemand (fun y : Fin 2 → ℝ => y 0 + y 1)
      (consumptionSet (Fin 2)) ![2, 3] 6 x :=
  Consumer.exists_isMarshallianDemand (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩)
    ⟨![3, 0], budget_23_6_vertices.1⟩
    ((continuous_apply 0).add (continuous_apply 1)).continuousOn

/-- At prices `(2, 3)` and income `6`, `(3, 0)` is a demand for utility `y₀ + y₁`. -/
theorem demand_23_6 :
    Consumer.IsMarshallianDemand (fun y : Fin 2 → ℝ => y 0 + y 1)
      (consumptionSet (Fin 2)) ![2, 3] 6 ![3, 0] := by
  refine ⟨budget_23_6_vertices.1, fun y hy => ?_⟩
  obtain ⟨_, h1, hc⟩ := (budget_23_6_iff y).mp hy
  show y 0 + y 1 ≤ (![3, 0] : Fin 2 → ℝ) 0 + (![3, 0] : Fin 2 → ℝ) 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

/-- At prices `(1, 0)` and any income `w ≥ 0`, good `1` is free: the budget is unbounded in
good `1`. -/
theorem budget_10_unbounded {w : ℝ} (hw : 0 ≤ w) (M : ℝ) :
    ∃ x ∈ Consumer.budgetSet (consumptionSet (Fin 2)) ![1, 0] w, M < x 1 := by
  refine ⟨![0, |M| + 1], ⟨Fin.forall_fin_two.mpr ⟨by simp, ?_⟩, ?_⟩, ?_⟩
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    positivity
  · rw [dot_fin_two]
    simpa using hw
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    linarith [le_abs_self M]

/-- At prices `(1, 0)` and any income `w`, the utility `y₁` has no maximizer on the budget. -/
theorem no_demand_10 (w : ℝ) :
    ¬ ∃ x, Consumer.IsMarshallianDemand (fun y : Fin 2 → ℝ => y 1)
      (consumptionSet (Fin 2)) ![1, 0] w x := by
  rintro ⟨x, ⟨hx, hc⟩, hmax⟩
  have h0 : 0 ≤ x 0 := hx 0
  have h1 : 0 ≤ x 1 := hx 1
  have hy : ![x 0, x 1 + 1] ∈ Consumer.budgetSet (consumptionSet (Fin 2)) ![1, 0] w := by
    refine ⟨Fin.forall_fin_two.mpr ⟨by simpa using h0, ?_⟩, ?_⟩
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      linarith
    · rw [dot_fin_two] at hc ⊢
      simpa using hc
  have hle : (![x 0, x 1 + 1] : Fin 2 → ℝ) 1 ≤ x 1 := hmax _ hy
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hle
  linarith

/-! ### Tied demand and homogeneity -/

def linU (y : Fin 2 → ℝ) : ℝ := y 0 + y 1

/-- With utility `y₀ + y₁`, prices `(1, 1)` and income `1`, every split `(a, 1 - a)` with
`0 ≤ a ≤ 1` is demanded. -/
theorem tied_isMarshallianDemand {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    _root_.Economics.Consumer.IsMarshallianDemand linU {z | 0 ≤ z} ![1, 1] 1 ![a, 1 - a] := by
  refine ⟨⟨Pi.le_def.mpr fun l => ?_, ?_⟩, fun y hy => ?_⟩
  · fin_cases l <;> simp <;> linarith
  · rw [dot_fin_two]
    simp
  · have hc : (![1, 1] : Fin 2 → ℝ) ⬝ᵥ y ≤ 1 := hy.2
    rw [dot_fin_two] at hc
    simp only [linU, Matrix.cons_val_zero, Matrix.cons_val_one] at hc ⊢
    linarith

/-- Demand is a correspondence: two distinct bundles are both demanded. -/
theorem tied_two_demands :
    _root_.Economics.Consumer.IsMarshallianDemand linU {z | 0 ≤ z} ![1, 1] 1 ![1, 0] ∧
      _root_.Economics.Consumer.IsMarshallianDemand linU {z | 0 ≤ z} ![1, 1] 1 ![0, 1] ∧
      (![1, 0] : Fin 2 → ℝ) ≠ ![0, 1] := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · simpa using tied_isMarshallianDemand (a := 1) (by norm_num) le_rfl
  · simpa using tied_isMarshallianDemand (a := 0) le_rfl (by norm_num)
  · have h0 := congrFun h 0
    simp at h0

/-- Scaling prices and income by `2` preserves the tied demand. -/
theorem tied_scaled :
    _root_.Economics.Consumer.IsMarshallianDemand linU {z | 0 ≤ z}
      ((2 : ℝ) • ![1, 1]) (2 * 1) ![1, 0] :=
  (_root_.Economics.Consumer.isMarshallianDemand_smul_iff linU {z | 0 ≤ z}
    (by norm_num : (0 : ℝ) < 2) ![1, 1] 1 ![1, 0]).mpr tied_two_demands.1

/-- Negative control: scaling prices by `2` with income fixed at `1` makes `(1, 0)`
unaffordable. -/
theorem tied_fixedWealth_not_demand :
    ¬ _root_.Economics.Consumer.IsMarshallianDemand linU {z | 0 ≤ z}
      ((2 : ℝ) • ![1, 1]) 1 ![1, 0] := by
  rintro ⟨⟨_, hc⟩, _⟩
  rw [dot_fin_two] at hc
  norm_num at hc

/-! ### Accounting and Walras' law -/

/-- A demand-form economy whose demands exhaust budgets at prices `(1, 2)`. -/
noncomputable def walrasEcon : ExchangeEquilibriumExistence.ExchangeEconomy (Fin 2) (Fin 2) where
  endowment := endow2
  demand := ![fun _ => ![0, 1 / 2], fun _ => ![2, 0]]

theorem walras_budget (i : Fin 2) :
    (![1, 2] : Fin 2 → ℝ) ⬝ᵥ walrasEcon.demand i ![1, 2] =
      ![1, 2] ⬝ᵥ walrasEcon.endowment i := by
  rw [dot_fin_two, dot_fin_two]
  fin_cases i <;> norm_num [walrasEcon, endow2]

theorem walras_excessDemand : walrasEcon.excessDemand ![1, 2] = ![1, -1 / 2] := by
  funext l
  fin_cases l <;>
    norm_num [walrasEcon, endow2,
      ExchangeEquilibriumExistence.ExchangeEconomy.excessDemand, Fin.sum_univ_two]

/-- Walras' law: the value of excess demand is zero. -/
theorem walras_value_zero :
    (![1, 2] : Fin 2 → ℝ) ⬝ᵥ walrasEcon.excessDemand ![1, 2] = 0 :=
  ExchangeEquilibriumExistence.ExchangeEconomy.dotProduct_excessDemand_eq_zero walrasEcon
    walras_budget

/-- ... although neither market clears. -/
theorem walras_not_clearing : walrasEcon.excessDemand ![1, 2] ≠ 0 := by
  rw [walras_excessDemand]
  intro h
  have h0 := congrFun h 0
  norm_num at h0

/-- With constant utility, spending nothing is a Marshallian demand: expenditure is slack. -/
theorem constU_slack :
    _root_.Economics.Consumer.IsMarshallianDemand (fun _ : Fin 2 → ℝ => (0 : ℝ)) {z | 0 ≤ z}
      ![1, 1] 2 0 ∧ (![1, 1] : Fin 2 → ℝ) ⬝ᵥ (0 : Fin 2 → ℝ) < 2 := by
  refine ⟨⟨⟨by simp, ?_⟩, fun _ _ => le_rfl⟩, ?_⟩ <;> simp

theorem constU_not_lns :
    ¬ Consumer.LocallyNonsatiated (fun _ : Fin 2 → ℝ => (0 : ℝ)) {z | 0 ≤ z} := by
  intro h
  obtain ⟨_, _, _, hlt⟩ := h 0 (by simp) 1 one_pos
  exact lt_irrefl _ hlt

/-! ### Clearing, free goods and normalization -/

/-- One consumer who values only good `0` and owns one unit of each good. -/
def zeroPriceEcon : ExchangeEconomy (Fin 1) (Fin 2) where
  endowment := fun _ => ![1, 1]
  utility := fun _ y => y 0

theorem zeroPrice_demand (i : Fin 1) :
    _root_.Economics.Consumer.IsMarshallianDemand (zeroPriceEcon.utility i) {z | 0 ≤ z}
      ![1, 0] (![1, 0] ⬝ᵥ zeroPriceEcon.endowment i) ![1, 0] := by
  have he : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ zeroPriceEcon.endowment i = 1 := by
    rw [dot_fin_two]
    simp [zeroPriceEcon]
  rw [he]
  refine ⟨⟨Pi.le_def.mpr fun l => ?_, ?_⟩, fun y hy => ?_⟩
  · fin_cases l <;> simp
  · rw [dot_fin_two]
    simp
  · have hc : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ y ≤ 1 := hy.2
    rw [dot_fin_two] at hc
    simp only [zeroPriceEcon, Matrix.cons_val_zero]
    simpa using hc

/-- The demand form of the constant demand schedule `(1, 0)` (a Marshallian demand at prices
`(1, 0)`, by `zeroPrice_demand`; other prices are not checked) has a free-disposal equilibrium at
`(1, 0)` with good `1` in excess supply. -/
theorem zeroPrice_isFreeDisposal :
    (zeroPriceEcon.toDemandForm fun _ _ => ![1, 0]).IsFreeDisposalEquilibrium ![1, 0] := by
  have hz : (zeroPriceEcon.toDemandForm fun _ _ => ![1, 0]).excessDemand ![1, 0] = ![0, -1] := by
    rw [excessDemand_toDemandForm]
    funext l
    fin_cases l <;> norm_num [zeroPriceEcon]
  refine ⟨⟨Fin.forall_fin_two.mpr ⟨by simp, by simp⟩, by simp [Fin.sum_univ_two]⟩,
    fun l => ?_, fun l hl => ?_⟩
  · rw [hz]
    fin_cases l <;> simp
  · rw [hz] at hl
    fin_cases l
    · simp at hl
    · simp

/-- The bridge, using optimality of the schedule at `(1, 0)` only, turns that free-disposal
equilibrium into a Walrasian equilibrium at `(1, 0)`. -/
theorem zeroPrice_isWalrasian :
    zeroPriceEcon.IsWalrasianEquilibrium ![1, 0] (fun _ => ![1, 0]) :=
  isWalrasianEquilibrium_of_isFreeDisposalEquilibrium zeroPriceEcon (fun _ _ => ![1, 0])
    zeroPrice_demand zeroPrice_isFreeDisposal

/-- Value zero does not force exact clearing: the free good is in excess supply. -/
theorem zeroPrice_not_clearing :
    (![1, 0] : Fin 2 → ℝ) ⬝ᵥ (∑ i, (fun _ : Fin 1 => (![1, 0] : Fin 2 → ℝ)) i -
        ∑ i, zeroPriceEcon.endowment i) = 0 ∧
      ∑ i, (fun _ : Fin 1 => (![1, 0] : Fin 2 → ℝ)) i ≠ ∑ i, zeroPriceEcon.endowment i := by
  refine ⟨?_, fun h => ?_⟩
  · rw [dot_fin_two]
    simp [zeroPriceEcon]
  · have h1 := congrFun h 1
    simp [zeroPriceEcon] at h1

/-- The equilibrium allocation is unchanged when prices are scaled by `3`. -/
theorem zeroPrice_isWalrasian_smul :
    zeroPriceEcon.IsWalrasianEquilibrium ((3 : ℝ) • ![1, 0]) (fun _ => ![1, 0]) :=
  (isWalrasianEquilibrium_smul_iff zeroPriceEcon (by norm_num) _ _).mpr zeroPrice_isWalrasian

/-! ### Existence from a continuous Marshallian selection -/

/-- Leontief utility `min y₀ y₁`. -/
def leonU (y : Fin 2 → ℝ) : ℝ := min (y 0) (y 1)

def leonEcon : ExchangeEconomy (Fin 2) (Fin 2) where
  endowment := endow2
  utility := fun _ => leonU

/-- On the price simplex, consumer `i` selects `(w, w)` with `w = p ⬝ᵥ endow2 i`. -/
def leonSel : Fin 2 → (Fin 2 → ℝ) → Fin 2 → ℝ := fun i p _ => p ⬝ᵥ endow2 i

theorem leon_lns (i : Fin 2) :
    Consumer.LocallyNonsatiated (leonEcon.utility i) {z | 0 ≤ z} :=
  lns_of_shift fun x c hc => by
    show min (x 0) (x 1) < min (x 0 + c) (x 1 + c)
    rw [min_add_add_right]
    linarith

theorem leonSel_isMarshallianDemand (i : Fin 2) (p : Fin 2 → ℝ) (hp : p ∈ priceSimplex (Fin 2)) :
    _root_.Economics.Consumer.IsMarshallianDemand (leonEcon.utility i) {z | 0 ≤ z} p
      (p ⬝ᵥ leonEcon.endowment i) (leonSel i p) := by
  obtain ⟨hp0, hp1⟩ := hp
  have hsum : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using hp1
  set w := p ⬝ᵥ endow2 i with hw
  have hw0 : 0 ≤ w := Finset.sum_nonneg fun l _ => mul_nonneg (hp0 l) (endow2_nonneg i l)
  have hcost : p ⬝ᵥ leonSel i p = w := by
    show p ⬝ᵥ (fun _ => w) = w
    rw [dot_fin_two]
    linear_combination w * hsum
  show _root_.Economics.Consumer.IsMarshallianDemand leonU {z | 0 ≤ z} p w (leonSel i p)
  refine ⟨⟨Pi.le_def.mpr fun _ => hw0, hcost.le⟩, fun y hy => ?_⟩
  have hy0 : 0 ≤ y := hy.1
  have hc : p ⬝ᵥ y ≤ w := hy.2
  rw [dot_fin_two] at hc
  show min (y 0) (y 1) ≤ min w w
  rw [min_self]
  have h0 : p 0 * min (y 0) (y 1) ≤ p 0 * y 0 :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) (hp0 0)
  have h1 : p 1 * min (y 0) (y 1) ≤ p 1 * y 1 :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) (hp0 1)
  nlinarith

theorem leonSel_continuousOn (i : Fin 2) : ContinuousOn (leonSel i) (priceSimplex (Fin 2)) := by
  apply Continuous.continuousOn
  apply continuous_pi
  intro _
  simp only [leonSel, dotProduct]
  exact continuous_finsetSum _ fun l _ => (continuous_apply l).mul continuous_const

/-- **Existence through the bridge.** The Leontief economy has a Walrasian equilibrium at
normalized prices with the selected demands as the allocation. -/
theorem leon_exists :
    ∃ p ∈ priceSimplex (Fin 2), leonEcon.IsWalrasianEquilibrium p (fun i => leonSel i p) :=
  exists_isWalrasianEquilibrium_of_isMarshallianSelection leonEcon leonSel leon_lns
    leonSel_isMarshallianDemand leonSel_continuousOn

/-- Some normalized price gives a Walrasian equilibrium of the Leontief economy whose allocation
of selected demands is Pareto efficient. -/
theorem leon_exists_isParetoEfficient :
    ∃ p ∈ priceSimplex (Fin 2), leonEcon.IsWalrasianEquilibrium p (fun i => leonSel i p) ∧
      leonEcon.IsParetoEfficient (fun i => leonSel i p) :=
  exists_isWalrasianEquilibrium_isParetoEfficient_of_isMarshallianSelection leonEcon leonSel
    leon_lns leonSel_isMarshallianDemand leonSel_continuousOn

/-- The closed-simplex selection hypothesis fails for the utility `y₁`: at the vertex `(1, 0)` it
has no demand, whatever the endowment. -/
theorem no_selection_at_vertex (e : Fin 2 → ℝ) :
    ¬ ∃ d : (Fin 2 → ℝ) → Fin 2 → ℝ, ∀ p ∈ priceSimplex (Fin 2),
      _root_.Economics.Consumer.IsMarshallianDemand (fun y : Fin 2 → ℝ => y 1) {z | 0 ≤ z} p
        (p ⬝ᵥ e) (d p) := by
  rintro ⟨d, hd⟩
  have hp : (![1, 0] : Fin 2 → ℝ) ∈ priceSimplex (Fin 2) :=
    ⟨Fin.forall_fin_two.mpr ⟨by simp, by simp⟩, by simp [Fin.sum_univ_two]⟩
  exact no_demand_10 _ ⟨d ![1, 0], isMarshallianDemand_orthant_iff.mp (hd _ hp)⟩

/-! ### First welfare theorem -/

/-- Each consumer values only the good the other owns. -/
def crossEcon : ExchangeEconomy (Fin 2) (Fin 2) where
  endowment := endow2
  utility := ![fun y => y 1, fun y => y 0]

theorem cross_lns (i : Fin 2) :
    Consumer.LocallyNonsatiated (crossEcon.utility i) {z | 0 ≤ z} := by
  fin_cases i
  · exact lns_of_shift fun x c hc => by
      show x 1 < x 1 + c
      linarith
  · exact lns_of_shift fun x c hc => by
      show x 0 < x 0 + c
      linarith

/-- No trade is feasible but not Pareto efficient: swapping makes both better off. -/
theorem cross_noTrade_not_isParetoEfficient : ¬ crossEcon.IsParetoEfficient endow2 := by
  rintro ⟨-, h⟩
  refine h ⟨swapAlloc, swap_isFeasible, fun i => ?_, 0, ?_⟩
  · fin_cases i <;> simp [crossEcon, endow2, swapAlloc]
  · simp [crossEcon, endow2, swapAlloc]

/-- Hence, by the first welfare theorem, no trade is not a Walrasian allocation at any price. -/
theorem cross_noTrade_not_isWalrasian (p : Fin 2 → ℝ) :
    ¬ crossEcon.IsWalrasianEquilibrium p endow2 := fun h =>
  cross_noTrade_not_isParetoEfficient
    (isParetoEfficient_of_isWalrasianEquilibrium crossEcon cross_lns h)

/-! ### Transfers and quasi-equilibrium -/

/-- Transfers `p ⬝ᵥ (x i - e i)` of an allocation that uses exactly the aggregate endowment are
balanced. -/
theorem transfers_balanced {I L : Type*} [Fintype I] [Fintype L] (p : L → ℝ)
    (e x : I → L → ℝ) (h : ∑ i, x i = ∑ i, e i) : ∑ i, p ⬝ᵥ (x i - e i) = 0 := by
  rw [← dotProduct_sum, Finset.sum_sub_distrib, h, sub_self, dotProduct_zero]

noncomputable def transferAlloc : Fin 2 → Fin 2 → ℝ := ![![1 / 2, 1], ![1 / 2, 0]]

theorem transfers_concrete :
    (![1, 1] : Fin 2 → ℝ) ⬝ᵥ (transferAlloc 0 - endow2 0) = 1 / 2 ∧
      (![1, 1] : Fin 2 → ℝ) ⬝ᵥ (transferAlloc 1 - endow2 1) = -1 / 2 ∧
      ∑ i, (![1, 1] : Fin 2 → ℝ) ⬝ᵥ (transferAlloc i - endow2 i) = 0 := by
  refine ⟨?_, ?_, transfers_balanced _ _ _ ?_⟩
  · rw [dot_fin_two]
    norm_num [transferAlloc, endow2]
  · rw [dot_fin_two]
    norm_num [transferAlloc, endow2]
  · funext l
    fin_cases l <;> norm_num [transferAlloc, endow2, Fin.sum_univ_two]

open MathlibExt.Economics.SecondWelfareTheorem in
/-- One consumer valuing good `1`, zero aggregate endowment, price `(1, 0)`, allocation zero. -/
def qU : Fin 1 → (Fin 2 → ℝ) → ℝ := fun _ z => z 1

open MathlibExt.Economics.SecondWelfareTheorem in
theorem value_10 (z : Fin 2 → ℝ) : value ![1, 0] z = z 0 := by
  simp [value, Fin.sum_univ_two]

open MathlibExt.Economics.SecondWelfareTheorem in
/-- The nonzero price `(1, 0)` quasi-supports the zero allocation at zero wealth. -/
theorem zeroWealth_isQuasi :
    IsQuasiEquilibriumWithTransfers qU 0 ![1, 0] (fun _ => 0) := by
  refine ⟨fun h => ?_, ⟨fun _ _ => le_rfl, by simp⟩, fun i z hz _ => ?_⟩
  · have h0 := congrFun h 0
    simp at h0
  · rw [value_10, value_10]
    exact hz 0

open MathlibExt.Economics.SecondWelfareTheorem in
/-- The zero allocation is Pareto optimal: it is the only feasible allocation. -/
theorem zeroWealth_isParetoOptimal : IsParetoOptimal qU 0 (fun _ : Fin 1 => 0) := by
  refine ⟨⟨fun _ _ => le_rfl, by simp⟩, ?_⟩
  rintro ⟨y, ⟨hy0, hysum⟩, -, i, hlt⟩
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  have hy : y 0 = 0 := by simpa using hysum
  simp [qU, hy] at hlt

open MathlibExt.Economics.SecondWelfareTheorem in
/-- It is not an equilibrium with transfers: the zero-cost bundle `(0, 1)` is preferred. -/
theorem zeroWealth_not_isEquilibrium :
    ¬ IsEquilibriumWithTransfers qU 0 ![1, 0] (fun _ => 0) := by
  rintro ⟨-, -, hopt⟩
  have h := hopt 0 ![0, 1] (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩)
    (by rw [value_10, value_10]; simp)
  norm_num [qU] at h

open MathlibExt.Economics.SecondWelfareTheorem in
/-- The cheaper-point hypothesis of `isEquilibriumWithTransfers_of_cheaper` fails: no
nonnegative bundle costs less than zero. -/
theorem zeroWealth_no_cheaper :
    ¬ ∃ z ∈ consumptionSet (Fin 2), value ![1, 0] z < value ![1, 0] ((fun _ : Fin 1 => 0) 0) := by
  rintro ⟨z, hz, hlt⟩
  rw [value_10, value_10] at hlt
  have := hz 0
  simp at hlt
  linarith

#print axioms isWalrasianEquilibrium_of_isFreeDisposalEquilibrium
#print axioms exists_isWalrasianEquilibrium_of_isMarshallianSelection
#print axioms exists_pos_isWalrasianEquilibrium_of_isMarshallianSelection
#print axioms exists_isWalrasianEquilibrium_isParetoEfficient_of_isMarshallianSelection
#print axioms leon_exists_isParetoEfficient

end MathlibExtTest.Economics.Exchange.DemandSelection
