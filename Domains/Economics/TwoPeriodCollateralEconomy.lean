/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public noncomputable section

namespace WantedExt.Economics.TwoPeriodCollateralEconomyWanted

structure DebtEconomyData (H S : Type*) where
  dividend : S → ℝ
  utility : H → ℝ → ℝ
  discount : H → ℝ
  probability : H → S → ℝ
  endowment : H → Option S → ℝ
  initialAsset : H → ℝ
  contracts : Set ℝ

structure EconomyConditions {H S : Type*} [Fintype H] [Fintype S]
    (E : DebtEconomyData H S) : Prop where
  dividend_nonneg : ∀ s, 0 ≤ E.dividend s
  utility_differentiable : ∀ h, DifferentiableOn ℝ (E.utility h) (Set.Ici 0)
  utility_concave : ∀ h, ConcaveOn ℝ (Set.Ici 0) (E.utility h)
  utility_strictly_increasing : ∀ h, StrictMonoOn (E.utility h) (Set.Ici 0)
  probability_nonneg : ∀ h s, 0 ≤ E.probability h s
  probability_sum : ∀ h, ∑ s, E.probability h s = 1
  endowment_nonneg : ∀ h t, 0 ≤ E.endowment h t
  initialAsset_nonneg : ∀ h, 0 ≤ E.initialAsset h
  root_aggregate_pos : 0 < ∑ h, E.endowment h none
  terminal_aggregate_pos : ∀ s,
    0 < ∑ h, (E.endowment h (some s) + E.dividend s * E.initialAsset h)
  contract_pos : ∀ j ∈ E.contracts, 0 < j

structure DebtPlan (S : Type*) (J : Set ℝ) where
  consumption : Option S → ℝ
  asset : ℝ
  position : J → ℝ

def expectedUtility {H S : Type*} [Fintype S] (E : DebtEconomyData H S)
    (h : H) (c : Option S → ℝ) : ℝ :=
  E.utility h (c none) + E.discount h *
    ∑ s, E.probability h s * E.utility h (c (some s))

def debtDelivery {S : Type*} (d : S → ℝ) (j : ℝ) (s : S) : ℝ :=
  min j (d s)

def loanToValue {J : Set ℝ} (p : {p : ℝ // 0 < p}) (π : J → ℝ) (j : J) : ℝ :=
  π j / p.val

def budgetSet {H S : Type*} (E : DebtEconomyData H S) (h : H)
    (p : ℝ) (π : E.contracts → ℝ) : Set (DebtPlan S E.contracts) :=
  {a | (∀ t, 0 ≤ a.consumption t) ∧ 0 ≤ a.asset ∧
    Summable (fun j => a.position j * π j) ∧
    (∀ s, Summable (fun j => a.position j * debtDelivery E.dividend j.val s)) ∧
    Summable (fun j => max 0 (a.position j)) ∧
    a.consumption none - E.endowment h none +
      p * (a.asset - E.initialAsset h) ≤ ∑' j, a.position j * π j ∧
    (∀ s, a.consumption (some s) - E.endowment h (some s) ≤
      a.asset * E.dividend s - ∑' j, a.position j * debtDelivery E.dividend j.val s) ∧
    (∑' j, max 0 (a.position j)) ≤ a.asset}

def isCollateralEquilibrium {H S : Type*} [Fintype H] [Fintype S]
    (E : DebtEconomyData H S) (p : ℝ) (π : E.contracts → ℝ)
    (a : H → DebtPlan S E.contracts) : Prop :=
  0 ≤ p ∧ (∀ j, 0 ≤ π j) ∧
    (∀ h, a h ∈ budgetSet E h p π) ∧
    (∑ h, ((a h).consumption none - E.endowment h none)) = 0 ∧
    (∀ s, (∑ h, ((a h).consumption (some s) - E.endowment h (some s))) =
      ∑ h, (a h).asset * E.dividend s) ∧
    (∑ h, ((a h).asset - E.initialAsset h)) = 0 ∧
    (∀ j, (∑ h, (a h).position j) = 0) ∧
    ∀ h, ∀ b ∈ budgetSet E h p π,
      expectedUtility E h b.consumption ≤ expectedUtility E h (a h).consumption

def IsBinomial (S : Type*) : Prop := Nonempty (S ≃ Bool)

def IsDownUpLabelling {S : Type*} (d : S → ℝ) (b : S ≃ Bool) : Prop :=
  d (b.symm false) ≤ d (b.symm true)

def IsNondegenerateBinomial {S : Type*} (d : S → ℝ) (b : S ≃ Bool) : Prop :=
  0 < d (b.symm false) ∧ d (b.symm false) < d (b.symm true)

def maxMinDebt {S : Type*} (d : S → ℝ) (b : S ≃ Bool) : ℝ :=
  min (d (b.symm true)) (d (b.symm false))

def NeverDefaults {S : Type*} (d : S → ℝ) (j : ℝ) : Prop :=
  ∀ s, debtDelivery d j s = j

theorem neverDefaults_iff_le_maxMinDebt {S : Type*} (d : S → ℝ) (b : S ≃ Bool)
    (j : ℝ) : NeverDefaults d j ↔ j ≤ maxMinDebt d b := by
  constructor
  · intro h
    exact le_min ((min_eq_left_iff).mp (h (b.symm true)))
      ((min_eq_left_iff).mp (h (b.symm false)))
  · intro h s
    have h' : ∀ t : Bool, j ≤ d (b.symm t) := by
      intro t
      cases t with
      | false => exact (le_min_iff.mp h).2
      | true => exact (le_min_iff.mp h).1
    exact min_eq_left (by simpa only [Equiv.symm_apply_apply] using h' (b s))

theorem maxMinDebt_eq_down {S : Type*} (d : S → ℝ) (b : S ≃ Bool)
    (h : IsDownUpLabelling d b) : maxMinDebt d b = d (b.symm false) :=
  min_eq_right h

/-- **Collateral equilibrium in a two-period economy with nonrecourse debt.**
For finite sets of investors and terminal states, this defines the equilibrium predicate
on an asset price, a price for each available debt contract, and a plan for each investor.
There is one consumption good and one financial asset, which gives no direct utility.
Dividends, goods endowments and initial asset holdings are nonnegative. Aggregate goods
endowment at the root is positive, as are aggregate resources including dividends at each
terminal state. Each available contract promises a positive amount in every terminal state.
Each investor has nonnegative subjective probabilities summing to one, a real discount
factor and a utility differentiable, concave and strictly increasing on nonnegative
consumption. Expected utility is root utility plus discounted expected terminal utility.

Asset and contract prices are nonnegative, as are asset holdings and consumption at each node.
A positive contract position is a sale; a negative position is a purchase. Each unit sold
requires one unit of the asset and delivers the smaller of its promise and the state dividend.
Root consumption net of endowment plus the cost of net asset purchases cannot exceed net
receipts from contract sales. At each terminal state, consumption net of endowment cannot
exceed asset dividends less net contract deliveries. For an infinite menu the families of
signed sale proceeds, signed deliveries in each state, and positive positions must be summable.

The predicate holds exactly when each investor chooses a feasible plan maximizing expected
utility, root consumption equals aggregate root endowment, and terminal consumption in each
state equals aggregate endowment plus asset dividends there (consumption is aggregated over
investors in both cases). Total asset holdings equal initial supply and net positions sum to
zero for every contract. This defines equilibrium; it does not assert that one exists.

Source: A. Fostel and J. Geanakoplos, "Leverage and default in binomial economies:
a complete characterization", Econometrica 83(6) (2015), 2191–2229,
https://doi.org/10.3982/ECTA11618, Sections 3.1–3.2 (including Section 3.2.1, footnote 13). -/
def two_period_collateral_economy {H S : Type*} [Fintype H] [Fintype S]
    (E : {E : DebtEconomyData H S // EconomyConditions E}) :
    {C : ℝ → (E.val.contracts → ℝ) → (H → DebtPlan S E.val.contracts) → Prop //
      ∀ p π a, C p π a ↔ isCollateralEquilibrium E.val p π a} :=
  ⟨isCollateralEquilibrium E.val, fun _ _ _ => Iff.rfl⟩

end WantedExt.Economics.TwoPeriodCollateralEconomyWanted
