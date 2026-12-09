/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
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

/-- **Two-period collateral economy with debt contracts.** For finite investors `H` and
terminal states `S`, and an economy `E` satisfying `EconomyConditions`, the defined object is
the collateral-equilibrium predicate `C` specified by
`∀ p π a, C p π a ↔ isCollateralEquilibrium E.val p π a`.
The subtype specifies this predicate for the given economy.

The conditions on `E` require nonnegative dividends, endowments and initial asset holdings,
positive aggregate root endowment and terminal resources including initial-asset dividends,
positive contract promises, nonnegative subjective probabilities summing to one, and utilities
differentiable, concave and strictly increasing on `[0, ∞)`. Discounts are real parameters.
The root is `none : Option S` and terminal state `s` is `some s`. Expected utility is
`U_h(c) = u_h(c₀) + β_h ∑ s, γ_hs u_h(c_s)`; the financial asset gives no direct utility.

The defining predicate requires `p ≥ 0`, every `π_j ≥ 0`, and every investor's plan in
`budgetSet E.val h p π`. This set consists of nonnegative consumption and asset holdings,
real contract positions (positive for sales, negative for purchases), and the inequalities
`c₀ - e_h₀ + p (y - y_h₀) ≤ ∑ j, φ_j π_j`,
`c_s - e_hs ≤ y d_s - ∑ j, φ_j min(j, d_s)`, and `∑ j, max(0, φ_j) ≤ y`.
One asset unit backs each sold contract; nonrecourse delivery is `min(j, d_s)`.
The contract set may be infinite: these are unconditional real sums and feasibility explicitly
requires summability of payments, deliveries in each state, and positive positions.
For finite contract sets they are finite sums.

The remaining defining conditions are root-good clearing `∑ h, (c_h₀ - e_h₀) = 0`,
terminal-good clearing `∑ h, (c_hs - e_hs) = ∑ h, y_h d_s` for every `s`, asset clearing
`∑ h, (y_h - y_h₀) = 0`, contract clearing `∑ h, φ_hj = 0` for every `j`, and
`U_h(b.consumption) ≤ U_h(a_h.consumption)` for every `h` and every alternative
`b ∈ budgetSet E.val h p π`.

The associated loan-to-value definition is `π_j / p` on `p > 0`.
The binomial specialization uses `b : S ≃ Bool`, with `true = U` and `false = D`.
At `d := E.val.dividend`, the associated max-min promise is `min(d_U, d_D)`;
the proved helpers say that a promise never defaults iff it is at most that minimum, and
that the minimum equals `d_D` when `d_D ≤ d_U`. The source's nondegenerate convention
is `0 < d_D < d_U`. These describe the helper definitions, not additional equilibrium
conditions or an assertion of equilibrium existence.

Source: A. Fostel and J. Geanakoplos, "Leverage and default in binomial economies:
a complete characterization", Econometrica 83(6) (2015), 2191–2229,
https://doi.org/10.3982/ECTA11618, Sections 3.1–3.2 (including Section 3.2.1, footnote 13). -/
def_wanted two_period_collateral_economy {H S : Type*} [Fintype H] [Fintype S]
    (E : {E : DebtEconomyData H S // EconomyConditions E}) :
    {C : ℝ → (E.val.contracts → ℝ) → (H → DebtPlan S E.val.contracts) → Prop //
      ∀ p π a, C p π a ↔ isCollateralEquilibrium E.val p π a}

end WantedExt.Economics.TwoPeriodCollateralEconomyWanted
