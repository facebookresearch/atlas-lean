/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Algebra.BigOperators.Pi

/-!
# Economy with collateralized securities

This file defines the economy with collateralized securities of Geanakoplos and Zame: commodity
bundles and prices at an initial spot and finitely many future states, consumption and portfolio
plans, security and portfolio deliveries, required collateral, budget sets and collateral
equilibria.

## Main definitions

* `CollateralEconomyData.ofPrimitives`: the economy that given durability maps, endowments,
  utilities, promises and collateral bundles determine.
* `economy_with_collateralized_securities`: that economy, with its defining conditions.

## Implementation notes

The declarations keep the namespace `WantedExt.Economics`, so their full names match the wanted
statement's page. `economy_with_collateralized_securities` keeps the fourteen hypotheses of its
statement, the source's standing assumptions on the economy. Its construction does not need them,
so their names start with `_`.

## References

* [J. Geanakoplos and W. R. Zame, *Collateral equilibrium, I: a basic framework*
  (Sections 2.1–2.7, pp. 448–452)][geanakoplos2014collateral]
-/

@[expose] public noncomputable section

namespace WantedExt.Economics

abbrev CommodityBundle (S L : ℕ) := Option (Fin S) → Fin L → ℝ

abbrev CommodityPrices (S L : ℕ) :=
  {p : CommodityBundle S L // ∀ t l, 0 < p t l}

abbrev SecurityPrices (J : ℕ) := {q : Fin J → ℝ // 0 ≤ q}

structure CollateralPlan (S L J : ℕ) where
  consumption : CommodityBundle S L
  purchases : Fin J → ℝ
  sales : Fin J → ℝ

structure CollateralEconomyData (S L I J : ℕ) where
  durability : Fin S → (Fin L → ℝ) →ₗ[ℝ] (Fin L → ℝ)
  endowment : Fin I → CommodityBundle S L
  utility : Fin I → CommodityBundle S L → ℝ
  promise : Fin J → Fin S × CommodityPrices S L → ℝ
  collateral : Fin J → Fin L → ℝ
  budgets : CommodityBundle S L → CommodityPrices S L → SecurityPrices J →
    Set (CollateralPlan S L J)
  equilibria : Set (CommodityPrices S L × SecurityPrices J ×
    (Fin I → CollateralPlan S L J))

def isPerishable {S L : ℕ}
    (F : Fin S → (Fin L → ℝ) →ₗ[ℝ] (Fin L → ℝ)) (l : Fin L) : Prop :=
  ∀ s, F s (Pi.single l 1) = 0

def securityDelivery {S L J : ℕ}
    (F : Fin S → (Fin L → ℝ) →ₗ[ℝ] (Fin L → ℝ))
    (A : Fin J → Fin S × CommodityPrices S L → ℝ)
    (c : Fin J → Fin L → ℝ)
    (j : Fin J) (s : Fin S) (p : CommodityPrices S L) : ℝ :=
  min (A j (s, p)) (p.val (some s) ⬝ᵥ F s (c j))

def portfolioDelivery {S L J : ℕ}
    (F : Fin S → (Fin L → ℝ) →ₗ[ℝ] (Fin L → ℝ))
    (A : Fin J → Fin S × CommodityPrices S L → ℝ)
    (c : Fin J → Fin L → ℝ)
    (θ : Fin J → ℝ) (s : Fin S) (p : CommodityPrices S L) : ℝ :=
  ∑ j, θ j * securityDelivery F A c j s p

def requiredCollateral {L J : ℕ}
    (c : Fin J → Fin L → ℝ) (ψ : Fin J → ℝ) : Fin L → ℝ :=
  ∑ j, ψ j • c j

def survivingGoods {S L : ℕ}
    (F : Fin S → (Fin L → ℝ) →ₗ[ℝ] (Fin L → ℝ))
    (x₀ : Fin L → ℝ) : CommodityBundle S L
  | none => 0
  | some s => F s x₀

def collateralBudgetSet {S L J : ℕ}
    (F : Fin S → (Fin L → ℝ) →ₗ[ℝ] (Fin L → ℝ))
    (A : Fin J → Fin S × CommodityPrices S L → ℝ)
    (c : Fin J → Fin L → ℝ)
    (e : CommodityBundle S L) (p : CommodityPrices S L) (q : SecurityPrices J) :
    Set (CollateralPlan S L J) :=
  {a | 0 ≤ a.consumption ∧ 0 ≤ a.purchases ∧ 0 ≤ a.sales ∧
    p.val none ⬝ᵥ a.consumption none + q.val ⬝ᵥ a.purchases ≤
      p.val none ⬝ᵥ e none + q.val ⬝ᵥ a.sales ∧
    requiredCollateral c a.sales ≤ a.consumption none ∧
    ∀ s, p.val (some s) ⬝ᵥ a.consumption (some s) +
      portfolioDelivery F A c a.sales s p ≤
        p.val (some s) ⬝ᵥ e (some s) +
          p.val (some s) ⬝ᵥ F s (a.consumption none) +
          portfolioDelivery F A c a.purchases s p}

def isCollateralEquilibrium {S L I J : ℕ}
    (F : Fin S → (Fin L → ℝ) →ₗ[ℝ] (Fin L → ℝ))
    (e : Fin I → CommodityBundle S L)
    (u : Fin I → CommodityBundle S L → ℝ)
    (A : Fin J → Fin S × CommodityPrices S L → ℝ)
    (c : Fin J → Fin L → ℝ)
    (p : CommodityPrices S L) (q : SecurityPrices J)
    (a : Fin I → CollateralPlan S L J) : Prop :=
  (∀ i, a i ∈ collateralBudgetSet F A c (e i) p q) ∧
    (∑ i, (a i).consumption) = (∑ i, e i) +
      ∑ i, survivingGoods F ((e i) none) ∧
    (∑ i, (a i).purchases) = ∑ i, (a i).sales ∧
    ∀ i, ∀ b ∈ collateralBudgetSet F A c (e i) p q,
      u i b.consumption ≤ u i (a i).consumption

-- The docstring of `economy_with_collateralized_securities` describes these declarations.
attribute [nolint docBlame] CommodityBundle CommodityPrices SecurityPrices CollateralPlan
  CollateralPlan.consumption CollateralPlan.purchases CollateralPlan.sales CollateralEconomyData
  CollateralEconomyData.durability CollateralEconomyData.endowment CollateralEconomyData.utility
  CollateralEconomyData.promise CollateralEconomyData.collateral CollateralEconomyData.budgets
  CollateralEconomyData.equilibria isPerishable securityDelivery portfolioDelivery
  requiredCollateral survivingGoods collateralBudgetSet isCollateralEquilibrium

/-- **Collateral economy from its primitives.** Let there be $S$ future states, $L$ commodities,
$I$ consumers and $J$ securities, with an initial spot, indexed $0$, and one spot for each future
state. Given linear durability maps $F_s$ on bundles of the $L$ commodities, an endowment $e^i$ and
a utility $u^i$ for each consumer $i$, and, for each security $j$, a promise $A_j(s, p)$ in each
state $s$ at commodity prices $p$ and a collateral bundle $c_j$, this is the economy with these
data whose budget sets and equilibria are the following.

A plan of a consumer consists of consumption $x_t$ at every spot $t$ and purchases $\varphi_j$
and sales $\psi_j$ of the securities. At positive commodity prices $p$, with $p_t$ the price vector
at spot $t$, and nonnegative security prices $q$, a plan of a consumer with endowment $e$ is in the
budget set when $x$, $\varphi$ and $\psi$ are nonnegative, when at the initial spot
$p_0 \cdot x_0 + q \cdot \varphi \le p_0 \cdot e_0 + q \cdot \psi$ and $x_0 \ge \sum_j \psi_j c_j$,
and when in every state $s$
$p_s \cdot x_s + D_s(\psi) \le p_s \cdot e_s + p_s \cdot F_s x_0 + D_s(\varphi)$. Here
$D_s(\theta) = \sum_j \theta_j \min(A_j(s, p), p_s \cdot F_s c_j)$ is what a portfolio $\theta$
delivers in state $s$, each share of security $j$ delivering $\min(A_j(s, p), p_s \cdot F_s c_j)$:
the consumer pays the deliveries on the shares sold and receives those on the shares bought. An
equilibrium consists of such prices and a plan $(x^i, \varphi^i, \psi^i)$ in the budget set of
each consumer $i$ such that no plan in that budget set gives $u^i$ a higher value at its
consumption, $\sum_i x^i_0 = \sum_i e^i_0$, $\sum_i x^i_s = \sum_i e^i_s + \sum_i F_s e^i_0$ in
every state $s$, and $\sum_i \varphi^i = \sum_i \psi^i$. No condition is imposed on the data.

Source: introduced here, for the economy of [J. Geanakoplos and W. R. Zame, *Collateral
equilibrium, I: a basic framework* (Sections 2.1–2.7, pp. 448–452)][geanakoplos2014collateral],
where the data meet their standing assumptions. -/
def CollateralEconomyData.ofPrimitives {S L I J : ℕ}
    (F : Fin S → (Fin L → ℝ) →ₗ[ℝ] (Fin L → ℝ)) (e : Fin I → CommodityBundle S L)
    (u : Fin I → CommodityBundle S L → ℝ) (A : Fin J → Fin S × CommodityPrices S L → ℝ)
    (c : Fin J → Fin L → ℝ) : CollateralEconomyData S L I J where
  durability := F
  endowment := e
  utility := u
  promise := A
  collateral := c
  budgets := collateralBudgetSet F A c
  equilibria := {x | isCollateralEquilibrium F e u A c x.1 x.2.1 x.2.2}

@[simp]
theorem CollateralEconomyData.budgets_ofPrimitives {S L I J : ℕ}
    (F : Fin S → (Fin L → ℝ) →ₗ[ℝ] (Fin L → ℝ)) (e : Fin I → CommodityBundle S L)
    (u : Fin I → CommodityBundle S L → ℝ) (A : Fin J → Fin S × CommodityPrices S L → ℝ)
    (c : Fin J → Fin L → ℝ) :
    (ofPrimitives F e u A c).budgets = collateralBudgetSet F A c :=
  rfl

@[simp]
theorem CollateralEconomyData.mem_equilibria_ofPrimitives {S L I J : ℕ}
    (F : Fin S → (Fin L → ℝ) →ₗ[ℝ] (Fin L → ℝ)) (e : Fin I → CommodityBundle S L)
    (u : Fin I → CommodityBundle S L → ℝ) (A : Fin J → Fin S × CommodityPrices S L → ℝ)
    (c : Fin J → Fin L → ℝ) (p : CommodityPrices S L) (q : SecurityPrices J)
    (a : Fin I → CollateralPlan S L J) :
    (p, q, a) ∈ (ofPrimitives F e u A c).equilibria ↔ isCollateralEquilibrium F e u A c p q a :=
  Iff.rfl

/-- **Economy with collateralized securities.** With `S ≥ 1` future states, `L ≥ 1`
commodities and `I ≥ 1` consumers, durability maps `F`, endowments `e`, utilities `u`, promises
`A` and collateral requirements `c` satisfying the conditions below determine the economy `E`:
its primitive fields are exactly these parameters, its budget sets are exactly
`collateralBudgetSet F A c`, and its equilibria are exactly
`isCollateralEquilibrium F e u A c`. Spots are `Option (Fin S)`, with `none` the initial spot
and `some s` a future spot; bundles are real commodity vectors at every spot, consumption is
nonnegative, commodity prices are positive in every coordinate and security prices are
nonnegative. The maps `F_s` are linear, jointly continuous and preserve nonnegative bundles.
Good `l` is perishable precisely when `F_s(δ_l) = 0` for every state. Each security has a
continuous nonnegative promise on the strictly positive price domain and a nonnegative
collateral bundle. Its delivery is `min (A_j(s,p)) (p_s · F_s(c_j))`; portfolio delivery is
`∑ j, θ_j Del_j(s,p)` and required collateral is `∑ j, ψ_j c_j`.

Every individual endowment is nonnegative and nonzero (the convention for `eⁱ > 0`), and the
aggregate endowment plus its surviving initial goods is positive in every coordinate. Utilities
are continuous, quasiconcave and weakly monotone on the nonnegative orthant. For `0 ≤ x ≤ y`,
utility strictly increases if any future coordinate, or any perishable initial coordinate,
strictly increases. Budgets are exactly the nonnegative consumption, purchase and sale plans
satisfying initial affordability, collateral coverage and every future budget inequality.
Equilibria are exactly the affordable plans maximizing each consumer's utility and clearing both
markets. Commodity clearing uses surviving initial endowments, as in the page's formula; future
budgets use surviving initial consumption. These are defining conditions, with no existence
assertion.

Source: J. Geanakoplos and W. R. Zame, "Collateral equilibrium, I: a basic framework",
Economic Theory 56 (2014), 443–492, Section 2, especially Section 2.7,
https://doi.org/10.1007/s00199-013-0797-4. -/
def economy_with_collateralized_securities (S L I J : ℕ)
    (_hS : 1 ≤ S) (_hL : 1 ≤ L) (_hI : 1 ≤ I)
    (F : Fin S → (Fin L → ℝ) →ₗ[ℝ] (Fin L → ℝ))
    (e : Fin I → CommodityBundle S L)
    (u : Fin I → CommodityBundle S L → ℝ)
    (A : Fin J → Fin S × CommodityPrices S L → ℝ)
    (c : Fin J → Fin L → ℝ)
    (_hFcont : Continuous (fun z : Fin S × (Fin L → ℝ) => F z.1 z.2))
    (_hFpos : ∀ s x, 0 ≤ x → 0 ≤ F s x)
    (_hAcont : ∀ j, Continuous (A j))
    (_hAnn : ∀ j s p, 0 ≤ A j (s, p))
    (_hcn : ∀ j, 0 ≤ c j)
    (_he : ∀ i, 0 ≤ e i ∧ e i ≠ 0)
    (_hagg : ∀ t l, 0 < ((∑ i, e i) +
      survivingGoods F ((∑ i, e i) none)) t l)
    (_hucont : ∀ i, ContinuousOn (u i) {x | 0 ≤ x})
    (_huqc : ∀ i, QuasiconcaveOn ℝ {x | 0 ≤ x} (u i))
    (_humono : ∀ i, MonotoneOn (u i) {x | 0 ≤ x})
    (_hustrict : ∀ i x y, 0 ≤ x → x ≤ y →
      ((∃ s l, x (some s) l < y (some s) l) ∨
        (∃ l, isPerishable F l ∧ x none l < y none l)) →
      u i x < u i y) :
    {E : CollateralEconomyData S L I J //
      E.durability = F ∧ E.endowment = e ∧ E.utility = u ∧
      E.promise = A ∧ E.collateral = c ∧
      (∀ e₀ p q, E.budgets e₀ p q = collateralBudgetSet F A c e₀ p q) ∧
      (∀ p q a, (p, q, a) ∈ E.equilibria ↔
        isCollateralEquilibrium F e u A c p q a)} :=
  ⟨CollateralEconomyData.ofPrimitives F e u A c, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl,
    fun _ _ _ => Iff.rfl⟩

-- The definition keeps its established name.
attribute [nolint defsWithUnderscore] economy_with_collateralized_securities

end WantedExt.Economics
