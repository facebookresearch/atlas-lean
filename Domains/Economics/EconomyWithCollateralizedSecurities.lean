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
    (hS : 1 ≤ S) (hL : 1 ≤ L) (hI : 1 ≤ I)
    (F : Fin S → (Fin L → ℝ) →ₗ[ℝ] (Fin L → ℝ))
    (e : Fin I → CommodityBundle S L)
    (u : Fin I → CommodityBundle S L → ℝ)
    (A : Fin J → Fin S × CommodityPrices S L → ℝ)
    (c : Fin J → Fin L → ℝ)
    (hFcont : Continuous (fun z : Fin S × (Fin L → ℝ) => F z.1 z.2))
    (hFpos : ∀ s x, 0 ≤ x → 0 ≤ F s x)
    (hAcont : ∀ j, Continuous (A j))
    (hAnn : ∀ j s p, 0 ≤ A j (s, p))
    (hcn : ∀ j, 0 ≤ c j)
    (he : ∀ i, 0 ≤ e i ∧ e i ≠ 0)
    (hagg : ∀ t l, 0 < ((∑ i, e i) +
      survivingGoods F ((∑ i, e i) none)) t l)
    (hucont : ∀ i, ContinuousOn (u i) {x | 0 ≤ x})
    (huqc : ∀ i, QuasiconcaveOn ℝ {x | 0 ≤ x} (u i))
    (humono : ∀ i, MonotoneOn (u i) {x | 0 ≤ x})
    (hustrict : ∀ i x y, 0 ≤ x → x ≤ y →
      ((∃ s l, x (some s) l < y (some s) l) ∨
        (∃ l, isPerishable F l ∧ x none l < y none l)) →
      u i x < u i y) :
    {E : CollateralEconomyData S L I J //
      E.durability = F ∧ E.endowment = e ∧ E.utility = u ∧
      E.promise = A ∧ E.collateral = c ∧
      (∀ e₀ p q, E.budgets e₀ p q = collateralBudgetSet F A c e₀ p q) ∧
      (∀ p q a, (p, q, a) ∈ E.equilibria ↔
        isCollateralEquilibrium F e u A c p q a)} :=
  ⟨{ durability := F
     endowment := e
     utility := u
     promise := A
     collateral := c
     budgets := collateralBudgetSet F A c
     equilibria := {x | isCollateralEquilibrium F e u A c x.1 x.2.1 x.2.2} },
   by
     have _ := hS
     have _ := hL
     have _ := hI
     have _ := hFcont
     have _ := hFpos
     have _ := hAcont
     have _ := hAnn
     have _ := hcn
     have _ := he
     have _ := hagg
     have _ := hucont
     have _ := huqc
     have _ := humono
     have _ := hustrict
     exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => Iff.rfl⟩⟩

-- The definition keeps its established name.
attribute [nolint defsWithUnderscore] economy_with_collateralized_securities

end WantedExt.Economics
