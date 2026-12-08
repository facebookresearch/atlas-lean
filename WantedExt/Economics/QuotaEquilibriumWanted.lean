/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

namespace MathlibExt.Economics.QuotaEquilibriumWanted

/-- Commodity bundles with `ℓ` goods. -/
abbrev Bundle (ℓ : ℕ) := Fin ℓ → ℝ

/-- Prices range over `Δ`, the unit sphere for the sum of absolute values, so negative
prices are allowed. -/
def priceSimplex (ℓ : ℕ) : Set (Bundle ℓ) :=
  {p | ∑ i, |p i| = 1}

/-- Projection of a bundle onto its first `k` (regulated) coordinates. -/
def projQuota {ℓ k : ℕ} (hk : k ≤ ℓ) (v : Bundle ℓ) : Fin k → ℝ :=
  fun i => v (Fin.castLE hk i)

/-- Extension of a regulated-commodity vector by zeros. -/
def extendQuota {ℓ k : ℕ} (_hk : k ≤ ℓ) (m : Fin k → ℝ) : Bundle ℓ :=
  fun i => if h : i.val < k then m ⟨i.val, h⟩ else 0

/-- Value of a bundle at prices `p`. -/
def value {ℓ : ℕ} (p z : Bundle ℓ) : ℝ :=
  ∑ i, p i * z i

/-- Value of regulated coordinates at regulated prices. -/
def quotaValue {k : ℕ} (q m : Fin k → ℝ) : ℝ :=
  ∑ i, q i * m i

/-- An own-consumption preference: a consumption set in the nonnegative orthant, closed
and convex, carrying a continuous, irreflexive and acyclic strict-preference relation.
A strict comparison persists in relatively open neighbourhoods; acyclicity means no
preference cycle. Completeness and transitivity are not required. Convexity of upper
sets is a separate property (see `OwnConsumptionPreference.IsConvex`). -/
structure OwnConsumptionPreference (ℓ : ℕ) where
  X : Set (Bundle ℓ)
  rel : Bundle ℓ → Bundle ℓ → Prop
  X_nonneg : X ⊆ {v | ∀ i, 0 ≤ v i}
  X_closed : IsClosed X
  X_convex : Convex ℝ X
  rel_mem_left : ∀ {a b}, rel a b → a ∈ X
  rel_mem_right : ∀ {a b}, rel a b → b ∈ X
  rel_irrefl : ∀ {x}, x ∈ X → ¬ rel x x
  rel_acyclic : ∀ {x}, x ∈ X → ¬ Relation.TransGen rel x x
  rel_cont : ∀ {a b}, a ∈ X → b ∈ X → rel a b →
    ∃ U V : Set (Bundle ℓ), IsOpen U ∧ IsOpen V ∧ a ∈ U ∧ b ∈ V ∧
      ∀ a' ∈ U ∩ X, ∀ b' ∈ V ∩ X, rel a' b'

/-- An own-consumption preference is convex if every upper set is convex. -/
def OwnConsumptionPreference.IsConvex {ℓ : ℕ} (P : OwnConsumptionPreference ℓ) : Prop :=
  ∀ x ∈ P.X, Convex ℝ {y | P.rel y x}

/-- Allocations, production plans and prices, before feasibility is imposed. -/
abbrev GlobalPoint (ℓ : ℕ) (Ω J : Type*) := (Ω → Bundle ℓ) × (J → Bundle ℓ) × Bundle ℓ

/-- Other agents' consumption: bundles for every agent except `ω`. -/
abbrev Others (ℓ : ℕ) (Ω : Type*) (ω : Ω) := {ω' : Ω // ω' ≠ ω} → Bundle ℓ

/-- Feasibility of an allocation. -/
def FeasibleAlloc {ℓ : ℕ} {Ω : Type*} (X : Ω → Set (Bundle ℓ))
    (x : Ω → Bundle ℓ) : Prop :=
  ∀ ω, x ω ∈ X ω

/-- Feasibility of others' consumption. -/
def FeasibleOthers {ℓ : ℕ} {Ω : Type*} (X : Ω → Set (Bundle ℓ)) (ω : Ω)
    (x' : Others ℓ Ω ω) : Prop :=
  ∀ o, x' o ∈ X o.val

/-- Feasibility of a production plan. -/
def FeasibleProd {ℓ : ℕ} {J : Type*} (Y : J → Set (Bundle ℓ))
    (y : J → Bundle ℓ) : Prop :=
  ∀ j, y j ∈ Y j

/-- Feasibility of an allocation, production plan and price together. -/
def Feasible {ℓ : ℕ} {Ω J : Type*} (X : Ω → Set (Bundle ℓ))
    (Y : J → Set (Bundle ℓ)) (g : GlobalPoint ℓ Ω J) : Prop :=
  FeasibleAlloc X g.1 ∧ FeasibleProd Y g.2.1 ∧ g.2.2 ∈ priceSimplex ℓ

/-- Insert own consumption into others' to form a full allocation. -/
def insertAlloc {ℓ : ℕ} {Ω : Type*} [DecidableEq Ω] (ω : Ω)
    (x' : Others ℓ Ω ω) (z : Bundle ℓ) : Ω → Bundle ℓ :=
  fun ω' => if h : ω' = ω then z else x' ⟨ω', h⟩

/-- Restrict an allocation to other agents. -/
def dropAlloc {ℓ : ℕ} {Ω : Type*} (ω : Ω) (x : Ω → Bundle ℓ) : Others ℓ Ω ω :=
  fun ω' => x ω'.val

/-- The own-consumption preference induced by a global preference: `z` is strictly
preferred to `z'` exactly when the global point with `z` inserted is strictly preferred
to the one with `z'` inserted, so others' consumption, production and prices enter. -/
def inducedPref {ℓ : ℕ} {Ω J : Type*} [DecidableEq Ω] (ω : Ω)
    (g : GlobalPoint ℓ Ω J → GlobalPoint ℓ Ω J → Prop)
    (x' : Others ℓ Ω ω) (y : J → Bundle ℓ) (p : Bundle ℓ) :
    Bundle ℓ → Bundle ℓ → Prop :=
  fun z z' => g (insertAlloc ω x' z, y, p) (insertAlloc ω x' z', y, p)

/-- A quota production economy with `ℓ` commodities, the first `k` regulated: finitely
many agents with nonempty closed convex consumption sets, firms including the government
firm `gov` with production set `{0}`, per-agent global preferences inducing continuous
own-consumption preferences on each consumption set, profit shares, endowments, emission
quotas, and the free-disposal choice for each unregulated commodity. -/
structure QuotaProductionEconomy (ℓ k : ℕ) (hk : k ≤ ℓ) (Ω J : Type*)
    [Fintype Ω] [Fintype J] [DecidableEq Ω] where
  gov : J
  X : Ω → Set (Bundle ℓ)
  X_nonempty : ∀ ω, (X ω).Nonempty
  X_closed : ∀ ω, IsClosed (X ω)
  X_convex : ∀ ω, Convex ℝ (X ω)
  X_nonneg : ∀ ω, X ω ⊆ {v | ∀ i, 0 ≤ v i}
  Y : J → Set (Bundle ℓ)
  Y_gov : Y gov = {0}
  Y_nonempty : ∀ j, (Y j).Nonempty
  gpref : Ω → GlobalPoint ℓ Ω J → GlobalPoint ℓ Ω J → Prop
  gpref_supported : ∀ (ω : Ω) {a b : GlobalPoint ℓ Ω J}, gpref ω a b →
    Feasible X Y a ∧ Feasible X Y b
  pref_joint_cont : ∀ (ω : Ω) (x' : Others ℓ Ω ω) (y : J → Bundle ℓ)
    (p a b : Bundle ℓ), FeasibleOthers X ω x' → FeasibleProd Y y →
    p ∈ priceSimplex ℓ → a ∈ X ω → b ∈ X ω →
    inducedPref ω (gpref ω) x' y p a b →
    ∃ U : Set (Others ℓ Ω ω × (J → Bundle ℓ) × Bundle ℓ × Bundle ℓ × Bundle ℓ),
      IsOpen U ∧ (x', y, p, a, b) ∈ U ∧
      ∀ (x'' : Others ℓ Ω ω) (y' : J → Bundle ℓ) (p' a' b' : Bundle ℓ),
        (x'', y', p', a', b') ∈ U → FeasibleOthers X ω x'' →
        FeasibleProd Y y' → p' ∈ priceSimplex ℓ → a' ∈ X ω → b' ∈ X ω →
        inducedPref ω (gpref ω) x'' y' p' a' b'
  fiber_supported : ∀ (ω : Ω) (x' : Others ℓ Ω ω) (y : J → Bundle ℓ)
    (p : Bundle ℓ), FeasibleOthers X ω x' → FeasibleProd Y y →
    p ∈ priceSimplex ℓ →
    ∀ {z z'}, inducedPref ω (gpref ω) x' y p z z' → z ∈ X ω ∧ z' ∈ X ω
  fiber_irrefl : ∀ (ω : Ω) (x' : Others ℓ Ω ω) (y : J → Bundle ℓ)
    (p : Bundle ℓ), FeasibleOthers X ω x' → FeasibleProd Y y →
    p ∈ priceSimplex ℓ →
    ∀ {z}, z ∈ X ω → ¬ inducedPref ω (gpref ω) x' y p z z
  fiber_acyclic : ∀ (ω : Ω) (x' : Others ℓ Ω ω) (y : J → Bundle ℓ)
    (p : Bundle ℓ), FeasibleOthers X ω x' → FeasibleProd Y y →
    p ∈ priceSimplex ℓ →
    ∀ {z}, z ∈ X ω →
      ¬ Relation.TransGen (inducedPref ω (gpref ω) x' y p) z z
  fiber_cont : ∀ (ω : Ω) (x' : Others ℓ Ω ω) (y : J → Bundle ℓ)
    (p : Bundle ℓ), FeasibleOthers X ω x' → FeasibleProd Y y →
    p ∈ priceSimplex ℓ →
    ∀ {a b}, a ∈ X ω → b ∈ X ω → inducedPref ω (gpref ω) x' y p a b →
      ∃ U V : Set (Bundle ℓ), IsOpen U ∧ IsOpen V ∧ a ∈ U ∧ b ∈ V ∧
        ∀ a' ∈ U ∩ X ω, ∀ b' ∈ V ∩ X ω,
          inducedPref ω (gpref ω) x' y p a' b'
  share : Ω → J → ℝ
  share_nonneg : ∀ ω j, 0 ≤ share ω j
  share_sum : ∀ j, ∑ ω, share ω j = 1
  endow : Ω → Bundle ℓ
  endow_nonneg : ∀ ω i, 0 ≤ endow ω i
  quota : J → Fin k → ℝ
  quota_nonpos : ∀ j i, quota j i ≤ 0
  disposal : ∀ (i : Fin ℓ), k ≤ i.val → Set ℝ
  disposal_mem : ∀ (i : Fin ℓ) (h : k ≤ i.val),
    disposal i h = {0} ∨ disposal i h = {r | r ≤ 0}

/-- The quota-equilibrium notions of a quota production economy: total quota, compliance
region, firm profits, supply sets, quota budget and demand sets, quota equilibrium with
its regulated-emissions consequence, the cap-and-trade and global-quota cases, and the
associated unregulated economy's compliance region, budgets, demands and `Z`-compliant
equilibrium, each with its defining characterization. -/
structure QuotaEquilibriumData {ℓ k : ℕ} (hk : k ≤ ℓ) {Ω J : Type*}
    [Fintype Ω] [Fintype J] [DecidableEq Ω]
    (E : QuotaProductionEconomy ℓ k hk Ω J) where
  totalQuota : Fin k → ℝ
  totalQuota_eq : ∀ i, totalQuota i = ∑ j, E.quota j i
  compliance : Set (Bundle ℓ)
  compliance_mem : ∀ v, v ∈ compliance ↔
    projQuota hk v = totalQuota ∧
    ∀ (i : Fin ℓ) (h : k ≤ i.val), v i ∈ E.disposal i h
  profit : J → Bundle ℓ → (J → Bundle ℓ) → ℝ
  profit_eq : ∀ j p y, profit j p y =
    value p (y j) + quotaValue (projQuota hk p) (E.quota j)
  supply : J → Bundle ℓ → Set (Bundle ℓ)
  supply_mem : ∀ j p z, z ∈ supply j p ↔
    z ∈ E.Y j ∧ ∀ w ∈ E.Y j, value p w ≤ value p z
  budget : Ω → (J → Bundle ℓ) → Bundle ℓ → Set (Bundle ℓ)
  budget_mem : ∀ ω y p z, z ∈ budget ω y p ↔
    z ∈ E.X ω ∧ value p z ≤ value p (E.endow ω) +
      ∑ j, E.share ω j * (value p (y j) + quotaValue (projQuota hk p) (E.quota j))
  demand : Ω → (Ω → Bundle ℓ) → (J → Bundle ℓ) → Bundle ℓ → Set (Bundle ℓ)
  demand_mem : ∀ ω x y p z, z ∈ demand ω x y p ↔
    z ∈ budget ω y p ∧
    ∀ v ∈ budget ω y p, ¬ inducedPref ω (E.gpref ω) (dropAlloc ω x) y p v z
  IsQuotaEquilibrium : (Ω → Bundle ℓ) → (J → Bundle ℓ) → Bundle ℓ → Prop
  equilibrium_iff : ∀ x y p, IsQuotaEquilibrium x y p ↔
    FeasibleAlloc E.X x ∧ FeasibleProd E.Y y ∧ p ∈ priceSimplex ℓ ∧
    (∀ ω, x ω ∈ demand ω x y p) ∧
    (∀ j, y j ∈ supply j p) ∧
    (∑ ω, x ω) - (∑ ω, E.endow ω) - (∑ j, y j) ∈ compliance
  equilibrium_emissions : ∀ x y p, IsQuotaEquilibrium x y p →
    projQuota hk ((∑ ω, x ω) - (∑ ω, E.endow ω) - (∑ j, y j)) = totalQuota
  IsCapAndTrade : Prop
  capTrade_iff : IsCapAndTrade ↔ E.quota E.gov = 0
  IsGlobalQuota : Prop
  globalQuota_iff : IsGlobalQuota ↔ ∀ j, j ≠ E.gov → E.quota j = 0
  unregCompliance : Set (Bundle ℓ)
  unregCompliance_mem : ∀ v, v ∈ unregCompliance ↔
    (∀ i, projQuota hk v i ≤ 0) ∧
    ∀ (i : Fin ℓ) (h : k ≤ i.val), v i ∈ E.disposal i h
  unregBudget : Ω → (J → Bundle ℓ) → Bundle ℓ → Set (Bundle ℓ)
  unregBudget_mem : ∀ ω y p z, z ∈ unregBudget ω y p ↔
    z ∈ E.X ω ∧ value p z ≤ value p (E.endow ω) +
      ∑ j, E.share ω j * value p (y j)
  unregDemand : Ω → (Ω → Bundle ℓ) → (J → Bundle ℓ) → Bundle ℓ → Set (Bundle ℓ)
  unregDemand_mem : ∀ ω x y p z, z ∈ unregDemand ω x y p ↔
    z ∈ unregBudget ω y p ∧
    ∀ v ∈ unregBudget ω y p, ¬ inducedPref ω (E.gpref ω) (dropAlloc ω x) y p v z
  IsZCompliantEquilibrium : (Ω → Bundle ℓ) → (J → Bundle ℓ) → Bundle ℓ → Prop
  zCompliant_iff : ∀ x y p, IsZCompliantEquilibrium x y p ↔
    FeasibleAlloc E.X x ∧ FeasibleProd E.Y y ∧ p ∈ priceSimplex ℓ ∧
    (∀ ω, x ω ∈ unregDemand ω x y p) ∧
    (∀ j, y j ∈ supply j p) ∧
    (∑ ω, x ω) - (∑ ω, E.endow ω) - (∑ j, y j) ∈ unregCompliance

/-- **Quota production economies and quota equilibrium.** With `ℓ` commodities, the first
`k ≤ ℓ` regulated, prices range over `Δ = {p : ∑ i, |p i| = 1}`. An own-consumption
preference is a closed convex consumption set with a continuous, irreflexive and acyclic
strict preference. A quota production economy has finitely many agents with nonempty
closed convex consumption sets, firms with a government firm producing nothing,
per-agent preference maps induced by global preferences on allocations, production and
prices, profit shares, endowments, nonpositive emission quotas, and a quota-compliance
region fixing total regulated emissions at the total quota with free disposal or exact
balance per unregulated commodity. Firm profit adds quota value to production value, and
each supply set maximizes production value over its production set; agents choose maximal
elements of quota budget sets under their induced preferences. A quota equilibrium has
every allocation in demand, every production plan in supply, and excess demand in the
compliance region, so total net emissions of the regulated commodities equal the total
quota. Cap-and-trade is the case of zero government quota; a global quota economy has
zero private quotas. The associated unregulated economy keeps the same commodities,
agents, endowments, consumption sets, preference maps, firms and shareholdings, but no
regulated commodities: freely disposable regulated goods, quota-free budgets, and
`Z`-compliant equilibrium.

Acyclicity is irreflexivity of the transitive closure; the preference map's continuity is
recorded as joint continuity of the induced preference in others' consumption, production,
prices and own-consumption arguments, with continuous fibers. Preference convexity is the
separate `OwnConsumptionPreference.IsConvex` property. Agents carry decidable equality
for the others/insert maps.

Source: R. M. Anderson and H. Duanmu, "Cap-and-trade and carbon tax meet Arrow–Debreu",
Econometrica 93(2):357–393, 2025, https://doi.org/10.3982/ECTA22923; Section 3,
Definitions 3.1, 3.2, 3.4, 3.5 and 3.6, Remark 3.3, and the quota budget, demand and
supply sets. -/
def_wanted quotaEquilibrium {ℓ k : ℕ} (hk : k ≤ ℓ) {Ω J : Type*}
    [Fintype Ω] [Fintype J] [DecidableEq Ω]
    (E : QuotaProductionEconomy ℓ k hk Ω J) : QuotaEquilibriumData hk E

end MathlibExt.Economics.QuotaEquilibriumWanted
