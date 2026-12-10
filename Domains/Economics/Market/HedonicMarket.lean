/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Topology.Order.Compact

/-!
# Hedonic markets and their equilibria

In a hedonic market, an indivisible good comes in qualities `z ∈ Z₀ ⊆ ℝ^{d₃}`, consumers of types
`x ∈ X ⊆ ℝ^{d₁}` with utility `u(x, z)` buy at most one unit, producers of types `y ∈ Y ⊆ ℝ^{d₂}`
with cost `v(y, z)` sell at most one unit, and the type distributions are finite measures `μ` and
`ν`. Two points are added to `Z₀`, staying out for consumers and for producers. A price system is
a continuous price on the extended set `Z` vanishing at the two added points; consumers demand the
qualities maximizing `u(x, z) - p(z)`, producers supply those minimizing `v(y, z) - p(z)`. The
highest bid and lowest ask prices of a quality define the marketable qualities and the admissible
price systems. A demand distribution is a measure on `X × Z` carried by the graph of demand with
marginal `μ` on `X`, a supply distribution likewise, and an equilibrium is an admissible price
system with demand and supply distributions whose marginals agree on `Z₀`.

## Main definitions

* `Domains.Economics.Market.Hedonic.HedonicMarket`: a hedonic market.
* `Domains.Economics.Market.Hedonic.HedonicMarket.utility` and
  `Domains.Economics.Market.Hedonic.HedonicMarket.cost`: utility and cost on `Z`.
* `Domains.Economics.Market.Hedonic.HedonicMarket.PriceSystem`: price systems.
* `Domains.Economics.Market.Hedonic.HedonicMarket.demand` and
  `Domains.Economics.Market.Hedonic.HedonicMarket.supply`.
* `Domains.Economics.Market.Hedonic.HedonicMarket.highestBid` and
  `Domains.Economics.Market.Hedonic.HedonicMarket.lowestAsk`.
* `Domains.Economics.Market.Hedonic.HedonicMarket.IsMarketable` and
  `Domains.Economics.Market.Hedonic.HedonicMarket.IsAdmissible`.
* `Domains.Economics.Market.Hedonic.HedonicMarket.IsDemandDistribution` and
  `Domains.Economics.Market.Hedonic.HedonicMarket.IsSupplyDistribution`.
* `Domains.Economics.Market.Hedonic.HedonicMarket.IsEquilibrium`.

## Implementation notes

The extended set `Z = Z₀ ∪ {∅_d, ∅_s}` is the sum type `Choice Z₀ = Z₀ ⊕ Bool`, with `∅_d` the
point `Choice.outDemand` and `∅_s` the point `Choice.outSupply`; in its topology the two added
points are isolated, and its measurable sets are those whose part in `Z₀` is a Borel set of `Z₀`.
The distributions of types are measures on the subtypes `X` and `Y`, and demand and supply
distributions are measures on the products `X × Z` and `Y × Z`. Utility and cost are given as
functions on the whole of `ℝ^{d₁} × ℝ^{d₃}` and `ℝ^{d₂} × ℝ^{d₃}`, with their conditions on some
open neighbourhood of `X × Z₀` and of `Y × Z₀`; the definitions use their values on `X × Z₀` and
`Y × Z₀` only. A measure is carried by a set when the complement of the set is null.

## References

* I. Ekeland, "Existence, uniqueness and efficiency of equilibrium in hedonic markets with
  multidimensional types", Economic Theory 42 (2010), 275–315.
-/

@[expose] public section

open MeasureTheory Set

namespace Domains.Economics.Market.Hedonic

-- The extended set of choices `Z = Z₀ ∪ {∅_d, ∅_s}`: the qualities of `Z₀` and two added points.
abbrev Choice {d : ℕ} (Z₀ : Set (EuclideanSpace ℝ (Fin d))) : Type := Z₀ ⊕ Bool

namespace Choice

variable {d : ℕ} {Z₀ : Set (EuclideanSpace ℝ (Fin d))}

-- The point `∅_d`: a consumer stays out of the market.
def outDemand : Choice Z₀ := Sum.inr false

-- The point `∅_s`: a producer stays out of the market.
def outSupply : Choice Z₀ := Sum.inr true

end Choice

/-- **Hedonic market.** Let $X \subseteq \mathbb{R}^{d_1}$ (consumer types), $Y \subseteq
\mathbb{R}^{d_2}$ (producer types) and $Z_0 \subseteq \mathbb{R}^{d_3}$ (technologically feasible
qualities of an indivisible good) be compact, and let $\mu$ on $X$ and $\nu$ on $Y$ be nonnegative
finite measures, which may have atoms and need not have equal total mass. Consumer utility $u$ and
producer cost $v$ are continuous functions on neighbourhoods of $X \times Z_0$ and $Y \times Z_0$,
differentiable in the type with derivatives continuous in (type, quality). Each consumer buys zero
or one unit and each producer sells zero or one unit; utility is quasilinear in money and
reservation utilities are $0$.

Source: introduced here, for the hedonic market of I. Ekeland, "Existence, uniqueness and
efficiency of equilibrium in hedonic markets with multidimensional types", Economic Theory 42
(2010), 275–315 (read in the published article as posted by I. Ekeland), Section 2.1 and the first
paragraphs of Section 2.2, which is stated there with $u$ and $v$ defined on given neighbourhoods
of $X \times Z_0$ and $Y \times Z_0$. -/
structure HedonicMarket (d₁ d₂ d₃ : ℕ) where
  -- The consumer types `X`.
  X : Set (EuclideanSpace ℝ (Fin d₁))
  -- The producer types `Y`.
  Y : Set (EuclideanSpace ℝ (Fin d₂))
  -- The technologically feasible qualities `Z₀`.
  Z₀ : Set (EuclideanSpace ℝ (Fin d₃))
  isCompact_X : IsCompact X
  isCompact_Y : IsCompact Y
  isCompact_Z₀ : IsCompact Z₀
  -- The distribution `μ` of consumer types.
  μ : Measure X
  -- The distribution `ν` of producer types.
  ν : Measure Y
  isFiniteMeasure_μ : IsFiniteMeasure μ
  isFiniteMeasure_ν : IsFiniteMeasure ν
  -- The consumers' utility `u(x, z)`.
  u : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₃) → ℝ
  -- The producers' cost `v(y, z)`.
  v : EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₃) → ℝ
  regular_u : ∃ U : Set (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₃)), IsOpen U ∧
    X ×ˢ Z₀ ⊆ U ∧ ContinuousOn (fun q => u q.1 q.2) U ∧
    (∀ q ∈ U, DifferentiableAt ℝ (fun x => u x q.2) q.1) ∧
    ContinuousOn (fun q => fderiv ℝ (fun x => u x q.2) q.1) U
  regular_v : ∃ V : Set (EuclideanSpace ℝ (Fin d₂) × EuclideanSpace ℝ (Fin d₃)), IsOpen V ∧
    Y ×ˢ Z₀ ⊆ V ∧ ContinuousOn (fun q => v q.1 q.2) V ∧
    (∀ q ∈ V, DifferentiableAt ℝ (fun y => v y q.2) q.1) ∧
    ContinuousOn (fun q => fderiv ℝ (fun y => v y q.2) q.1) V

namespace HedonicMarket

variable {d₁ d₂ d₃ : ℕ} (M : HedonicMarket d₁ d₂ d₃)

/-- **Utility on the extended set of qualities.** In a hedonic market with qualities $Z_0$, adjoin
two points $\emptyset_d, \emptyset_s \notin Z_0$, staying out for consumers and for producers, and
let $Z = Z_0 \cup \{\emptyset_d, \emptyset_s\}$. A consumer of type $x$ has utility $u(x, z)$ for
$z \in Z_0$, $u(x, \emptyset_d) = 0$ and $u(x, \emptyset_s) = -1$.

Source: introduced here, for the extension of utility of I. Ekeland, "Existence, uniqueness and
efficiency of equilibrium in hedonic markets with multidimensional types", Economic Theory 42
(2010), 275–315 (read in the published article as posted by I. Ekeland), Section 2.2, (1) and
(3), which is stated there on the set $Z_0 \cup \{\emptyset_d\} \cup \{\emptyset_s\}$ for two
points not in $Z_0$. -/
def utility (x : M.X) : Choice M.Z₀ → ℝ
  | Sum.inl z => M.u x z
  | Sum.inr false => 0
  | Sum.inr true => -1

/-- **Cost on the extended set of qualities.** In a hedonic market with qualities $Z_0$, adjoin two
points $\emptyset_d, \emptyset_s \notin Z_0$, staying out for consumers and for producers, and let
$Z = Z_0 \cup \{\emptyset_d, \emptyset_s\}$. A producer of type $y$ has cost $v(y, z)$ for
$z \in Z_0$, $v(y, \emptyset_s) = 0$ and $v(y, \emptyset_d) = 1$.

Source: introduced here, for the extension of cost of I. Ekeland, "Existence, uniqueness and
efficiency of equilibrium in hedonic markets with multidimensional types", Economic Theory 42
(2010), 275–315 (read in the published article as posted by I. Ekeland), Section 2.2, (2) and
(3), which is stated there on the set $Z_0 \cup \{\emptyset_d\} \cup \{\emptyset_s\}$ for two
points not in $Z_0$. -/
def cost (y : M.Y) : Choice M.Z₀ → ℝ
  | Sum.inl z => M.v y z
  | Sum.inr false => 1
  | Sum.inr true => 0

/-- **Price system of a hedonic market.** In a hedonic market with extended set of qualities
$Z = Z_0 \cup \{\emptyset_d, \emptyset_s\}$, a *price system* is a continuous function
$p : Z \to \mathbb{R}$ with $p(\emptyset_d) = p(\emptyset_s) = 0$.

Source: I. Ekeland, "Existence, uniqueness and efficiency of equilibrium in hedonic markets with
multidimensional types", Economic Theory 42 (2010), 275–315 (read in the published article as
posted by I. Ekeland), Section 2.3. -/
structure PriceSystem where
  -- The price `p(z)` of each choice.
  p : Choice M.Z₀ → ℝ
  continuous_p : Continuous p
  p_outDemand : p Choice.outDemand = 0
  p_outSupply : p Choice.outSupply = 0

/-- **Demand in a hedonic market.** Given a price system $p$ on the extended set of qualities $Z$,
consumers of type $x$ *demand* the set
$D(x) = \operatorname{arg\,max}_{z \in Z} \bigl(u(x, z) - p(z)\bigr)$ of the choices that maximize
their utility minus the price.

Source: I. Ekeland, "Existence, uniqueness and efficiency of equilibrium in hedonic markets with
multidimensional types", Economic Theory 42 (2010), 275–315 (read in the published article as
posted by I. Ekeland), Section 2.3, Definition 3. -/
def demand (p : M.PriceSystem) (x : M.X) : Set (Choice M.Z₀) :=
  {z | ∀ z', M.utility x z' - p.p z' ≤ M.utility x z - p.p z}

/-- **Supply in a hedonic market.** Given a price system $p$ on the extended set of qualities $Z$,
producers of type $y$ *supply* the set
$S(y) = \operatorname{arg\,min}_{z \in Z} \bigl(v(y, z) - p(z)\bigr)$ of the choices that minimize
their cost minus the price.

Source: I. Ekeland, "Existence, uniqueness and efficiency of equilibrium in hedonic markets with
multidimensional types", Economic Theory 42 (2010), 275–315 (read in the published article as
posted by I. Ekeland), Section 2.3, Definition 3. -/
def supply (p : M.PriceSystem) (y : M.Y) : Set (Choice M.Z₀) :=
  {z | ∀ z', M.cost y z - p.p z ≤ M.cost y z' - p.p z'}

/-- **Highest bid price in a hedonic market.** The *highest bid price* of a choice $z$ in the
extended set of qualities $Z$ is $b(z) = \max_{x \in X} u(x, z)$, the largest utility of $z$
among the consumer types, here their supremum, read as $0$ when there are no consumer types.

Source: introduced here, for the highest bid price of I. Ekeland, "Existence, uniqueness and
efficiency of equilibrium in hedonic markets with multidimensional types", Economic Theory 42
(2010), 275–315 (read in the published article as posted by I. Ekeland), Section 2.2,
Definition 1, which is stated there as a maximum. -/
noncomputable def highestBid (z : Choice M.Z₀) : ℝ := ⨆ x : M.X, M.utility x z

/-- **Lowest ask price in a hedonic market.** The *lowest ask price* of a choice $z$ in the
extended set of qualities $Z$ is $a(z) = \min_{y \in Y} v(y, z)$, the smallest cost of $z$ among
the producer types, here their infimum, read as $0$ when there are no producer types.

Source: introduced here, for the lowest ask price of I. Ekeland, "Existence, uniqueness and
efficiency of equilibrium in hedonic markets with multidimensional types", Economic Theory 42
(2010), 275–315 (read in the published article as posted by I. Ekeland), Section 2.2,
Definition 1, which is stated there as a minimum. -/
noncomputable def lowestAsk (z : Choice M.Z₀) : ℝ := ⨅ y : M.Y, M.cost y z

/-- **Marketable quality.** A choice $z$ in the extended set of qualities $Z$ is *marketable* if
its lowest ask price is at most its highest bid price, $a(z) \le b(z)$.

Source: I. Ekeland, "Existence, uniqueness and efficiency of equilibrium in hedonic markets with
multidimensional types", Economic Theory 42 (2010), 275–315 (read in the published article as
posted by I. Ekeland), Section 2.4, Definition 6. -/
def IsMarketable (z : Choice M.Z₀) : Prop := M.lowestAsk z ≤ M.highestBid z

/-- **Admissible price system.** A price system $p$ of a hedonic market is *admissible* if
$a(z) \le p(z) \le b(z)$ for every marketable $z$, where $a$ and $b$ are the lowest ask and the
highest bid prices.

Source: I. Ekeland, "Existence, uniqueness and efficiency of equilibrium in hedonic markets with
multidimensional types", Economic Theory 42 (2010), 275–315 (read in the published article as
posted by I. Ekeland), Section 2.4, Definition 7. -/
def IsAdmissible (p : M.PriceSystem) : Prop :=
  ∀ z, M.IsMarketable z → M.lowestAsk z ≤ p.p z ∧ p.p z ≤ M.highestBid z

/-- **Demand distribution.** Given a price system $p$ of a hedonic market, a *demand distribution*
for $p$ is a positive measure $\alpha$ on $X \times Z$ carried by the graph of the demand $D$, that
is, the set of pairs $(x, z)$ with $z \notin D(x)$ is $\alpha$-null, whose marginal on $X$ is the
distribution $\mu$ of consumer types.

Source: introduced here, for the demand distributions of I. Ekeland, "Existence, uniqueness and
efficiency of equilibrium in hedonic markets with multidimensional types", Economic Theory 42
(2010), 275–315 (read in the published article as posted by I. Ekeland), Section 3.1,
Definition 8, which is stated there for Radon measures. -/
def IsDemandDistribution (p : M.PriceSystem) (α : Measure (M.X × Choice M.Z₀)) : Prop :=
  α {q | q.2 ∉ M.demand p q.1} = 0 ∧ α.map Prod.fst = M.μ

/-- **Supply distribution.** Given a price system $p$ of a hedonic market, a *supply distribution*
for $p$ is a positive measure $\beta$ on $Y \times Z$ carried by the graph of the supply $S$, that
is, the set of pairs $(y, z)$ with $z \notin S(y)$ is $\beta$-null, whose marginal on $Y$ is the
distribution $\nu$ of producer types.

Source: introduced here, for the supply distributions of I. Ekeland, "Existence, uniqueness and
efficiency of equilibrium in hedonic markets with multidimensional types", Economic Theory 42
(2010), 275–315 (read in the published article as posted by I. Ekeland), Section 3.1,
Definition 8, which is stated there for Radon measures. -/
def IsSupplyDistribution (p : M.PriceSystem) (β : Measure (M.Y × Choice M.Z₀)) : Prop :=
  β {q | q.2 ∉ M.supply p q.1} = 0 ∧ β.map Prod.fst = M.ν

/-- **Equilibrium of a hedonic market.** An *equilibrium* of a hedonic market is a triple
$(p, \alpha, \beta)$ of an admissible price system $p$, a demand distribution $\alpha$ for $p$ and
a supply distribution $\beta$ for $p$ whose marginals on $Z$ agree on $Z_0$:
$\alpha(X \times A) = \beta(Y \times A)$ for every Borel set $A \subseteq Z_0$.

Source: introduced here, for the equilibria of I. Ekeland, "Existence, uniqueness and efficiency
of equilibrium in hedonic markets with multidimensional types", Economic Theory 42 (2010), 275–315
(read in the published article as posted by I. Ekeland), Section 3.2, Definition 9, which is
stated there for Radon measures. -/
def IsEquilibrium (p : M.PriceSystem) (α : Measure (M.X × Choice M.Z₀))
    (β : Measure (M.Y × Choice M.Z₀)) : Prop :=
  M.IsAdmissible p ∧ M.IsDemandDistribution p α ∧ M.IsSupplyDistribution p β ∧
    ∀ A : Set M.Z₀, MeasurableSet A →
      α (Prod.snd ⁻¹' (Sum.inl '' A)) = β (Prod.snd ⁻¹' (Sum.inl '' A))

-- Utility is continuous in the consumer type.
theorem continuous_utility (z : Choice M.Z₀) : Continuous fun x : M.X => M.utility x z := by
  rcases z with z | _ | _
  · obtain ⟨U, -, hU, hcont, -, -⟩ := M.regular_u
    have hmaps : MapsTo (fun x : M.X => ((x : EuclideanSpace ℝ (Fin d₁)),
        (z : EuclideanSpace ℝ (Fin d₃)))) univ U :=
      fun x _ => hU ⟨x.2, z.2⟩
    exact continuousOn_univ.1 (hcont.comp (Continuous.continuousOn (by fun_prop)) hmaps)
  · exact continuous_const
  · exact continuous_const

-- Cost is continuous in the producer type.
theorem continuous_cost (z : Choice M.Z₀) : Continuous fun y : M.Y => M.cost y z := by
  rcases z with z | _ | _
  · obtain ⟨V, -, hV, hcont, -, -⟩ := M.regular_v
    have hmaps : MapsTo (fun y : M.Y => ((y : EuclideanSpace ℝ (Fin d₂)),
        (z : EuclideanSpace ℝ (Fin d₃)))) univ V :=
      fun y _ => hV ⟨y.2, z.2⟩
    exact continuousOn_univ.1 (hcont.comp (Continuous.continuousOn (by fun_prop)) hmaps)
  · exact continuous_const
  · exact continuous_const

-- With consumer types, the highest bid price is attained: it is a maximum.
theorem exists_utility_eq_highestBid [Nonempty M.X] (z : Choice M.Z₀) :
    ∃ x : M.X, M.utility x z = M.highestBid z ∧ ∀ x', M.utility x' z ≤ M.utility x z := by
  have : CompactSpace M.X := isCompact_iff_compactSpace.1 M.isCompact_X
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (M.continuous_utility z).continuousOn
  have hle : ∀ x', M.utility x' z ≤ M.utility x z := fun x' => hx (mem_univ x')
  exact ⟨x, le_antisymm (le_ciSup ⟨_, forall_mem_range.2 hle⟩ x) (ciSup_le hle), hle⟩

-- With producer types, the lowest ask price is attained: it is a minimum.
theorem exists_cost_eq_lowestAsk [Nonempty M.Y] (z : Choice M.Z₀) :
    ∃ y : M.Y, M.cost y z = M.lowestAsk z ∧ ∀ y', M.cost y z ≤ M.cost y' z := by
  have : CompactSpace M.Y := isCompact_iff_compactSpace.1 M.isCompact_Y
  obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (M.continuous_cost z).continuousOn
  have hle : ∀ y', M.cost y z ≤ M.cost y' z := fun y' => hy (mem_univ y')
  exact ⟨y, le_antisymm (le_ciInf hle) (ciInf_le ⟨_, forall_mem_range.2 hle⟩ y), hle⟩

end HedonicMarket

end Domains.Economics.Market.Hedonic
