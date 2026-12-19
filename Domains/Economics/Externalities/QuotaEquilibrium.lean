/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Consumer.BudgetSet
public import Domains.Economics.Producer.ProductionSet
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Fin.Tuple.Take
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Topology.Algebra.Order.Group
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Quota production economies and quota equilibrium

Anderson and Duanmu's general equilibrium model of emission quotas. There are $\ell$ commodities,
of which the first $k$ are regulated, and prices range over $\Delta$, the unit sphere of the sum of
absolute values, so negative prices are allowed. Agents have own-consumption preferences that may
depend on the other agents' consumption, on production and on prices; firms maximize profit; each
firm $j$ holds a quota of the regulated commodities, recorded through its negative
$m^{(j)} \in \mathbb{R}^k_{\le 0}$, whose value at the prices adds to the firm's profit; and the
excess demand must lie in the quota-compliance region $Z(m)$, which fixes the regulated coordinates
at $m = \sum_j m^{(j)}$ and allows free disposal of some unregulated commodities.

## Main definitions

* `priceSet`: the price set $\Delta = \{p \in \mathbb{R}^\ell : \sum_i |p_i| = 1\}$.
* `IsOwnConsumptionPreference`: own-consumption preferences $(X, \succ)$ (Definition 3.1);
  `IsConvexPreference`: their convexity.
* `TendstoClosed`: closed convergence of own-consumption preferences along a filter.
* `prefMap`: the own-consumption preference of an agent induced by her global preference.
* `QuotaProductionEconomy`: quota production economies (Definition 3.2).
* `QuotaProductionEconomy.complianceRegion`, `profit`, `supply`, `budget`, `demand`: the
  quota-compliance region, firms' profits and supply sets, and agents' quota budget and demand sets.
* `QuotaProductionEconomy.IsQuotaEquilibrium`: quota equilibrium (Definition 3.5).
* `QuotaProductionEconomy.IsCapAndTrade`, `IsGlobalQuota`: the two polar cases.
* `QuotaProductionEconomy.unregulated`: the associated unregulated economy (Definition 3.4).

## Main statements

* `QuotaProductionEconomy.IsQuotaEquilibrium.take_netEmissions`: in a quota equilibrium, total
  net emissions of the regulated commodities equal the total quota.
* `QuotaProductionEconomy.isQuotaEquilibrium_unregulated_iff`: the equilibria of the associated
  unregulated economy are its $Z$-compliant equilibria (Definition 3.6), with the budget sets and
  the compliance region written out.

## Implementation notes

Commodities are indexed by `Fin ℓ` from $0$, so the regulated commodities are those of index
below `k`; the projection $\mathrm{proj}_k$ onto them is Mathlib's `Fin.take`, the inner product
is `dotProduct`, and the extension $E(m)$ of `m : Fin k → ℝ` by zeros is
`Function.extend (Fin.castLE h) m 0`, which no notion below uses. Allocations
$\prod_\omega X_\omega$ and production profiles $\prod_j Y_j$ are the sets `Set.univ.pi`, and
inserting agent `ω`'s bundle into the other agents' consumption is `Equiv.funSplitAt ω`.

An own-consumption preference is a pair of a set `X` and a relation that relates only elements of
`X`. Following the source's footnote 15, *acyclic* means asymmetric: $a \succ b$ excludes
$b \succ a$. The source gives the space of own-consumption preferences the topology of closed
convergence; `TendstoClosed` compares two of them through the closed sets
$\{(a, b) \in X \times X : a \not\succ b\}$ and asks for Kuratowski convergence of these sets
along a filter, and the continuity of a preference map is this convergence along the neighbourhood
filters of its domain $A_{-\omega} \times Y \times \Delta$ (with the product topology, which is
the norm topology).

The compliance region is determined by the total quota and by the set of freely disposable
unregulated commodities. The associated unregulated economy is the quota production economy with
no regulated commodity in which the first `k` commodities become freely disposable; its budget
sets, demand sets and equilibria are those of Definitions 3.4 and 3.6 of the source
(`isQuotaEquilibrium_unregulated_iff`).

## References

* [R. M. Anderson and H. Duanmu, *Cap-and-Trade and Carbon Tax Meet Arrow–Debreu*
  (§3, Definitions 3.1, 3.2, 3.4, 3.5 and 3.6, Remark 3.3, pp. 363–367)][anderson2025captrade]
-/

@[expose] public section

namespace Domains.Economics.Externalities.QuotaEquilibrium

open Filter Topology Matrix

/-- **Price set of a quota production economy.** For $\ell$ commodities, the set
$\Delta = \{p \in \mathbb{R}^\ell : \sum_{i=1}^{\ell} |p_i| = 1\}$ of price vectors, whose
coordinates may be negative.

Source: [R. M. Anderson and H. Duanmu, *Cap-and-Trade and Carbon Tax Meet Arrow–Debreu*
(§3, p. 363)][anderson2025captrade]. -/
def priceSet (ℓ : ℕ) : Set (Fin ℓ → ℝ) :=
  {p | ∑ i, |p i| = 1}

variable {ℓ : ℕ}

/-- **Own-consumption preferences.** For a set $X \subseteq \mathbb{R}^\ell$ and a binary relation
$\succ$ on $\mathbb{R}^\ell$, where $a \succ b$ means that $a$ is strictly preferred to $b$, the
pair $(X, \succ)$ is an own-consumption preference when

- the consumption set $X$ lies in $\mathbb{R}^\ell_{\ge 0}$ and is closed and convex;
- $\succ$ is a relation on $X$: $a \succ b$ implies $a \in X$ and $b \in X$;
- $\succ$ is continuous: whenever $x, y \in X$ and $x \succ y$, there are open sets $U \ni x$ and
  $V \ni y$ with $a \succ b$ for all $a \in U \cap X$ and $b \in V \cap X$;
- $\succ$ is irreflexive: $a \succ a$ holds for no $a$;
- $\succ$ is acyclic: $a \succ b$ implies that $b \succ a$ fails.

Completeness and transitivity of $\succ$ are not required.

Source: [R. M. Anderson and H. Duanmu, *Cap-and-Trade and Carbon Tax Meet Arrow–Debreu*
(§3, Definition 3.1 and footnote 15, p. 363)][anderson2025captrade]. -/
structure IsOwnConsumptionPreference (X : Set (Fin ℓ → ℝ))
    (prefers : (Fin ℓ → ℝ) → (Fin ℓ → ℝ) → Prop) : Prop where
  /-- The consumption set lies in the nonnegative orthant. -/
  subset_nonneg : X ⊆ {x | 0 ≤ x}
  /-- The consumption set is closed. -/
  isClosed : IsClosed X
  /-- The consumption set is convex. -/
  convex : Convex ℝ X
  /-- The relation relates only bundles of the consumption set. -/
  mem_of_prefers : ∀ a b, prefers a b → a ∈ X ∧ b ∈ X
  /-- A strict comparison persists on relatively open neighbourhoods of both bundles. -/
  continuous : ∀ x ∈ X, ∀ y ∈ X, prefers x y → ∃ U V : Set (Fin ℓ → ℝ),
    IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ ∀ a ∈ U ∩ X, ∀ b ∈ V ∩ X, prefers a b
  /-- No bundle is strictly preferred to itself. -/
  irrefl : ∀ a, ¬ prefers a a
  /-- A strict comparison is never reversed. -/
  acyclic : ∀ a b, prefers a b → ¬ prefers b a

/-- **Convex own-consumption preferences.** A binary relation $\succ$ on $\mathbb{R}^\ell$ has
convex upper sets on a set $X \subseteq \mathbb{R}^\ell$ when the set $\{y \in X : y \succ x\}$ is
convex for every $x \in X$; an own-consumption preference $(X, \succ)$ with this property is
called convex.

Source: introduced here, for the convex own-consumption preferences of
[R. M. Anderson and H. Duanmu, *Cap-and-Trade and Carbon Tax Meet Arrow–Debreu*
(§3, p. 363)][anderson2025captrade], where convexity is defined only for own-consumption
preferences. -/
def IsConvexPreference (X : Set (Fin ℓ → ℝ)) (prefers : (Fin ℓ → ℝ) → (Fin ℓ → ℝ) → Prop) :
    Prop :=
  ∀ x ∈ X, Convex ℝ {y | y ∈ X ∧ prefers y x}

/-- **Closed convergence of own-consumption preferences.** Let $(X_i, \succ_i)_{i \in I}$ be a
family of pairs of sets $X_i \subseteq \mathbb{R}^\ell$ and binary relations $\succ_i$ on
$\mathbb{R}^\ell$, let $\mathcal F$ be a filter on $I$, and let $(X, \succ)$ be another such pair.
Write $N_i = \{(a, b) \in X_i \times X_i : a \succ_i b \text{ fails}\}$ and
$N = \{(a, b) \in X \times X : a \succ b \text{ fails}\}$. The family converges to $(X, \succ)$
along $\mathcal F$ in the sense of closed convergence when

- for every $z \in N$ and every neighbourhood $U$ of $z$ in
  $\mathbb{R}^\ell \times \mathbb{R}^\ell$, the set of $i$ for which $N_i$ meets $U$ belongs to
  $\mathcal F$; and
- every $z \in \mathbb{R}^\ell \times \mathbb{R}^\ell$ such that, for every neighbourhood $U$ of
  $z$, the set of $i$ for which $N_i$ meets $U$ meets every member of $\mathcal F$, lies in $N$.

Source: introduced here, for the continuity of preference maps in
[R. M. Anderson and H. Duanmu, *Cap-and-Trade and Carbon Tax Meet Arrow–Debreu*
(§3, Definition 3.2(v), p. 364)][anderson2025captrade], where the space of own-consumption
preferences carries the topology of closed convergence (§3, p. 363). -/
def TendstoClosed {ι : Type*} (X : ι → Set (Fin ℓ → ℝ))
    (prefers : ι → (Fin ℓ → ℝ) → (Fin ℓ → ℝ) → Prop) (l : Filter ι) (X₀ : Set (Fin ℓ → ℝ))
    (prefers₀ : (Fin ℓ → ℝ) → (Fin ℓ → ℝ) → Prop) : Prop :=
  (∀ z : (Fin ℓ → ℝ) × (Fin ℓ → ℝ), z.1 ∈ X₀ → z.2 ∈ X₀ → ¬ prefers₀ z.1 z.2 →
    ∀ U ∈ 𝓝 z, ∀ᶠ i in l, ∃ w ∈ U, w.1 ∈ X i ∧ w.2 ∈ X i ∧ ¬ prefers i w.1 w.2) ∧
  (∀ z : (Fin ℓ → ℝ) × (Fin ℓ → ℝ),
    (∀ U ∈ 𝓝 z, ∃ᶠ i in l, ∃ w ∈ U, w.1 ∈ X i ∧ w.2 ∈ X i ∧ ¬ prefers i w.1 w.2) →
      z.1 ∈ X₀ ∧ z.2 ∈ X₀ ∧ ¬ prefers₀ z.1 z.2)

/-- **Preference map of an agent of a quota production economy.** Let $\Omega$ be a set of agents
with consumption sets $X_\omega \subseteq \mathbb{R}^\ell$, let $J$ be a set of firms, and let each
agent $\omega$ have a global preference $\succ_\omega$, a binary relation on triples $(x, y, p)$ of
an allocation $x = (x(\omega))_{\omega \in \Omega}$, a production profile $y = (y(j))_{j \in J}$ and
a price vector $p$, with bundles, production plans and prices in $\mathbb{R}^\ell$. The
preference map of agent $\omega$ sends the consumption $x = (x(i))_{i \neq \omega}$ of the other
agents, a production profile $y$ and prices $p$ to the pair $(X_\omega, \succ_{x, y, \omega, p})$,
where $a \succ_{x, y, \omega, p} b$ if and only if $a \in X_\omega$, $b \in X_\omega$ and
$(x_{+\omega}(a), y, p) \succ_\omega (x_{+\omega}(b), y, p)$, with $x_{+\omega}(a)$ the allocation
that gives agent $\omega$ the bundle $a$ and every other agent $i$ the bundle $x(i)$. As the
consumption set $X_\omega$ does not vary, the preference map is given by the relations
$\succ_{x, y, \omega, p}$.

Source: introduced here, for the preference maps of
[R. M. Anderson and H. Duanmu, *Cap-and-Trade and Carbon Tax Meet Arrow–Debreu*
(§3, Definition 3.2(iv)–(v), p. 364)][anderson2025captrade], which are defined there only for
the consumption $x(i) \in X_i$ of every other agent $i$, production profiles $y$ with $y(j)$ in
firm $j$'s production set for every firm $j$, and prices in the price set
$\{p \in \mathbb{R}^\ell : \sum_i |p_i| = 1\}$, and for global preferences that compare only
triples of allocations in the consumption sets, production profiles in the production sets and
prices in that price set. -/
def prefMap {Ω J : Type*} [DecidableEq Ω] (X : Ω → Set (Fin ℓ → ℝ))
    (globalPref : Ω → (Ω → Fin ℓ → ℝ) × (J → Fin ℓ → ℝ) × (Fin ℓ → ℝ) →
      (Ω → Fin ℓ → ℝ) × (J → Fin ℓ → ℝ) × (Fin ℓ → ℝ) → Prop)
    (ω : Ω) (x : {i // i ≠ ω} → Fin ℓ → ℝ) (y : J → Fin ℓ → ℝ) (p : Fin ℓ → ℝ)
    (a b : Fin ℓ → ℝ) : Prop :=
  a ∈ X ω ∧ b ∈ X ω ∧
    globalPref ω ((Equiv.funSplitAt ω (Fin ℓ → ℝ)).symm (a, x), y, p)
      ((Equiv.funSplitAt ω (Fin ℓ → ℝ)).symm (b, x), y, p)

/-- **Quota production economies.** A quota production economy with $\ell$ commodities, of which
the first $k \le \ell$ (the regulated commodities) are net emissions of pollutants, consists of

1. a finite set $\Omega$ of agents, each with a consumption set $X_\omega \subseteq
   \mathbb{R}^\ell_{\ge 0}$ that is nonempty, closed and convex; the allocations form
   $A = \prod_{\omega} X_\omega$;
2. a finite set $J$ of firms, among them a government firm $0$ with production set $Y_0 = \{0\}$,
   every other firm $j$ having a nonempty production set $Y_j \subseteq \mathbb{R}^\ell$; the
   production profiles form $Y = \prod_j Y_j$;
3. for each agent $\omega$, a global preference $\succ_\omega$: a binary relation on
   $M = A \times Y \times \Delta$, where $\Delta = \{p \in \mathbb{R}^\ell : \sum_i |p_i| = 1\}$
   is the price set, so that other agents' consumption, production and prices may enter. It
   induces the preference map that sends the consumption $x$ of the other agents, a production
   profile $y$ and prices $p$ to $(X_\omega, \succ_{x, y, \omega, p})$, where
   $a \succ_{x, y, \omega, p} b$ means $a, b \in X_\omega$ and
   $(x_{+\omega}(a), y, p) \succ_\omega (x_{+\omega}(b), y, p)$, with $x_{+\omega}(a)$ the
   allocation giving agent $\omega$ the bundle $a$ and every other agent $i$ the bundle $x(i)$. At
   every point of its domain $A_{-\omega} \times Y \times \Delta$, where
   $A_{-\omega} = \prod_{i \ne \omega} X_i$, the value is an own-consumption preference: the
   relation is continuous (a strict comparison $a \succ b$ of bundles of $X_\omega$ persists for
   all bundles of $X_\omega$ near $a$ and near $b$), irreflexive and acyclic ($a \succ b$ excludes
   $b \succ a$). The preference map is continuous for closed convergence: at every point $d$ of
   its domain, with $N(d')$ the set of pairs $(a, b) \in X_\omega \times X_\omega$ such that
   $a$ is not strictly preferred to $b$ at $d'$, every point of $N(d)$ has each of its
   neighbourhoods met by $N(d')$ for all $d'$ of the domain near $d$, and every pair whose every
   neighbourhood is met by $N(d')$ for points $d'$ of the domain arbitrarily close to $d$ lies in
   $N(d)$;
4. shares $\theta_{\omega j} \ge 0$ with $\sum_{\omega} \theta_{\omega j} = 1$ for each firm $j$;
   the shares of the government firm are the government's choice;
5. endowments $e(\omega) \in \mathbb{R}^\ell_{\ge 0}$;
6. for each firm $j$, the negative $m^{(j)} \in \mathbb{R}^k_{\le 0}$ of its emission quota, and a
   choice, for each unregulated commodity $n$ with $k < n \le \ell$, of whether it is freely
   disposable; this choice determines the compliance sets $Z(m)_n = \mathbb{R}_{\le 0}$ for freely
   disposable and $Z(m)_n = \{0\}$ for the other unregulated commodities.

Source: [R. M. Anderson and H. Duanmu, *Cap-and-Trade and Carbon Tax Meet Arrow–Debreu*
(§3, Definition 3.2 and Remark 3.3(i), pp. 363–364)][anderson2025captrade]. -/
structure QuotaProductionEconomy (ℓ k : ℕ) (Ω J : Type*) [Fintype Ω] [DecidableEq Ω]
    [Fintype J] where
  /-- The number `k` of regulated commodities is at most the number `ℓ` of commodities. -/
  regulated_le : k ≤ ℓ
  /-- The consumption set `X ω` of agent `ω`. -/
  consumptionSet : Ω → Set (Fin ℓ → ℝ)
  /-- Every consumption set is nonempty. -/
  consumptionSet_nonempty : ∀ ω, (consumptionSet ω).Nonempty
  /-- Every consumption set is closed. -/
  isClosed_consumptionSet : ∀ ω, IsClosed (consumptionSet ω)
  /-- Every consumption set is convex. -/
  convex_consumptionSet : ∀ ω, Convex ℝ (consumptionSet ω)
  /-- Every consumption set lies in the nonnegative orthant. -/
  consumptionSet_subset_nonneg : ∀ ω, consumptionSet ω ⊆ {x | 0 ≤ x}
  /-- The government firm. -/
  gov : J
  /-- The production set `Y j` of firm `j`. -/
  productionSet : J → Set (Fin ℓ → ℝ)
  /-- The government firm produces nothing. -/
  productionSet_gov : productionSet gov = {0}
  /-- Every private firm has a nonempty production set. -/
  productionSet_nonempty : ∀ j, j ≠ gov → (productionSet j).Nonempty
  /-- The global preference of each agent: `globalPref ω s t` means that agent `ω` strictly
  prefers `s` to `t`. -/
  globalPref : Ω → (Ω → Fin ℓ → ℝ) × (J → Fin ℓ → ℝ) × (Fin ℓ → ℝ) →
    (Ω → Fin ℓ → ℝ) × (J → Fin ℓ → ℝ) × (Fin ℓ → ℝ) → Prop
  /-- Global preferences compare only allocations, production profiles and prices of
  `A × Y × Δ`. -/
  globalPref_mem : ∀ ω s t, globalPref ω s t →
    s ∈ Set.univ.pi consumptionSet ×ˢ Set.univ.pi productionSet ×ˢ priceSet ℓ ∧
      t ∈ Set.univ.pi consumptionSet ×ˢ Set.univ.pi productionSet ×ˢ priceSet ℓ
  /-- On `A₋ω × Y × Δ` the preference map takes own-consumption preferences on `X ω`. -/
  isOwnConsumptionPreference_prefMap : ∀ ω,
    ∀ d ∈ Set.univ.pi (fun i : {i // i ≠ ω} => consumptionSet i) ×ˢ
        Set.univ.pi productionSet ×ˢ priceSet ℓ,
      IsOwnConsumptionPreference (consumptionSet ω)
        (prefMap consumptionSet globalPref ω d.1 d.2.1 d.2.2)
  /-- The preference map is continuous on `A₋ω × Y × Δ` for closed convergence. -/
  tendstoClosed_prefMap : ∀ ω,
    ∀ d ∈ Set.univ.pi (fun i : {i // i ≠ ω} => consumptionSet i) ×ˢ
        Set.univ.pi productionSet ×ˢ priceSet ℓ,
      TendstoClosed (fun _ => consumptionSet ω)
        (fun d' => prefMap consumptionSet globalPref ω d'.1 d'.2.1 d'.2.2)
        (𝓝[Set.univ.pi (fun i : {i // i ≠ ω} => consumptionSet i) ×ˢ
          Set.univ.pi productionSet ×ˢ priceSet ℓ] d)
        (consumptionSet ω) (prefMap consumptionSet globalPref ω d.1 d.2.1 d.2.2)
  /-- The share `θ ω j` of agent `ω` in firm `j`. -/
  share : Ω → J → ℝ
  /-- Shares are nonnegative. -/
  share_nonneg : ∀ ω j, 0 ≤ share ω j
  /-- The shares of each firm sum to one. -/
  sum_share : ∀ j, ∑ ω, share ω j = 1
  /-- The endowment `e ω` of agent `ω`. -/
  endowment : Ω → Fin ℓ → ℝ
  /-- Endowments are nonnegative. -/
  endowment_nonneg : ∀ ω, 0 ≤ endowment ω
  /-- The negative `m j` of firm `j`'s emission quota of the regulated commodities. -/
  quota : J → Fin k → ℝ
  /-- Each `m j` is nonpositive: emission quotas are nonnegative. -/
  quota_nonpos : ∀ j, quota j ≤ 0
  /-- The freely disposable commodities. -/
  disposable : Set (Fin ℓ)
  /-- Only unregulated commodities are freely disposable. -/
  le_of_mem_disposable : ∀ n ∈ disposable, k ≤ (n : ℕ)

-- The pairs of bundles that an own-consumption preference does not rank strictly form a closed
-- set: the set that closed convergence compares.
theorem IsOwnConsumptionPreference.isClosed_nonPreferred {X : Set (Fin ℓ → ℝ)}
    {prefers : (Fin ℓ → ℝ) → (Fin ℓ → ℝ) → Prop} (h : IsOwnConsumptionPreference X prefers) :
    IsClosed {z : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) | z.1 ∈ X ∧ z.2 ∈ X ∧ ¬ prefers z.1 z.2} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro z hz
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_not] at hz
  by_cases hX : z.1 ∈ X ∧ z.2 ∈ X
  · obtain ⟨U, V, hU, hV, hzU, hzV, hUV⟩ := h.continuous z.1 hX.1 z.2 hX.2 (hz hX.1 hX.2)
    refine ⟨U ×ˢ V, ?_, hU.prod hV, hzU, hzV⟩
    rintro ⟨a, b⟩ ⟨ha, hb⟩ ⟨haX, hbX, hnr⟩
    exact hnr (hUV a ⟨ha, haX⟩ b ⟨hb, hbX⟩)
  · refine ⟨(X ×ˢ X)ᶜ, ?_, (h.isClosed.prod h.isClosed).isOpen_compl, hX⟩
    rintro w hw ⟨h₁, h₂, -⟩
    exact hw ⟨h₁, h₂⟩

-- A constant family converges for closed convergence when its set of pairs not ranked strictly is
-- closed.
theorem tendstoClosed_const {ι : Type*} (l : Filter ι) {X : Set (Fin ℓ → ℝ)}
    {prefers : (Fin ℓ → ℝ) → (Fin ℓ → ℝ) → Prop}
    (hN : IsClosed {z : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) | z.1 ∈ X ∧ z.2 ∈ X ∧ ¬ prefers z.1 z.2}) :
    TendstoClosed (fun _ : ι => X) (fun _ => prefers) l X prefers := by
  refine ⟨fun z h₁ h₂ h₃ U hU => Eventually.of_forall fun _ =>
    ⟨z, mem_of_mem_nhds hU, h₁, h₂, h₃⟩, fun z hz => ?_⟩
  have hcl : z ∈ closure {z : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) | z.1 ∈ X ∧ z.2 ∈ X ∧
      ¬ prefers z.1 z.2} := by
    rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨_, w, hwU, hw⟩ := (hz U hU).exists
    exact ⟨w, hwU, hw⟩
  rwa [hN.closure_eq] at hcl

-- Closed convergence depends only on the eventual values of the family.
theorem TendstoClosed.congr {ι : Type*} {X X' : ι → Set (Fin ℓ → ℝ)}
    {prefers prefers' : ι → (Fin ℓ → ℝ) → (Fin ℓ → ℝ) → Prop} {l : Filter ι}
    {X₀ : Set (Fin ℓ → ℝ)} {prefers₀ : (Fin ℓ → ℝ) → (Fin ℓ → ℝ) → Prop}
    (h : TendstoClosed X prefers l X₀ prefers₀)
    (h' : ∀ᶠ i in l, X i = X' i ∧ prefers i = prefers' i) :
    TendstoClosed X' prefers' l X₀ prefers₀ := by
  refine ⟨fun z h₁ h₂ h₃ U hU => ?_, fun z hz => h.2 z fun U hU => ?_⟩
  · filter_upwards [h.1 z h₁ h₂ h₃ U hU, h'] with i ⟨w, hwU, hw⟩ ⟨hXi, hri⟩
    rw [← hXi, ← hri]
    exact ⟨w, hwU, hw⟩
  · refine (hz U hU).mp ?_
    filter_upwards [h'] with i ⟨hXi, hri⟩ ⟨w, hwU, hw⟩
    rw [← hXi, ← hri] at hw
    exact ⟨w, hwU, hw⟩

namespace QuotaProductionEconomy

variable {k : ℕ} {Ω J : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype J]
  (E : QuotaProductionEconomy ℓ k Ω J)

/-- **Quota-compliance region of a quota production economy.** For a quota production economy
with $\ell$ commodities, the first $k$ of them regulated, in which firm $j$ holds the negative
$m^{(j)} \in \mathbb{R}^k_{\le 0}$ of its emission quota, let $m = \sum_j m^{(j)}$. The
quota-compliance region is
$Z(m) = \{m\} \times \prod_{k < n \le \ell} Z(m)_n \subseteq \mathbb{R}^\ell$: the set of
$v \in \mathbb{R}^\ell$ with $(v_1, \dots, v_k) = m$, $v_n \le 0$ for every freely disposable
unregulated commodity $n$ and $v_n = 0$ for every other unregulated commodity $n$.

Source: [R. M. Anderson and H. Duanmu, *Cap-and-Trade and Carbon Tax Meet Arrow–Debreu*
(§3, Definition 3.2(viii), p. 364)][anderson2025captrade]. -/
def complianceRegion : Set (Fin ℓ → ℝ) :=
  {v | Fin.take k E.regulated_le v = ∑ j, E.quota j ∧
    ∀ n : Fin ℓ, k ≤ (n : ℕ) → (n ∈ E.disposable → v n ≤ 0) ∧ (n ∉ E.disposable → v n = 0)}

/-- **Profit of a firm in a quota production economy.** In a quota production economy with
$\ell$ commodities, the first $k$ of them regulated, in which firm $j$ holds the negative
$m^{(j)} \in \mathbb{R}^k$ of its emission quota, the profit of firm $j$ with production plan
$z \in \mathbb{R}^\ell$ at prices $p \in \mathbb{R}^\ell$ is
$p \cdot z + \mathrm{proj}_k(p) \cdot m^{(j)}$, where $\mathrm{proj}_k(p) = (p_1, \dots, p_k)$.

Source: introduced here, for the profits of
[R. M. Anderson and H. Duanmu, *Cap-and-Trade and Carbon Tax Meet Arrow–Debreu*
(§3, p. 366)][anderson2025captrade], which are defined there for prices in the price set
$\{p \in \mathbb{R}^\ell : \sum_i |p_i| = 1\}$ and production plans in the firm's production set. -/
def profit (j : J) (p z : Fin ℓ → ℝ) : ℝ :=
  p ⬝ᵥ z + Fin.take k E.regulated_le p ⬝ᵥ E.quota j

/-- **Supply set of a firm in a quota production economy.** In a quota production economy in
which firm $j$ has production set $Y_j \subseteq \mathbb{R}^\ell$, the supply set of firm $j$ at
prices $p \in \mathbb{R}^\ell$ is $S_j(p) = \arg\max_{z \in Y_j} p \cdot z$, the set of
$z \in Y_j$ with $p \cdot w \le p \cdot z$ for every $w \in Y_j$.

Source: introduced here, for the supply sets of
[R. M. Anderson and H. Duanmu, *Cap-and-Trade and Carbon Tax Meet Arrow–Debreu*
(§3, p. 366)][anderson2025captrade], which are defined there for prices in the price set
$\{p \in \mathbb{R}^\ell : \sum_i |p_i| = 1\}$. -/
def supply (j : J) (p : Fin ℓ → ℝ) : Set (Fin ℓ → ℝ) :=
  {z | MathlibExt.Economics.Producer.IsProfitMax (E.productionSet j) p z}

-- Membership in a supply set is profit maximization over the production set.
theorem mem_supply {j : J} {p z : Fin ℓ → ℝ} :
    z ∈ E.supply j p ↔ MathlibExt.Economics.Producer.IsProfitMax (E.productionSet j) p z :=
  Iff.rfl

/-- **Quota budget set of an agent of a quota production economy.** In a quota production
economy with $\ell$ commodities, the first $k$ of them regulated, in which agent $\omega$ has
consumption set $X_\omega$, endowment $e(\omega)$ and share $\theta_{\omega j}$ in each firm $j$,
and firm $j$ holds the negative $m^{(j)}$ of its emission quota, the quota budget set of agent
$\omega$ at a production profile $y = (y(j))_j$ and prices $p \in \mathbb{R}^\ell$ is

$$B_\omega(y, p) = \Big\{ z \in X_\omega : p \cdot z \le p \cdot e(\omega) + \sum_{j}
\theta_{\omega j} \big(p \cdot y(j) + \mathrm{proj}_k(p) \cdot m^{(j)}\big) \Big\}$$

where $\mathrm{proj}_k(p) = (p_1, \dots, p_k)$.

Source: introduced here, for the quota budget sets of
[R. M. Anderson and H. Duanmu, *Cap-and-Trade and Carbon Tax Meet Arrow–Debreu*
(§3, p. 365)][anderson2025captrade], which are defined there for prices in the price set
$\{p \in \mathbb{R}^\ell : \sum_i |p_i| = 1\}$ and production profiles with $y(j)$ in firm $j$'s
production set for every firm $j$. -/
def budget (ω : Ω) (y : J → Fin ℓ → ℝ) (p : Fin ℓ → ℝ) : Set (Fin ℓ → ℝ) :=
  MathlibExt.Economics.Consumer.budgetSet (E.consumptionSet ω) p
    (p ⬝ᵥ E.endowment ω + ∑ j, E.share ω j * E.profit j p (y j))

/-- **Quota demand set of an agent of a quota production economy.** In a quota production
economy, the quota demand set $D_\omega(x, y, p)$ of agent $\omega$ at an allocation $x$, a
production profile $y$ and prices $p$ is the set of bundles $z$ in agent $\omega$'s quota budget
set $B_\omega(y, p)$ such that no bundle $v$ with $v \succ_{x_{-\omega}, y, \omega, p} z$ lies in
$B_\omega(y, p)$. Here $x_{-\omega} = (x(i))_{i \neq \omega}$ is the other agents' consumption, and
$a \succ_{x_{-\omega}, y, \omega, p} b$ means that $a$ and $b$ lie in agent $\omega$'s consumption
set $X_\omega$ and that agent $\omega$'s global preference ranks $(x_{+\omega}(a), y, p)$ strictly
above $(x_{+\omega}(b), y, p)$, where $x_{+\omega}(a)$ is $x$ with agent $\omega$'s bundle
replaced by $a$.

Source: introduced here, for the quota demand sets of
[R. M. Anderson and H. Duanmu, *Cap-and-Trade and Carbon Tax Meet Arrow–Debreu*
(§3, p. 366)][anderson2025captrade], which are defined there for allocations with
$x(i) \in X_i$ for every agent $i$, where $X_i$ is agent $i$'s consumption set, production
profiles with $y(j)$ in firm $j$'s production set for every firm $j$, and prices in the price set
$\{p \in \mathbb{R}^\ell : \sum_i |p_i| = 1\}$. -/
def demand (ω : Ω) (x : Ω → Fin ℓ → ℝ) (y : J → Fin ℓ → ℝ) (p : Fin ℓ → ℝ) :
    Set (Fin ℓ → ℝ) :=
  {z | z ∈ E.budget ω y p ∧
    ∀ v, prefMap E.consumptionSet E.globalPref ω (fun i => x i) y p v z → v ∉ E.budget ω y p}

/-- **Quota equilibrium.** In a quota production economy with agents $\Omega$, firms $J$,
consumption sets $X_\omega$, production sets $Y_j$, endowments $e(\omega)$ and price set
$\Delta = \{p \in \mathbb{R}^\ell : \sum_i |p_i| = 1\}$, a $Z(m)$-compliant quota equilibrium is a
triple $(\bar x, \bar y, \bar p)$ with $\bar x(\omega) \in X_\omega$ for every agent,
$\bar y(j) \in Y_j$ for every firm and $\bar p \in \Delta$, such that

- every agent's consumption lies in the agent's quota demand set:
  $\bar x(\omega) \in D_\omega(\bar x, \bar y, \bar p)$;
- every firm maximizes profit: $\bar y(j) \in S_j(\bar p)$;
- the excess demand lies in the quota-compliance region:
  $\sum_\omega \bar x(\omega) - \sum_\omega e(\omega) - \sum_j \bar y(j) \in Z(m)$.

Source: [R. M. Anderson and H. Duanmu, *Cap-and-Trade and Carbon Tax Meet Arrow–Debreu*
(§3, Definition 3.5, p. 366)][anderson2025captrade]. -/
def IsQuotaEquilibrium (x : Ω → Fin ℓ → ℝ) (y : J → Fin ℓ → ℝ) (p : Fin ℓ → ℝ) : Prop :=
  x ∈ Set.univ.pi E.consumptionSet ∧ y ∈ Set.univ.pi E.productionSet ∧ p ∈ priceSet ℓ ∧
    (∀ ω, x ω ∈ E.demand ω x y p) ∧ (∀ j, y j ∈ E.supply j p) ∧
    ∑ ω, x ω - ∑ ω, E.endowment ω - ∑ j, y j ∈ E.complianceRegion

/-- **Cap-and-trade quota production economies.** A quota production economy is a cap-and-trade
economy when the government firm's quota is $0$: $m^{(0)} = 0$, where $m^{(0)}$ is the negative of
the government firm's emission quota.

Source: [R. M. Anderson and H. Duanmu, *Cap-and-Trade and Carbon Tax Meet Arrow–Debreu*
(§3, Remark 3.3(i), p. 365)][anderson2025captrade]. -/
def IsCapAndTrade : Prop :=
  E.quota E.gov = 0

/-- **Global quota economies.** A quota production economy is a global quota economy when every
private firm's quota is $0$: $m^{(j)} = 0$ for every firm $j$ other than the government firm,
where $m^{(j)}$ is the negative of firm $j$'s emission quota.

Source: [R. M. Anderson and H. Duanmu, *Cap-and-Trade and Carbon Tax Meet Arrow–Debreu*
(§3, Remark 3.3(i), p. 365)][anderson2025captrade]. -/
def IsGlobalQuota : Prop :=
  ∀ j, j ≠ E.gov → E.quota j = 0

/-- **Associated unregulated economy of a quota production economy.** For a quota production
economy $\mathcal E$ with $\ell$ commodities of which the first $k$ are regulated, the associated
unregulated economy $\mathcal E'$ is the quota production economy with the same commodities,
agents, consumption sets, endowments, global preferences (hence the same preference maps), firms,
production sets and shares, but with no regulated commodity, in which the freely disposable
commodities are the first $k$ commodities together with the commodities that are freely
disposable in $\mathcal E$.

Source: [R. M. Anderson and H. Duanmu, *Cap-and-Trade and Carbon Tax Meet Arrow–Debreu*
(§3, Definition 3.4, p. 365)][anderson2025captrade]. -/
def unregulated : QuotaProductionEconomy ℓ 0 Ω J where
  regulated_le := Nat.zero_le ℓ
  consumptionSet := E.consumptionSet
  consumptionSet_nonempty := E.consumptionSet_nonempty
  isClosed_consumptionSet := E.isClosed_consumptionSet
  convex_consumptionSet := E.convex_consumptionSet
  consumptionSet_subset_nonneg := E.consumptionSet_subset_nonneg
  gov := E.gov
  productionSet := E.productionSet
  productionSet_gov := E.productionSet_gov
  productionSet_nonempty := E.productionSet_nonempty
  globalPref := E.globalPref
  globalPref_mem := E.globalPref_mem
  isOwnConsumptionPreference_prefMap := E.isOwnConsumptionPreference_prefMap
  tendstoClosed_prefMap := E.tendstoClosed_prefMap
  share := E.share
  share_nonneg := E.share_nonneg
  sum_share := E.sum_share
  endowment := E.endowment
  endowment_nonneg := E.endowment_nonneg
  quota := fun _ => 0
  quota_nonpos := fun _ => le_rfl
  disposable := {n | (n : ℕ) < k} ∪ E.disposable
  le_of_mem_disposable := fun _ _ => Nat.zero_le _

/-- **Total net emissions in a quota equilibrium equal the total quota.** In a quota production
economy with agents $\Omega$, firms $J$ and endowments $e(\omega)$, in which the first $k$ of the
$\ell$ commodities are regulated and firm $j$ holds the negative $m^{(j)}$ of its emission quota,
let $(\bar x, \bar y, \bar p)$ be a quota equilibrium. Then the regulated coordinates of the total
net emissions $\sum_j \bar y(j) + \sum_\omega e(\omega) - \sum_\omega \bar x(\omega)$ equal the
total quota $\sum_j \big(-m^{(j)}\big)$:

$$\mathrm{proj}_k\Big(\sum_j \bar y(j) + \sum_\omega e(\omega) - \sum_\omega \bar x(\omega)\Big) =
\sum_j \big(-m^{(j)}\big),$$

where $\mathrm{proj}_k(v) = (v_1, \dots, v_k)$.

Source: [R. M. Anderson and H. Duanmu, *Cap-and-Trade and Carbon Tax Meet Arrow–Debreu*
(§3, after Definition 3.5, p. 366)][anderson2025captrade]. -/
theorem IsQuotaEquilibrium.take_netEmissions {x : Ω → Fin ℓ → ℝ} {y : J → Fin ℓ → ℝ}
    {p : Fin ℓ → ℝ} (h : E.IsQuotaEquilibrium x y p) :
    Fin.take k E.regulated_le (∑ j, y j + ∑ ω, E.endowment ω - ∑ ω, x ω) = ∑ j, -E.quota j := by
  have hz := h.2.2.2.2.2.1
  have hv : ∑ j, y j + ∑ ω, E.endowment ω - ∑ ω, x ω =
      -(∑ ω, x ω - ∑ ω, E.endowment ω - ∑ j, y j) := by abel
  rw [hv, Finset.sum_neg_distrib, ← hz]
  rfl

-- A firm's supply set maximizes its profit: the value of its quota does not depend on its plan.
theorem supply_eq_setOf_profit (j : J) (p : Fin ℓ → ℝ) :
    E.supply j p = {z | z ∈ E.productionSet j ∧ ∀ w ∈ E.productionSet j,
      E.profit j p w ≤ E.profit j p z} := by
  ext z
  simp only [mem_supply, MathlibExt.Economics.Producer.IsProfitMax, profit, Set.mem_ofPred_eq,
    add_le_add_iff_right]

-- The compliance region of the associated unregulated economy: the first `k` commodities may be
-- freely disposed, and every other commodity keeps its compliance set.
theorem complianceRegion_unregulated :
    E.unregulated.complianceRegion = {v | (∀ n : Fin ℓ, (n : ℕ) < k → v n ≤ 0) ∧
      ∀ n : Fin ℓ, k ≤ (n : ℕ) → (n ∈ E.disposable → v n ≤ 0) ∧ (n ∉ E.disposable → v n = 0)} := by
  ext v
  simp only [complianceRegion, unregulated, Set.mem_ofPred_eq, Set.mem_union, zero_le, true_imp_iff,
    not_or]
  constructor
  · rintro ⟨-, h⟩
    refine ⟨fun n hn => (h n).1 (Or.inl hn), fun n hn => ⟨fun hd => (h n).1 (Or.inr hd),
      fun hd => (h n).2 ⟨by omega, hd⟩⟩⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨Subsingleton.elim _ _, fun n => ⟨?_, fun hn => (h₂ n (by omega)).2 hn.2⟩⟩
    rintro (hn | hn)
    · exact h₁ n hn
    · exact (h₂ n (E.le_of_mem_disposable n hn)).1 hn

-- The budget sets of the associated unregulated economy carry no quota income.
theorem budget_unregulated (ω : Ω) (y : J → Fin ℓ → ℝ) (p : Fin ℓ → ℝ) :
    E.unregulated.budget ω y p = MathlibExt.Economics.Consumer.budgetSet (E.consumptionSet ω) p
      (p ⬝ᵥ E.endowment ω + ∑ j, E.share ω j * (p ⬝ᵥ y j)) := by
  have h0 : ∀ q w : Fin 0 → ℝ, q ⬝ᵥ w = 0 := fun q w => by simp [dotProduct]
  simp [budget, profit, unregulated, h0]

/-- **Equilibria of the associated unregulated economy.** Let $\mathcal E$ be a quota production
economy with agents $\Omega$, consumption sets $X_\omega$, endowments $e(\omega)$, shares
$\theta_{\omega j}$, firms $J$ with production sets $Y_j$ and supply sets
$S_j(p) = \arg\max_{z \in Y_j} p \cdot z$, price set
$\Delta = \{p \in \mathbb{R}^\ell : \sum_i |p_i| = 1\}$, and $\ell$ commodities of which the first
$k$ are regulated, and let $\mathcal E'$ be its associated unregulated economy. A triple
$(\bar x, \bar y, \bar p)$ is a quota equilibrium of $\mathcal E'$ if and only if it is a
$Z$-compliant equilibrium of $\mathcal E'$: $\bar x(\omega) \in X_\omega$ for every agent,
$\bar y(j) \in Y_j$ for every firm, $\bar p \in \Delta$,

- every $\bar x(\omega)$ lies in agent $\omega$'s budget set
  $B_\omega(\bar y, \bar p) = \{z \in X_\omega : \bar p \cdot z \le \bar p \cdot e(\omega) +
  \sum_j \theta_{\omega j}\, \bar p \cdot \bar y(j)\}$ and no $v$ with
  $v \succ_{\bar x_{-\omega}, \bar y, \omega, \bar p} \bar x(\omega)$ lies in
  $B_\omega(\bar y, \bar p)$, where $\succ_{\bar x_{-\omega}, \bar y, \omega, \bar p}$ is agent
  $\omega$'s own-consumption preference given the other agents' consumption, $\bar y$ and $\bar p$;
- $\bar y(j) \in S_j(\bar p)$ for every firm $j$;
- the excess demand $v = \sum_\omega \bar x(\omega) - \sum_\omega e(\omega) - \sum_j \bar y(j)$
  lies in $Z = \mathbb{R}^k_{\le 0} \times \prod_{k < n \le \ell} Z(m)_n$: $v_n \le 0$ for
  $n \le k$, and for $k < n \le \ell$, $v_n \le 0$ if commodity $n$ is freely disposable in
  $\mathcal E$ and $v_n = 0$ otherwise.

Source: [R. M. Anderson and H. Duanmu, *Cap-and-Trade and Carbon Tax Meet Arrow–Debreu*
(§3, Definition 3.4, the budget and demand sets before Definition 3.6, and Definition 3.6,
pp. 365–367)][anderson2025captrade]. -/
theorem isQuotaEquilibrium_unregulated_iff (x : Ω → Fin ℓ → ℝ) (y : J → Fin ℓ → ℝ)
    (p : Fin ℓ → ℝ) :
    E.unregulated.IsQuotaEquilibrium x y p ↔
      x ∈ Set.univ.pi E.consumptionSet ∧ y ∈ Set.univ.pi E.productionSet ∧ p ∈ priceSet ℓ ∧
      (∀ ω, x ω ∈ MathlibExt.Economics.Consumer.budgetSet (E.consumptionSet ω) p
          (p ⬝ᵥ E.endowment ω + ∑ j, E.share ω j * (p ⬝ᵥ y j)) ∧
        ∀ v, prefMap E.consumptionSet E.globalPref ω (fun i => x i) y p v (x ω) →
          v ∉ MathlibExt.Economics.Consumer.budgetSet (E.consumptionSet ω) p
            (p ⬝ᵥ E.endowment ω + ∑ j, E.share ω j * (p ⬝ᵥ y j))) ∧
      (∀ j, y j ∈ E.supply j p) ∧
      ((∀ n : Fin ℓ, (n : ℕ) < k →
          (∑ ω, x ω - ∑ ω, E.endowment ω - ∑ j, y j) n ≤ 0) ∧
        ∀ n : Fin ℓ, k ≤ (n : ℕ) →
          (n ∈ E.disposable → (∑ ω, x ω - ∑ ω, E.endowment ω - ∑ j, y j) n ≤ 0) ∧
          (n ∉ E.disposable → (∑ ω, x ω - ∑ ω, E.endowment ω - ∑ j, y j) n = 0)) := by
  have hz := congrArg (fun S : Set (Fin ℓ → ℝ) =>
    ∑ ω, x ω - ∑ ω, E.endowment ω - ∑ j, y j ∈ S) E.complianceRegion_unregulated
  simp only [eq_iff_iff, Set.mem_ofPred_eq] at hz
  simp only [IsQuotaEquilibrium, demand, budget_unregulated, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
    exact ⟨h₁, h₂, h₃, h₄, h₅, hz.1 h₆⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
    exact ⟨h₁, h₂, h₃, h₄, h₅, hz.2 h₆⟩

end QuotaProductionEconomy

end Domains.Economics.Externalities.QuotaEquilibrium
