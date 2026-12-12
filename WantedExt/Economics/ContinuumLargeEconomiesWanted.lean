/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Continuum and large economies

Statements of Aumann's core equivalence theorem and equilibrium existence theorem for atomless
continuum exchange economies, Starr's approximate equilibrium theorem for non-convex economies,
and the Bewley and Mas-Colell existence theorems for infinite-dimensional commodity spaces.

A bundle of $\ell$ commodities is a function $\mathrm{Fin}\ \ell \to \mathbb{R}$, and a strict
preference $w \succ_t z$ of trader $t$ is the proposition pref t w z.
-/

@[expose] public section

namespace WantedExt.Economics.ContinuumLargeEconomiesWanted

open MeasureTheory Topology
open scoped ENNReal

noncomputable section

/-- The consumption set $\Omega = \mathbb{R}^\ell_+$: bundles $z$ with $0 \le z_h$ for every
commodity $h$. -/
def consumptionSet (ℓ : ℕ) : Set (Fin ℓ → ℝ) := {z | ∀ h, 0 ≤ z h}

/-- The value $p \cdot z = \sum_h p_h z_h$ of the bundle $z$ at the price vector $p$. -/
def value {ℓ : ℕ} (p z : Fin ℓ → ℝ) : ℝ := ∑ h, p h * z h

/-- The budget set $B(p, w) = \{z \in \Omega \mid p \cdot z \le p \cdot w\}$ of a trader with
endowment $w$ at prices $p$. -/
def budgetSet {ℓ : ℕ} (p w : Fin ℓ → ℝ) : Set (Fin ℓ → ℝ) :=
  {z | z ∈ consumptionSet ℓ ∧ value p z ≤ value p w}

/-- A continuum exchange economy with $\ell$ commodities: a measure $\mu$ on the set $T$ of
traders, an initial endowment $e \colon T \to \mathbb{R}^\ell$ and, for each trader $t$, a strict
preference relation, where pref t w z means $w \succ_t z$. -/
structure ContinuumEconomy (T : Type*) [MeasurableSpace T] (ℓ : ℕ) where
  /-- The measure $\mu$ on the set of traders. -/
  μ : Measure T
  /-- The initial endowment $e$. -/
  endow : T → Fin ℓ → ℝ
  /-- The strict preference: pref t w z means $w \succ_t z$. -/
  pref : T → (Fin ℓ → ℝ) → (Fin ℓ → ℝ) → Prop

/-- A measure $\mu$ is atomless: every measurable $S$ with $\mu(S) > 0$ contains a measurable
$S'$ with $0 < \mu(S') < \mu(S)$. -/
def IsAtomlessMeasure {T : Type*} [MeasurableSpace T] (μ : Measure T) : Prop :=
  ∀ S, MeasurableSet S → 0 < μ S → ∃ S' ⊆ S, MeasurableSet S' ∧ 0 < μ S' ∧ μ S' < μ S

/-- **Atomless continuum exchange economy.** There is at least one commodity ($\ell \ge 1$); the
measure $\mu$ is finite, atomless and has $\mu(T) > 0$; the endowment takes values in $\Omega$
and is integrable; and for any two measurable maps $x, y \colon T \to \Omega$ the set
$\{t \in T \mid x(t) \succ_t y(t)\}$ is measurable. -/
def IsAtomlessContinuumEconomy {T : Type*} [MeasurableSpace T] {ℓ : ℕ}
    (E : ContinuumEconomy T ℓ) : Prop :=
  0 < ℓ ∧ IsFiniteMeasure E.μ ∧ 0 < E.μ Set.univ ∧ IsAtomlessMeasure E.μ ∧
    (∀ t, E.endow t ∈ consumptionSet ℓ) ∧ (∀ h, Integrable (fun t => E.endow t h) E.μ) ∧
    ∀ x y : T → Fin ℓ → ℝ, Measurable x → Measurable y → (∀ t, x t ∈ consumptionSet ℓ) →
      (∀ t, y t ∈ consumptionSet ℓ) → MeasurableSet {t | E.pref t (x t) (y t)}

/-- An allocation: an integrable map $x \colon T \to \Omega$, with $x(t) \in \Omega$ for every
trader $t$, such that $\int_T x \, d\mu = \int_T e \, d\mu$ (coordinatewise). -/
def IsAllocation {T : Type*} [MeasurableSpace T] {ℓ : ℕ} (E : ContinuumEconomy T ℓ)
    (x : T → Fin ℓ → ℝ) : Prop :=
  (∀ t, x t ∈ consumptionSet ℓ) ∧ (∀ h, Integrable (fun t => x t h) E.μ) ∧
    ∀ h, ∫ t, x t h ∂E.μ = ∫ t, E.endow t h ∂E.μ

/-- The coalition $S$ (measurable, $\mu(S) > 0$) blocks $x$: some integrable $y$ with values in
$\Omega$ on $S$ has $\int_S y \, d\mu = \int_S e \, d\mu$ and $y(t) \succ_t x(t)$ for
$\mu$-almost every $t \in S$. -/
def Blocks {T : Type*} [MeasurableSpace T] {ℓ : ℕ} (E : ContinuumEconomy T ℓ) (S : Set T)
    (x : T → Fin ℓ → ℝ) : Prop :=
  MeasurableSet S ∧ 0 < E.μ S ∧ ∃ y : T → Fin ℓ → ℝ, (∀ t ∈ S, y t ∈ consumptionSet ℓ) ∧
    (∀ h, Integrable (fun t => y t h) (E.μ.restrict S)) ∧
    (∀ h, ∫ t, y t h ∂(E.μ.restrict S) = ∫ t, E.endow t h ∂(E.μ.restrict S)) ∧
    ∀ᵐ t ∂E.μ, t ∈ S → E.pref t (y t) (x t)

/-- The core: allocations that no coalition blocks. -/
def IsInCore {T : Type*} [MeasurableSpace T] {ℓ : ℕ} (E : ContinuumEconomy T ℓ)
    (x : T → Fin ℓ → ℝ) : Prop :=
  IsAllocation E x ∧ ∀ S, ¬ Blocks E S x

/-- A competitive equilibrium $(p, x)$: $p \ne 0$, $x$ is an allocation, and for $\mu$-almost
every $t$ the bundle $x(t)$ lies in $B_t(p)$ and no $z \in B_t(p)$ has $z \succ_t x(t)$. -/
def IsCompetitiveEquilibrium {T : Type*} [MeasurableSpace T] {ℓ : ℕ}
    (E : ContinuumEconomy T ℓ) (p : Fin ℓ → ℝ) (x : T → Fin ℓ → ℝ) : Prop :=
  p ≠ 0 ∧ IsAllocation E x ∧ ∀ᵐ t ∂E.μ, x t ∈ budgetSet p (E.endow t) ∧
    ∀ z ∈ budgetSet p (E.endow t), ¬ E.pref t z (x t)

/-- A competitive allocation: $(p, x)$ is a competitive equilibrium for some price $p$. -/
def IsCompetitiveAllocation {T : Type*} [MeasurableSpace T] {ℓ : ℕ}
    (E : ContinuumEconomy T ℓ) (x : T → Fin ℓ → ℝ) : Prop :=
  ∃ p, IsCompetitiveEquilibrium E p x

/-- (A0) Ordering: each $\succ_t$ is, on $\Omega$, the strict part of a complete and transitive
relation $\succsim_t$ on $\Omega$. -/
def IsOrdered {T : Type*} [MeasurableSpace T] {ℓ : ℕ} (E : ContinuumEconomy T ℓ) : Prop :=
  ∀ t, ∃ R : (Fin ℓ → ℝ) → (Fin ℓ → ℝ) → Prop,
    (∀ w ∈ consumptionSet ℓ, ∀ z ∈ consumptionSet ℓ, R w z ∨ R z w) ∧
    (∀ a ∈ consumptionSet ℓ, ∀ b ∈ consumptionSet ℓ, ∀ c ∈ consumptionSet ℓ,
      R a b → R b c → R a c) ∧
    ∀ w ∈ consumptionSet ℓ, ∀ z ∈ consumptionSet ℓ, (E.pref t w z ↔ R w z ∧ ¬ R z w)

/-- (A1) Aggregate positivity: $\int_T e \, d\mu \gg 0$. -/
def AggregatePositive {T : Type*} [MeasurableSpace T] {ℓ : ℕ} (E : ContinuumEconomy T ℓ) :
    Prop :=
  ∀ h, 0 < ∫ t, E.endow t h ∂E.μ

/-- (A2) Continuity: for all $t$ and $z \in \Omega$, the sets $\{w \in \Omega \mid w \succ_t z\}$
and $\{w \in \Omega \mid z \succ_t w\}$ are open in $\Omega$. -/
def IsContinuousPref {T : Type*} [MeasurableSpace T] {ℓ : ℕ} (E : ContinuumEconomy T ℓ) :
    Prop :=
  ∀ t, ∀ z ∈ consumptionSet ℓ,
    (∃ U, IsOpen U ∧ U ∩ consumptionSet ℓ = {w | w ∈ consumptionSet ℓ ∧ E.pref t w z}) ∧
    ∃ U, IsOpen U ∧ U ∩ consumptionSet ℓ = {w | w ∈ consumptionSet ℓ ∧ E.pref t z w}

/-- (A3) Strict monotonicity: $w, z \in \Omega$, $w \ge z$ and $w \ne z$ give $w \succ_t z$. -/
def IsStrictlyMonotone {T : Type*} [MeasurableSpace T] {ℓ : ℕ} (E : ContinuumEconomy T ℓ) :
    Prop :=
  ∀ t, ∀ w ∈ consumptionSet ℓ, ∀ z ∈ consumptionSet ℓ, (∀ h, z h ≤ w h) → w ≠ z →
    E.pref t w z

/-- (A4) Joint measurability: $\{(t, w, z) \in T \times \Omega \times \Omega \mid w \succ_t z\}$
is measurable for the product $\sigma$-algebra. -/
def IsJointlyMeasurable {T : Type*} [MeasurableSpace T] {ℓ : ℕ} (E : ContinuumEconomy T ℓ) :
    Prop :=
  MeasurableSet {q : T × (Fin ℓ → ℝ) × (Fin ℓ → ℝ) |
    q.2.1 ∈ consumptionSet ℓ ∧ q.2.2 ∈ consumptionSet ℓ ∧ E.pref q.1 q.2.1 q.2.2}

/-- **Aumann's Core Equivalence Theorem.** In an atomless continuum exchange economy satisfying
(A0)–(A3), $\operatorname{Core}(\mathcal{E})$ is the set of competitive allocations, and every
competitive equilibrium price $p$ satisfies $p \gg 0$. No convexity is assumed.

Source: R. J. Aumann, "Markets with a Continuum of Traders", Econometrica 32 (1964) 39–50,
https://doi.org/10.2307/1913732. -/
theorem_wanted aumann_core_eq_competitive {T : Type*} [MeasurableSpace T] {ℓ : ℕ}
    (E : ContinuumEconomy T ℓ) (hE : IsAtomlessContinuumEconomy E) (h0 : IsOrdered E)
    (h1 : AggregatePositive E) (h2 : IsContinuousPref E) (h3 : IsStrictlyMonotone E) :
    (∀ x, IsInCore E x ↔ IsCompetitiveAllocation E x) ∧
      ∀ p x, IsCompetitiveEquilibrium E p x → ∀ h, 0 < p h

/-- **Aumann's Equilibrium Existence Theorem for a Continuum of Traders.** An atomless continuum
exchange economy satisfying (A0)–(A4) has a competitive equilibrium $(p, x)$, and every
competitive equilibrium price satisfies $p \gg 0$. Preferences need not be convex.

Source: R. J. Aumann, "Existence of Competitive Equilibria in Markets with a Continuum of
Traders", Econometrica 34 (1966) 1–17, https://doi.org/10.2307/1909854. -/
theorem_wanted aumann_exists_competitiveEquilibrium {T : Type*} [MeasurableSpace T] {ℓ : ℕ}
    (E : ContinuumEconomy T ℓ) (hE : IsAtomlessContinuumEconomy E) (h0 : IsOrdered E)
    (h1 : AggregatePositive E) (h2 : IsContinuousPref E) (h3 : IsStrictlyMonotone E)
    (h4 : IsJointlyMeasurable E) :
    (∃ p x, IsCompetitiveEquilibrium E p x) ∧
      ∀ p x, IsCompetitiveEquilibrium E p x → ∀ h, 0 < p h

/-- The demand set at prices $p$ of a consumer with endowment $w$ and weak preference $R$ (where
$R\,a\,b$ means $a \succsim b$): the $R$-best bundles of the budget set $B(p, w)$. -/
def demandSet {ℓ : ℕ} (R : (Fin ℓ → ℝ) → (Fin ℓ → ℝ) → Prop) (p w : Fin ℓ → ℝ) :
    Set (Fin ℓ → ℝ) :=
  {z | z ∈ budgetSet p w ∧ ∀ z' ∈ budgetSet p w, R z z'}

/-- A weak preference $R$ on $\Omega$ that is complete, transitive, continuous (its upper and
lower contour sets are closed in $\Omega$) and strictly monotone ($w \ge z$, $w \ne z$ give
$w \succ z$). -/
def IsRegularPreference {ℓ : ℕ} (R : (Fin ℓ → ℝ) → (Fin ℓ → ℝ) → Prop) : Prop :=
  (∀ w ∈ consumptionSet ℓ, ∀ z ∈ consumptionSet ℓ, R w z ∨ R z w) ∧
    (∀ a ∈ consumptionSet ℓ, ∀ b ∈ consumptionSet ℓ, ∀ c ∈ consumptionSet ℓ,
      R a b → R b c → R a c) ∧
    (∀ z ∈ consumptionSet ℓ,
      ∃ F, IsClosed F ∧ F ∩ consumptionSet ℓ = {w | w ∈ consumptionSet ℓ ∧ R w z}) ∧
    (∀ z ∈ consumptionSet ℓ,
      ∃ F, IsClosed F ∧ F ∩ consumptionSet ℓ = {w | w ∈ consumptionSet ℓ ∧ R z w}) ∧
    ∀ w ∈ consumptionSet ℓ, ∀ z ∈ consumptionSet ℓ, (∀ h, z h ≤ w h) → w ≠ z →
      R w z ∧ ¬ R z w

/-- **Starr's Approximate Equilibrium Theorem for Non-Convex Economies.** Let $m$ consumers with
endowments $\omega_i \in \mathbb{R}^\ell_+$ have nonempty compact demand sets
$D_i \subseteq \mathbb{R}^\ell_+$ at a fixed price, not necessarily convex, and suppose
$0 \in \sum_i (\operatorname{conv} D_i - \omega_i)$. Then:

1. (Shapley–Folkman) there are $y_i \in \operatorname{conv} D_i$ with
   $\sum_i y_i = \sum_i \omega_i$ and $y_i \in D_i$ outside a set of at most $\min(\ell, m)$
   indices;
2. (Shapley–Folkman–Starr) if each $D_i$ lies in a closed Euclidean ball of radius $L \ge 0$
   with center $c_i$, there are $x_i \in D_i$ with
   $\lVert \sum_i x_i - \sum_i \omega_i \rVert^2 \le \min(\ell, m) L^2$, so for $m \ge 1$ the
   per-trader excess demand $(\sum_i x_i - \sum_i \omega_i) / m$ has squared norm at most
   $\ell L^2 / m^2$.

Moreover, for continuous, complete, transitive, strictly monotone preferences and
$\sum_i \omega_i \gg 0$, some price $p \gg 0$ is an equilibrium price of the convexified
economy: $0 \in \sum_i (\operatorname{conv} D_i(p) - \omega_i)$.

Source: R. M. Starr, "Quasi-Equilibria in Markets with Non-Convex Preferences", Econometrica 37
(1969) 25–38, https://doi.org/10.2307/1909201. -/
theorem_wanted starr_approximate_equilibrium_nonconvex {ℓ m : ℕ} :
    (∀ (ω : Fin m → Fin ℓ → ℝ) (D : Fin m → Set (Fin ℓ → ℝ)),
      (∀ i, ω i ∈ consumptionSet ℓ) → (∀ i, (D i).Nonempty) → (∀ i, IsCompact (D i)) →
      (∀ i, D i ⊆ consumptionSet ℓ) →
      (∃ y : Fin m → Fin ℓ → ℝ, (∀ i, y i ∈ convexHull ℝ (D i)) ∧ ∑ i, y i = ∑ i, ω i) →
      (∃ y : Fin m → Fin ℓ → ℝ, (∀ i, y i ∈ convexHull ℝ (D i)) ∧ ∑ i, y i = ∑ i, ω i ∧
        ∃ s : Finset (Fin m), s.card ≤ min ℓ m ∧ ∀ i ∉ s, y i ∈ D i) ∧
      ∀ (L : ℝ) (c : Fin m → Fin ℓ → ℝ), 0 ≤ L →
        (∀ i, ∀ z ∈ D i, ∑ h, (z h - c i h) ^ 2 ≤ L ^ 2) →
        ∃ x : Fin m → Fin ℓ → ℝ, (∀ i, x i ∈ D i) ∧
          ∑ h, (∑ i, x i h - ∑ i, ω i h) ^ 2 ≤ ((min ℓ m : ℕ) : ℝ) * L ^ 2 ∧
          (0 < m → ∑ h, ((∑ i, x i h - ∑ i, ω i h) / m) ^ 2 ≤ (ℓ : ℝ) * L ^ 2 / (m : ℝ) ^ 2)) ∧
    ∀ (R : Fin m → (Fin ℓ → ℝ) → (Fin ℓ → ℝ) → Prop) (ω : Fin m → Fin ℓ → ℝ),
      (∀ i, IsRegularPreference (R i)) → (∀ i, ω i ∈ consumptionSet ℓ) →
      (∀ h, 0 < ∑ i, ω i h) →
      ∃ p : Fin ℓ → ℝ, (∀ h, 0 < p h) ∧ ∃ y : Fin m → Fin ℓ → ℝ,
        (∀ i, y i ∈ convexHull ℝ (demandSet (R i) p (ω i))) ∧ ∑ i, y i = ∑ i, ω i

/-- The bundle $x \in L^\infty$ is nonnegative almost everywhere. -/
def IsLinftyNonneg {M : Type*} [MeasurableSpace M] {ν : Measure M} (x : Lp ℝ ∞ ν) : Prop :=
  ∀ᵐ t ∂ν, 0 ≤ x t

/-- The pairing $\langle p, x \rangle = \int_M p \, x \, d\nu$ of $p \in L^1$ and
$x \in L^\infty$. -/
def pairing {M : Type*} [MeasurableSpace M] {ν : Measure M} (p : Lp ℝ 1 ν) (x : Lp ℝ ∞ ν) :
    ℝ :=
  ∫ t, p t * x t ∂ν

/-- The weak topology $\sigma(L^1, L^\infty)$ on $L^1$: the coarsest topology making every
$p \mapsto \langle p, x \rangle$ continuous. -/
@[instance_reducible]
def weakL1Topology {M : Type*} [MeasurableSpace M] (ν : Measure M) :
    TopologicalSpace (Lp ℝ 1 ν) :=
  TopologicalSpace.induced (fun p (x : Lp ℝ ∞ ν) => pairing p x) inferInstance

/-- A set $C \subseteq L^\infty_+$ is closed in $L^\infty_+$ for the Mackey topology
$\tau(L^\infty, L^1)$, described (Mackey–Arens) as the topology of uniform convergence on
$\sigma(L^1, L^\infty)$-compact subsets $K$ of $L^1$: every $x \in L^\infty_+ \setminus C$ has a
neighborhood $\{y \mid \sup_{g \in K} |\langle g, y - x \rangle| < \varepsilon\}$ disjoint
from $C$. -/
def IsMackeyClosedInNonneg {M : Type*} [MeasurableSpace M] (ν : Measure M)
    (C : Set (Lp ℝ ∞ ν)) : Prop :=
  C ⊆ {y | IsLinftyNonneg y} ∧ ∀ x : Lp ℝ ∞ ν, IsLinftyNonneg x → x ∉ C →
    ∃ K : Set (Lp ℝ 1 ν), @IsCompact _ (weakL1Topology ν) K ∧ ∃ ε > 0,
      ∀ y ∈ C, ∃ g ∈ K, ε ≤ |pairing g (y - x)|

/-- The lattice conditions making a topological vector space $L$ with a lattice order a
topological vector lattice: the order is
translation invariant and preserved by nonnegative scalars, and $0$ has a base of solid
neighborhoods ($|y| \le |x|$ and $x \in V$ give $y \in V$, with $|x| = x \sqcup -x$). -/
def IsTopologicalVectorLattice (L : Type*) [AddCommGroup L] [Module ℝ L] [Lattice L]
    [TopologicalSpace L] : Prop :=
  (∀ x y z : L, x ≤ y → x + z ≤ y + z) ∧
    (∀ (c : ℝ) (x y : L), 0 ≤ c → x ≤ y → c • x ≤ c • y) ∧
    ∀ U ∈ 𝓝 (0 : L), ∃ V ∈ 𝓝 (0 : L), V ⊆ U ∧ ∀ x ∈ V, ∀ y : L, y ⊔ -y ≤ x ⊔ -x → y ∈ V

/-- The weak topology $\sigma(L, L')$ on $L$, for the continuous dual $L'$. -/
@[instance_reducible]
def weakDualTopology (L : Type*) [AddCommGroup L] [Module ℝ L] [TopologicalSpace L] :
    TopologicalSpace L :=
  TopologicalSpace.induced (fun x (f : L →L[ℝ] ℝ) => f x) inferInstance

/-- **Bewley–Mas-Colell Equilibrium Existence in Infinite-Dimensional Commodity Spaces.**

Theorem 1 (Bewley). On a finite nonzero measure space, consider consumers with consumption set
$L^\infty_+$, endowments $\omega_i$ and complete transitive weak preferences $R_i$ on
$L^\infty_+$ with (B1) convex upper contour sets, (B2) upper and lower contour sets closed in
$L^\infty_+$ for the Mackey topology $\tau(L^\infty, L^1)$, (B3) $x + z \succ_i x$ for
$z \ge 0$, $z \ne 0$, (B4) $\omega_i \ge \varepsilon$ a.e. for some $\varepsilon > 0$. Then
there are $p \in L^1$, $p \ge 0$, $p \ne 0$, and $x_i \in L^\infty_+$ with
$\sum_i x_i = \sum_i \omega_i$ such that each $x_i$ is $R_i$-maximal on
$\{y \in L^\infty_+ \mid \langle p, y \rangle \le \langle p, \omega_i \rangle\}$.

Theorem 2 (Mas-Colell). In a Hausdorff locally convex topological vector lattice $L$, consider
consumers with consumption set $L_+$, endowments $\omega_i$ and complete transitive weak
preferences with (M1) convex upper contour sets and $x + z \succsim_i x$, (M2) upper contour
sets $\sigma(L, L')$-closed and lower contour sets $\tau$-closed, (M3) uniform properness with
$v \in L_+$ and a $\tau$-neighborhood $V$ of $0$, (M4) $\omega = \sum_i \omega_i > 0$, (M5)
$[0, \omega]$ $\sigma(L, L')$-compact. Then there are $p \in L'$, $p \ne 0$, $p \ge 0$ on $L_+$,
and $x_i \in L_+$ with $\sum_i x_i = \omega$ forming a quasi-equilibrium:
$p(x_i) = p(\omega_i)$ and $p(y) \ge p(\omega_i)$ whenever $y \in L_+$, $y \succsim_i x_i$.

Sources: T. F. Bewley, "Existence of equilibria in economies with infinitely many commodities",
J. Econom. Theory 4 (1972) 514–540, https://doi.org/10.1016/0022-0531(72)90136-6;
A. Mas-Colell, "The Price Equilibrium Existence Problem in Topological Vector Lattices",
Econometrica 54 (1986) 1039–1053, https://doi.org/10.2307/1912321. -/
theorem_wanted bewley_masColell_exists_equilibrium {M : Type*} [MeasurableSpace M]
    (ν : Measure M) [IsFiniteMeasure ν] (L : Type*) [AddCommGroup L] [Module ℝ L] [Lattice L]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L]
    [LocallyConvexSpace ℝ L] [T2Space L] :
    (ν ≠ 0 → ∀ (n : ℕ) (ω : Fin n → Lp ℝ ∞ ν) (R : Fin n → Lp ℝ ∞ ν → Lp ℝ ∞ ν → Prop),
      (∀ i, IsLinftyNonneg (ω i)) →
      (∀ i a b, IsLinftyNonneg a → IsLinftyNonneg b → R i a b ∨ R i b a) →
      (∀ i a b c, IsLinftyNonneg a → IsLinftyNonneg b → IsLinftyNonneg c →
        R i a b → R i b c → R i a c) →
      (∀ i x, IsLinftyNonneg x → Convex ℝ {y | IsLinftyNonneg y ∧ R i y x}) →
      (∀ i x, IsLinftyNonneg x → IsMackeyClosedInNonneg ν {y | IsLinftyNonneg y ∧ R i y x} ∧
        IsMackeyClosedInNonneg ν {y | IsLinftyNonneg y ∧ R i x y}) →
      (∀ i x z, IsLinftyNonneg x → IsLinftyNonneg z → z ≠ 0 →
        R i (x + z) x ∧ ¬ R i x (x + z)) →
      (∀ i, ∃ ε > (0 : ℝ), ∀ᵐ t ∂ν, ε ≤ ω i t) →
      ∃ p : Lp ℝ 1 ν, (∀ᵐ t ∂ν, 0 ≤ p t) ∧ p ≠ 0 ∧ ∃ x : Fin n → Lp ℝ ∞ ν,
        (∀ i, IsLinftyNonneg (x i)) ∧ ∑ i, x i = ∑ i, ω i ∧
        ∀ i, pairing p (x i) ≤ pairing p (ω i) ∧
          ∀ y, IsLinftyNonneg y → pairing p y ≤ pairing p (ω i) → R i (x i) y) ∧
    (IsTopologicalVectorLattice L → ∀ (n : ℕ) (ω : Fin n → L) (R : Fin n → L → L → Prop),
      (∀ i, 0 ≤ ω i) →
      (∀ i (a b : L), 0 ≤ a → 0 ≤ b → R i a b ∨ R i b a) →
      (∀ i (a b c : L), 0 ≤ a → 0 ≤ b → 0 ≤ c → R i a b → R i b c → R i a c) →
      (∀ i (x : L), 0 ≤ x → Convex ℝ {y : L | 0 ≤ y ∧ R i y x}) →
      (∀ i (x z : L), 0 ≤ x → 0 ≤ z → R i (x + z) x) →
      (∀ i (x : L), 0 ≤ x → @IsClosed L (weakDualTopology L) {y | 0 ≤ y ∧ R i y x} ∧
        IsClosed {y : L | 0 ≤ y ∧ R i x y}) →
      (∃ v : L, 0 ≤ v ∧ ∃ V ∈ 𝓝 (0 : L), ∀ i (x : L), 0 ≤ x → ∀ α : ℝ, 0 < α →
        ∀ z ∈ V, 0 ≤ x - α • v + α • z → ¬ R i (x - α • v + α • z) x) →
      0 ≤ ∑ i, ω i → ∑ i, ω i ≠ 0 →
      @IsCompact L (weakDualTopology L) (Set.Icc 0 (∑ i, ω i)) →
      ∃ p : L →L[ℝ] ℝ, p ≠ 0 ∧ (∀ x, 0 ≤ x → 0 ≤ p x) ∧ ∃ x : Fin n → L,
        (∀ i, 0 ≤ x i) ∧ ∑ i, x i = ∑ i, ω i ∧
        ∀ i, p (x i) = p (ω i) ∧ ∀ y, 0 ≤ y → R i y (x i) → p (ω i) ≤ p y)

end

end WantedExt.Economics.ContinuumLargeEconomiesWanted
