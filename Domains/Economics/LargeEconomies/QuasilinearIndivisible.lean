/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionDemand
public import Mathlib.Topology.Algebra.Module.Basic

/-!
# The continuum quasilinear economy with indivisible goods

A finite set `G` of indivisible goods is traded, besides a divisible numeraire, by a continuum of
agents with utility quasilinear in the numeraire. A bundle is a set of goods; an agent's type is
its utility function over bundles, given by the values of the nonempty bundles, so that the type
space is `ℝ^{2^|G| - 1}`. An economy is a supply vector `q` and a distribution `η` of types. An
allocation assigns to each type a probability distribution over bundles; it is feasible when it
is measurable and clears every market exactly. The demand of a type at prices `p` is the set of
distributions over bundles that maximize utility minus expenditure, and a competitive equilibrium
is a price vector with a feasible allocation that gives every type a distribution it demands.
Welfare is the integral of utility; an efficient allocation maximizes it among the feasible ones,
and `W*(q)` is its supremum.

## Main definitions

* `IsCompetitiveEquilibrium`: competitive equilibrium.
* `IsEfficient`: efficient allocations.
* `maxWelfare`: the maximal welfare `W*(q)`.

## Implementation notes

The probability distributions over bundles are Mathlib's `Convexity.StdSimplex ℝ (Finset G)`. The
type space `TypeSpace G` is the space of functions from the nonempty bundles to `ℝ`, with the
product topology and the Lebesgue σ-algebra, Mathlib's `NullMeasurableSpace` for Lebesgue measure.
An allocation is measurable when every weight `u ↦ x(u)(S)` is, that is, when it is measurable as a
map into `ℝ^X`. Full support of `η` is Mathlib's `MeasureTheory.Measure.IsOpenPosMeasure`.

Feasibility and welfare use Bochner integrals, and `W*(q)` is a real supremum, so Lean's
conventions apply: the integral of a non-integrable function is `0`, and `sSup` of a set that is
empty or unbounded above is `0`. Feasibility asks for measurability, and the integrand `x̃(x(u))`
is bounded, so for a finite measure `η` the integral in it is a true one. Welfare is a true
integral when, for instance, `∫ ‖u‖ dη(u)` is finite.

The definitions take every supply vector `q` and every measure `η`; the source's economies have
`q ∈ (0, 1)^G` and `η` a probability measure.

Public helpers: `TypeSpace`, `bundleValue`, `value`, `marginal`, `IsFeasible`, `demand`,
`welfare`, `measurable_bundleValue`, `value_sub_eq_sum`, `mem_demand_iff` and
`single_mem_demand_iff`.

## References

* E. M. Azevedo, E. G. Weyl and A. White, *Walrasian equilibrium in large, quasilinear markets*,
  Theoretical Economics 8 (2013), 281–290.
-/

@[expose] public section

namespace Domains.Economics.LargeEconomies

open MeasureTheory Convexity MathlibExt.GameTheory.MechanismDesign

variable {G : Type*} [Fintype G] [DecidableEq G]

/-! ### Types, bundles and distributions over bundles -/

-- The type space `U = ℝ^{2^|G| - 1}`: a type lists the values `u(S)` of the nonempty bundles `S`.
-- It carries the product topology and the Lebesgue σ-algebra.
def TypeSpace (G : Type*) [Fintype G] : Type _ := {S : Finset G // S.Nonempty} → ℝ

instance : TopologicalSpace (TypeSpace G) :=
  inferInstanceAs (TopologicalSpace ({S : Finset G // S.Nonempty} → ℝ))

instance : MeasurableSpace (TypeSpace G) :=
  inferInstanceAs (MeasurableSpace (NullMeasurableSpace ({S : Finset G // S.Nonempty} → ℝ) volume))

instance : MeasurableSingletonClass (TypeSpace G) :=
  inferInstanceAs
    (MeasurableSingletonClass (NullMeasurableSpace ({S : Finset G // S.Nonempty} → ℝ) volume))

-- Open sets are measurable: Borel sets are Lebesgue measurable.
instance : OpensMeasurableSpace (TypeSpace G) :=
  ⟨(OpensMeasurableSpace.borel_le (α := {S : Finset G // S.Nonempty} → ℝ)).trans
    le_eventuallyMeasurableSpace⟩

-- The value `u(S)` of the bundle `S` for the type `u`, with `u(∅) = 0`.
def bundleValue (u : TypeSpace G) (S : Finset G) : ℝ :=
  if h : S.Nonempty then u ⟨S, h⟩ else 0

-- The value `u(x) = ∑_S x(S) u(S)` of the distribution `x` over bundles for the type `u`.
noncomputable def value (u : TypeSpace G) (x : StdSimplex ℝ (Finset G)) : ℝ :=
  ∑ S, x.weights S * bundleValue u S

-- The vector `x̃ ∈ [0, 1]^G`: its coordinate `g` is the probability `∑_{S ∋ g} x(S)` that `x` gives
-- to bundles containing `g`.
noncomputable def marginal (x : StdSimplex ℝ (Finset G)) (g : G) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S => g ∈ S), x.weights S

/-! ### Feasibility, demand and welfare -/

-- The allocation `x` is feasible for the supply `q` and the type distribution `η`: it is
-- measurable, each weight `u ↦ x(u)(S)` being measurable, and `∫ x̃(x(u)) dη(u) = q`.
def IsFeasible (q : G → ℝ) (η : Measure (TypeSpace G))
    (x : TypeSpace G → StdSimplex ℝ (Finset G)) : Prop :=
  (∀ S, Measurable fun u => (x u).weights S) ∧ ∫ u, marginal (x u) ∂η = q

-- The demand `D(p, u)`: the distributions over bundles that maximize `u(x) - p · x̃`.
def demand (p : G → ℝ) (u : TypeSpace G) : Set (StdSimplex ℝ (Finset G)) :=
  {x | ∀ y, value u y - ∑ g, p g * marginal y g ≤ value u x - ∑ g, p g * marginal x g}

-- The welfare `W(x) = ∫ u(x(u)) dη(u)` of the allocation `x`.
noncomputable def welfare (η : Measure (TypeSpace G))
    (x : TypeSpace G → StdSimplex ℝ (Finset G)) : ℝ :=
  ∫ u, value u (x u) ∂η

/-! ### Competitive equilibrium, efficiency and maximal welfare -/

/-- **Competitive equilibrium of a continuum quasilinear economy with indivisible goods.** Let $G$
be a finite set of indivisible goods, besides a divisible numeraire. A bundle is a subset
$S \subseteq G$, and $X = 2^G$ is the finite set of bundles; $\Delta_X$ is the simplex of
probability distributions on $X$ (`Convexity.StdSimplex ℝ (Finset G)`), and for $x \in \Delta_X$,
$\tilde x \in [0, 1]^G$ is the vector whose coordinate $g$ is $\sum_{S \ni g} x(S)$. A type is a
utility function $u : X \to \mathbb{R}$ with $u(\emptyset) = 0$, measured in units of the
numeraire and given by its values at the nonempty bundles, so that the type space $U$ is
$\mathbb{R}^{2^{|G|} - 1}$, with the Lebesgue σ-algebra; it is extended linearly to $\Delta_X$ by
$u(x) = \sum_S x(S)\, u(S)$. Given a supply vector $q \in \mathbb{R}^G$ and a measure $\eta$ on
$U$, an allocation $x : U \to \Delta_X$ is feasible when it is measurable (each weight
$u \mapsto x(u)(S)$ is) and $\int_U \widetilde{x(u)}\, d\eta(u) = q$, a Bochner integral,
taken to be $0$ when $u \mapsto \widetilde{x(u)}$ is not $\eta$-integrable. The demand of the
type $u$ at the price vector $p \in \mathbb{R}^G$ is
$D(p, u) = \operatorname{arg\,max}_{x \in \Delta_X} \bigl(u(x) - p \cdot \tilde x\bigr)$. A price
vector $p$ and an allocation $x$ form a competitive equilibrium of $(q, \eta)$ when $x$ is
feasible and $x(u) \in D(p, u)$ for every type $u \in U$.

Source: introduced here, for the competitive equilibrium of E. M. Azevedo, E. G. Weyl and
A. White, "Walrasian equilibrium in large, quasilinear markets", *Theoretical Economics* 8 (2013),
281–290 (the published version, the version read), Section 3, pp. 284–285, which is stated there
for economies, with $q \in (0, 1)^G$ and $\eta$ a probability measure. -/
def IsCompetitiveEquilibrium (q : G → ℝ) (η : Measure (TypeSpace G)) (p : G → ℝ)
    (x : TypeSpace G → StdSimplex ℝ (Finset G)) : Prop :=
  IsFeasible q η x ∧ ∀ u, x u ∈ demand p u

/-- **Efficient allocations of a continuum quasilinear economy with indivisible goods.** Let $G$
be a finite set of indivisible goods, besides a divisible numeraire. A bundle is a subset
$S \subseteq G$, and $X = 2^G$ is the finite set of bundles; $\Delta_X$ is the simplex of
probability distributions on $X$ (`Convexity.StdSimplex ℝ (Finset G)`), and for $x \in \Delta_X$,
$\tilde x \in [0, 1]^G$ is the vector whose coordinate $g$ is $\sum_{S \ni g} x(S)$. A type is a
utility function $u : X \to \mathbb{R}$ with $u(\emptyset) = 0$, measured in units of the
numeraire and given by its values at the nonempty bundles, so that the type space $U$ is
$\mathbb{R}^{2^{|G|} - 1}$, with the Lebesgue σ-algebra; it is extended linearly to $\Delta_X$ by
$u(x) = \sum_S x(S)\, u(S)$. Given a supply vector $q \in \mathbb{R}^G$ and a measure $\eta$ on
$U$, an allocation $x : U \to \Delta_X$ is feasible when it is measurable (each weight
$u \mapsto x(u)(S)$ is) and $\int_U \widetilde{x(u)}\, d\eta(u) = q$, and its welfare is
$W(x) = \int_U u(x(u))\, d\eta(u)$; both are Bochner integrals, the first taken to be $0$ when
$u \mapsto \widetilde{x(u)}$ is not $\eta$-integrable and the second taken to be $0$ when
$u \mapsto u(x(u))$ is not $\eta$-integrable. A feasible allocation is efficient when no feasible
allocation has higher welfare.

Source: introduced here, for the efficient allocations of E. M. Azevedo, E. G. Weyl and
A. White, "Walrasian equilibrium in large, quasilinear markets", *Theoretical Economics* 8 (2013),
281–290 (the published version, the version read), Section 3, pp. 284–285, which is stated there
for economies, with $q \in (0, 1)^G$ and $\eta$ a probability measure. -/
def IsEfficient (q : G → ℝ) (η : Measure (TypeSpace G))
    (x : TypeSpace G → StdSimplex ℝ (Finset G)) : Prop :=
  IsFeasible q η x ∧ ∀ y, IsFeasible q η y → welfare η y ≤ welfare η x

/-- **The maximal welfare of a continuum quasilinear economy with indivisible goods.** Let $G$ be
a finite set of indivisible goods, besides a divisible numeraire. A bundle is a subset
$S \subseteq G$, and $X = 2^G$ is the finite set of bundles; $\Delta_X$ is the simplex of
probability distributions on $X$ (`Convexity.StdSimplex ℝ (Finset G)`), and for $x \in \Delta_X$,
$\tilde x \in [0, 1]^G$ is the vector whose coordinate $g$ is $\sum_{S \ni g} x(S)$. A type is a
utility function $u : X \to \mathbb{R}$ with $u(\emptyset) = 0$, measured in units of the
numeraire and given by its values at the nonempty bundles, so that the type space $U$ is
$\mathbb{R}^{2^{|G|} - 1}$, with the Lebesgue σ-algebra; it is extended linearly to $\Delta_X$ by
$u(x) = \sum_S x(S)\, u(S)$. Given a supply vector $q \in \mathbb{R}^G$ and a measure $\eta$ on
$U$, an allocation $x : U \to \Delta_X$ is feasible when it is measurable (each weight
$u \mapsto x(u)(S)$ is) and $\int_U \widetilde{x(u)}\, d\eta(u) = q$, and its welfare is
$W(x) = \int_U u(x(u))\, d\eta(u)$; both are Bochner integrals, the first taken to be $0$ when
$u \mapsto \widetilde{x(u)}$ is not $\eta$-integrable and the second taken to be $0$ when
$u \mapsto u(x(u))$ is not $\eta$-integrable. The maximal welfare $W^*(q)$ is the supremum of $W$
over the feasible allocations, taken to be $0$ when this set of values is empty or unbounded
above.

Source: introduced here, for the maximal welfare $W^*(q)$ of E. M. Azevedo, E. G. Weyl and
A. White, "Walrasian equilibrium in large, quasilinear markets", *Theoretical Economics* 8 (2013),
281–290 (the published version, the version read), Section 3, pp. 284–285, which is stated there
for economies, with $q \in (0, 1)^G$ and $\eta$ a probability measure. -/
noncomputable def maxWelfare (q : G → ℝ) (η : Measure (TypeSpace G)) : ℝ :=
  sSup (welfare η '' {x | IsFeasible q η x})

/-! ### Measurability and demand -/

-- The value of a bundle is a measurable function of the type, for the Lebesgue σ-algebra.
omit [DecidableEq G] in
theorem measurable_bundleValue (S : Finset G) :
    Measurable fun u : TypeSpace G => bundleValue u S := by
  unfold bundleValue
  by_cases h : S.Nonempty
  · simp only [h, ↓reduceDIte]
    exact (measurable_pi_apply (⟨S, h⟩ : {S : Finset G // S.Nonempty})).mono
      le_eventuallyMeasurableSpace le_rfl
  · simp only [h, ↓reduceDIte]
    exact measurable_const

-- Utility minus expenditure is the average, under `x`, of the net values `u(S) - ∑_{g ∈ S} p g`.
theorem value_sub_eq_sum (p : G → ℝ) (u : TypeSpace G) (x : StdSimplex ℝ (Finset G)) :
    value u x - ∑ g, p g * marginal x g =
      ∑ S, x.weights S * (bundleValue u S - ∑ g ∈ S, p g) := by
  have h : ∑ g, p g * marginal x g = ∑ S, x.weights S * ∑ g ∈ S, p g := by
    simp only [marginal, Finset.sum_filter, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    exact Finset.sum_congr rfl fun g _ => mul_comm _ _
  rw [value, h, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun S _ => by ring

-- A distribution is demanded exactly when it is supported on the best bundles at the prices `p`,
-- those maximizing `u(S) - ∑_{g ∈ S} p g` (`main`'s item-price demand of a combinatorial auction).
theorem mem_demand_iff {p : G → ℝ} {u : TypeSpace G} {x : StdSimplex ℝ (Finset G)} :
    x ∈ demand p u ↔ ∀ S, x.weights S ≠ 0 → S ∈ CombinatorialAuction.demand (bundleValue u) p := by
  simp only [CombinatorialAuction.demand, Set.mem_ofPred_eq]
  set n : Finset G → ℝ := fun S => bundleValue u S - ∑ g ∈ S, p g with hn
  obtain ⟨T₀, -, hT₀⟩ := Finset.exists_max_image Finset.univ n Finset.univ_nonempty
  have hsum : ∀ y : StdSimplex ℝ (Finset G), ∑ S, y.weights S = 1 := fun y => y.total_of_fintype
  have hle : ∀ y : StdSimplex ℝ (Finset G), ∑ S, y.weights S * n S ≤ n T₀ := fun y => by
    calc ∑ S, y.weights S * n S ≤ ∑ S, y.weights S * n T₀ :=
          Finset.sum_le_sum fun S _ =>
            mul_le_mul_of_nonneg_left (hT₀ S (Finset.mem_univ S)) (y.weights_nonneg S)
      _ = n T₀ := by rw [← Finset.sum_mul, hsum y, one_mul]
  have hsingle : ∑ S, (StdSimplex.single (R := ℝ) T₀).weights S * n S = n T₀ := by
    simp [StdSimplex.weights_single, Finsupp.single_apply]
  simp only [demand, Set.mem_ofPred_eq, value_sub_eq_sum]
  constructor
  · intro h S hS T
    -- The value of `x` is the maximum, and every bundle in its support is a best bundle.
    have hx : ∑ S, x.weights S * n S = n T₀ :=
      le_antisymm (hle x) (hsingle ▸ h (StdSimplex.single T₀))
    have hzero : ∑ S, x.weights S * (n T₀ - n S) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum x, one_mul, hx,
        sub_self]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun S _ =>
      mul_nonneg (x.weights_nonneg S) (sub_nonneg.2 (hT₀ S (Finset.mem_univ S)))).1 hzero S
      (Finset.mem_univ S)
    have hS' : n S = n T₀ := by
      rcases mul_eq_zero.1 hterm with h0 | h0
      · exact absurd h0 hS
      · linarith
    change n T ≤ n S
    rw [hS']
    exact hT₀ T (Finset.mem_univ T)
  · intro h y
    -- Every bundle in the support of `x` has the maximal net value.
    have hx : ∑ S, x.weights S * n S = n T₀ := by
      calc ∑ S, x.weights S * n S = ∑ S, x.weights S * n T₀ := by
            refine Finset.sum_congr rfl fun S _ => ?_
            by_cases hS : x.weights S = 0
            · rw [hS, zero_mul, zero_mul]
            · rw [le_antisymm (hT₀ S (Finset.mem_univ S)) (h S hS T₀)]
        _ = n T₀ := by rw [← Finset.sum_mul, hsum x, one_mul]
    rw [hx]
    exact hle y

-- The point mass at a bundle is demanded exactly when the bundle is a best bundle.
theorem single_mem_demand_iff {p : G → ℝ} {u : TypeSpace G} {S : Finset G} :
    StdSimplex.single S ∈ demand p u ↔ S ∈ CombinatorialAuction.demand (bundleValue u) p := by
  rw [mem_demand_iff]
  constructor
  · intro h
    exact h S (by simp [StdSimplex.weights_single])
  · intro h S' hS'
    have : S' = S := by
      by_contra hne
      exact hS' (by simp [StdSimplex.weights_single, Ne.symm hne])
    rw [this]
    exact h

end Domains.Economics.LargeEconomies
