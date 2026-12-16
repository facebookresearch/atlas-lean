/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Differential information economies

Podczeck and Yannelis's exchange economies with differential information: finitely many agents,
each with a private information partition of a finite set of states, a consumption set of
nonnegative state-contingent bundles in `E ^ Ω` that are constant on each part of its partition, a
strict preference correspondence and an endowment. The structure `DifferentialInformationEconomy`
records feasibility, individual rationality, Pareto optimality, quasi-equilibria, their
nontriviality and equilibria, each with its characterization.

`Domains.Economics.Exchange.DifferentialInformation.differentialInformationEconomy d` builds that
structure for any economy data `d`, over any real vector space `E` with a partial order and a
topology. The wanted definition
`WantedExt.Economics.DifferentialInformationEconomyWanted.differentialInformationEconomy` also takes
`hE : OrderedHausdorffLCS E`, the source's assumption on the commodity space, and is that
construction: `hE` does not enter it.

## References

- [K. Podczeck and N. C. Yannelis, *Equilibrium theory with asymmetric information and with
  infinitely many commodities* (§§2–3)][podczeck2008equilibrium]
-/

@[expose] public section

open scoped BigOperators

namespace WantedExt.Economics.DifferentialInformationEconomyWanted

-- The source's assumptions on the commodity space: an ordered Hausdorff locally convex space.
@[nolint docBlame]
structure OrderedHausdorffLCS (E : Type*) [AddCommGroup E] [Module ℝ E]
    [PartialOrder E] [TopologicalSpace E] : Prop where
  add_le_add_left : ∀ a b : E, a ≤ b → ∀ c : E, c + a ≤ c + b
  smul_mono : ∀ (c : ℝ) (a b : E), 0 ≤ c → a ≤ b → c • a ≤ c • b
  continuous_add : ContinuousAdd E
  continuous_smul : ContinuousSMul ℝ E
  isT2 : T2Space E
  locallyConvex : LocallyConvexSpace ℝ E
  positive_cone_closed : IsClosed {x : E | 0 ≤ x}

-- `x` is constant on each part of the partition `P` of the states.
@[nolint docBlame]
def IsInfoMeasurable (Ω : Type*) [Fintype Ω] [DecidableEq Ω] {E : Type*}
    (P : Finpartition (Finset.univ : Finset Ω)) (x : Ω → E) : Prop :=
  ∀ s s', (∃ C ∈ P.parts, s ∈ C ∧ s' ∈ C) → x s = x s'

-- The consumption set of agent `i`: the nonnegative `info i`-measurable bundles.
@[nolint docBlame]
def consumptionSet (E : Type*) (Ω : Type*) [AddCommGroup E] [PartialOrder E]
    [Fintype Ω] [DecidableEq Ω] {n : ℕ}
    (info : Fin n → Finpartition (Finset.univ : Finset Ω)) (i : Fin n) :
    Set (Ω → E) :=
  {x | 0 ≤ x ∧ IsInfoMeasurable Ω (info i) x}

-- The data of an economy: information partitions, preferences and endowments of `n ≥ 1` agents.
@[nolint docBlame]
structure EconomyData (E : Type*) (Ω : Type*) [AddCommGroup E] [Module ℝ E]
    [PartialOrder E] [TopologicalSpace E] [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (n : ℕ) where
  info : Fin n → Finpartition (Finset.univ : Finset Ω)
  pref : ∀ i, ↥(consumptionSet E Ω info i) → Set ↥(consumptionSet E Ω info i)
  endow : Fin n → (Ω → E)
  endow_mem : ∀ i, endow i ∈ consumptionSet E Ω info i
  total_nonzero : ∑ i, endow i ≠ 0
  agents_nonempty : 1 ≤ n

attribute [nolint docBlame] EconomyData.info EconomyData.pref EconomyData.endow

-- An allocation: a bundle in each agent's consumption set.
@[nolint docBlame]
abbrev Allocation (E : Type*) (Ω : Type*) [AddCommGroup E] [Module ℝ E]
    [PartialOrder E] [TopologicalSpace E] [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {n : ℕ} (d : EconomyData E Ω n) :=
  ∀ i, ↥(consumptionSet E Ω d.info i)

-- The notions of the economy `d`, each with its characterization.
@[nolint docBlame]
structure DifferentialInformationEconomy (E : Type*) (Ω : Type*) [AddCommGroup E]
    [Module ℝ E] [PartialOrder E] [TopologicalSpace E] [Fintype Ω] [DecidableEq Ω]
    [Nonempty Ω] (n : ℕ) (d : EconomyData E Ω n) where
  IsFeasible : Allocation E Ω d → Prop
  IsFeasible_iff : ∀ x, IsFeasible x ↔ (∑ i, (x i : Ω → E)) = ∑ i, d.endow i
  IsIndividuallyRational : Allocation E Ω d → Prop
  IsIndividuallyRational_iff : ∀ x, IsIndividuallyRational x ↔
    ∀ i, (⟨d.endow i, d.endow_mem i⟩ : ↥(consumptionSet E Ω d.info i)) ∉ d.pref i (x i)
  IsParetoOptimal : Allocation E Ω d → Prop
  IsParetoOptimal_iff : ∀ x, IsParetoOptimal x ↔
    IsFeasible x ∧ ¬∃ x' : Allocation E Ω d, IsFeasible x' ∧ ∀ i, x' i ∈ d.pref i (x i)
  IsQuasiEquilibrium : (Allocation E Ω d × ((Ω → E) →L[ℝ] ℝ)) → Prop
  IsQuasiEquilibrium_iff : ∀ x p, IsQuasiEquilibrium (x, p) ↔
    IsFeasible x ∧ p ≠ 0 ∧
    (∀ i, p (x i : Ω → E) ≤ p (d.endow i)) ∧
    ∀ i, ∀ y ∈ d.pref i (x i), p (d.endow i) ≤ p (y : Ω → E)
  IsNontrivial : (Allocation E Ω d × ((Ω → E) →L[ℝ] ℝ)) → Prop
  IsNontrivial_iff : ∀ x p, IsNontrivial (x, p) ↔
    IsQuasiEquilibrium (x, p) ∧
    ∃ i, ∃ y ∈ consumptionSet E Ω d.info i, p y < p (d.endow i)
  IsEquilibrium : (Allocation E Ω d × ((Ω → E) →L[ℝ] ℝ)) → Prop
  IsEquilibrium_iff : ∀ x p, IsEquilibrium (x, p) ↔
    IsQuasiEquilibrium (x, p) ∧
    ∀ i, ∀ y ∈ d.pref i (x i), p (d.endow i) < p (y : Ω → E)

attribute [nolint docBlame] DifferentialInformationEconomy.IsFeasible
  DifferentialInformationEconomy.IsIndividuallyRational
  DifferentialInformationEconomy.IsParetoOptimal DifferentialInformationEconomy.IsQuasiEquilibrium
  DifferentialInformationEconomy.IsNontrivial DifferentialInformationEconomy.IsEquilibrium

end WantedExt.Economics.DifferentialInformationEconomyWanted

namespace Domains.Economics.Exchange.DifferentialInformation

open WantedExt.Economics.DifferentialInformationEconomyWanted

/-- **Differential information economies over any commodity space.**
Let $E$ be a real vector space with a partial order and a topology, let $\Omega$ be a nonempty
finite set of states of nature, and give $E^\Omega$ the pointwise order and the product topology.
Let $n \ge 1$ agents be numbered $0, \dots, n - 1$. The economy $d$ gives each agent $i$ a
partition $H_i$ of $\Omega$, its private information; a strict preference $P_i$, which assigns to
each bundle $x$ of the consumption set
$X_i = \{x \in E^\Omega : x \ge 0 \text{ and } x \text{ is constant on each part of } H_i\}$ a
subset $P_i(x)$ of $X_i$; and an endowment $w_i \in X_i$, with $\sum_i w_i \ne 0$. An allocation is
a family $(x_i)$ with $x_i \in X_i$ for every $i$. The construction gives the economy's notions:

* an allocation is feasible when $\sum_i x_i = \sum_i w_i$, with no free disposal;
* it is individually rational when $w_i \notin P_i(x_i)$ for every $i$;
* it is Pareto optimal, relative to the partitions $H_i$, when it is feasible and no other feasible
  allocation $(x'_i)$ gives every agent $i$ a bundle $x'_i \in P_i(x_i)$;
* a pair of an allocation $(x_i)$ and a continuous linear map $p : E^\Omega \to \mathbb R$ is a
  quasi-equilibrium when the allocation is feasible, $p \ne 0$, and every agent $i$ has
  $p(x_i) \le p(w_i)$ and $p(w_i) \le p(y)$ for all $y \in P_i(x_i)$; the price need not be
  positive;
* a quasi-equilibrium is nontrivial when some agent $i$ has a bundle $y \in X_i$ with
  $p(y) < p(w_i)$, which, as $w_i \in X_i$, says that $p(w_i)$ exceeds the infimum of $p$ on $X_i$;
* it is an equilibrium when $p(w_i) < p(y)$ for every agent $i$ and every $y \in P_i(x_i)$.

No property of the order or the topology of $E$ is assumed.

Source: [K. Podczeck and N. C. Yannelis, *Equilibrium theory with asymmetric information and with
infinitely many commodities* (§2, pp. 154–155, and §3, p. 155)][podczeck2008equilibrium], stated
there for an ordered Hausdorff locally convex space $E$ and agents numbered $1, \dots, n$. -/
def differentialInformationEconomy {E Ω : Type*} [AddCommGroup E] [Module ℝ E] [PartialOrder E]
    [TopologicalSpace E] [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {n : ℕ}
    (d : EconomyData E Ω n) : DifferentialInformationEconomy E Ω n d where
  IsFeasible x := (∑ i, (x i : Ω → E)) = ∑ i, d.endow i
  IsFeasible_iff _ := Iff.rfl
  IsIndividuallyRational x :=
    ∀ i, (⟨d.endow i, d.endow_mem i⟩ : ↥(consumptionSet E Ω d.info i)) ∉ d.pref i (x i)
  IsIndividuallyRational_iff _ := Iff.rfl
  IsParetoOptimal x := (∑ i, (x i : Ω → E)) = ∑ i, d.endow i ∧
    ¬∃ x' : Allocation E Ω d,
      (∑ i, (x' i : Ω → E)) = ∑ i, d.endow i ∧ ∀ i, x' i ∈ d.pref i (x i)
  IsParetoOptimal_iff _ := Iff.rfl
  IsQuasiEquilibrium xp := (∑ i, (xp.1 i : Ω → E)) = ∑ i, d.endow i ∧ xp.2 ≠ 0 ∧
    (∀ i, xp.2 (xp.1 i : Ω → E) ≤ xp.2 (d.endow i)) ∧
    ∀ i, ∀ y ∈ d.pref i (xp.1 i), xp.2 (d.endow i) ≤ xp.2 (y : Ω → E)
  IsQuasiEquilibrium_iff _ _ := Iff.rfl
  IsNontrivial xp := ((∑ i, (xp.1 i : Ω → E)) = ∑ i, d.endow i ∧ xp.2 ≠ 0 ∧
    (∀ i, xp.2 (xp.1 i : Ω → E) ≤ xp.2 (d.endow i)) ∧
    ∀ i, ∀ y ∈ d.pref i (xp.1 i), xp.2 (d.endow i) ≤ xp.2 (y : Ω → E)) ∧
    ∃ i, ∃ y ∈ consumptionSet E Ω d.info i, xp.2 y < xp.2 (d.endow i)
  IsNontrivial_iff _ _ := Iff.rfl
  IsEquilibrium xp := ((∑ i, (xp.1 i : Ω → E)) = ∑ i, d.endow i ∧ xp.2 ≠ 0 ∧
    (∀ i, xp.2 (xp.1 i : Ω → E) ≤ xp.2 (d.endow i)) ∧
    ∀ i, ∀ y ∈ d.pref i (xp.1 i), xp.2 (d.endow i) ≤ xp.2 (y : Ω → E)) ∧
    ∀ i, ∀ y ∈ d.pref i (xp.1 i), xp.2 (d.endow i) < xp.2 (y : Ω → E)
  IsEquilibrium_iff _ _ := Iff.rfl

end Domains.Economics.Exchange.DifferentialInformation

namespace WantedExt.Economics.DifferentialInformationEconomyWanted

-- `hE` is unused: `DifferentialInformation.differentialInformationEconomy` above drops it.
set_option linter.unusedVariables false in
/-- **Differential information economies and their quasi-equilibria.** Over an ordered
Hausdorff locally convex commodity space `E` (`hE`) and a nonempty finite state space `Ω`,
an economy `d` is a family `(H i, P i, w i)` of private-information partitions
`H i : Finpartition Finset.univ`, strict preferences
`P i : X i → 2 ^ X i` and endowments `w i ∈ X i` with `∑ i, w i ≠ 0`, where
`X i = {x ∈ E ^ Ω₊ : x H i-measurable}`. An allocation `(x i)` with `x i ∈ X i` is
feasible when `∑ i, x i = ∑ i, w i`, individually rational when `w i ∉ P i (x i)` for
all `i`, and Pareto optimal when it is feasible and no feasible `(x' i)` has
`x' i ∈ P i (x i)` for every `i`. A quasi-equilibrium `((x i), p)` is a feasible allocation
with a nonzero continuous linear price `p` such that `p (x i) ≤ p (w i)` for all `i` and
`p y ≥ p (w i)` for all `y ∈ P i (x i)`; it is nontrivial when
`p (w i) > inf{p y : y ∈ X i}` for some `i`, stated as `∃ y ∈ X i, p y < p (w i)`
(equivalent since `w i ∈ X i`, avoiding real `sInf` on sets unbounded below), and an
equilibrium when it is a quasi-equilibrium with `p y > p (w i)` for all `y ∈ P i (x i)`.

Agents are indexed by `Fin n` for the page's `I = {1, …, n}`, with `1 ≤ n` supplied;
`Ω` needs `DecidableEq` for `Finpartition`. Feasibility is exact market clearing with no
free disposal; the price is not required to be positive; Pareto optimality is relative to
the given information structure. No equilibrium-existence result is asserted.

Source: K. Podczeck and N. C. Yannelis, "Equilibrium theory with asymmetric information
and with infinitely many commodities", Journal of Economic Theory 141:152–183, 2008,
Section 2 (ordered spaces) and Section 3 (the differential information economy,
allocations, quasi-equilibrium and equilibrium),
https://doi.org/10.1016/j.jet.2007.09.011 -/
@[nolint unusedArguments]
public def differentialInformationEconomy (E : Type*) (Ω : Type*)
    [AddCommGroup E] [Module ℝ E] [PartialOrder E] [TopologicalSpace E]
    [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] (hE : OrderedHausdorffLCS E) (n : ℕ)
    (d : EconomyData E Ω n) : DifferentialInformationEconomy E Ω n d :=
  Domains.Economics.Exchange.DifferentialInformation.differentialInformationEconomy d

end WantedExt.Economics.DifferentialInformationEconomyWanted
