/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

open scoped BigOperators

namespace WantedExt.Economics.DifferentialInformationEconomyWanted

structure OrderedHausdorffLCS (E : Type*) [AddCommGroup E] [Module ℝ E]
    [PartialOrder E] [TopologicalSpace E] : Prop where
  add_le_add_left : ∀ a b : E, a ≤ b → ∀ c : E, c + a ≤ c + b
  smul_mono : ∀ (c : ℝ) (a b : E), 0 ≤ c → a ≤ b → c • a ≤ c • b
  continuous_add : ContinuousAdd E
  continuous_smul : ContinuousSMul ℝ E
  isT2 : T2Space E
  locallyConvex : LocallyConvexSpace ℝ E
  positive_cone_closed : IsClosed {x : E | 0 ≤ x}

def IsInfoMeasurable (Ω : Type*) [Fintype Ω] [DecidableEq Ω] {E : Type*}
    (P : Finpartition (Finset.univ : Finset Ω)) (x : Ω → E) : Prop :=
  ∀ s s', (∃ C ∈ P.parts, s ∈ C ∧ s' ∈ C) → x s = x s'

def consumptionSet (E : Type*) (Ω : Type*) [AddCommGroup E] [PartialOrder E]
    [Fintype Ω] [DecidableEq Ω] {n : ℕ}
    (info : Fin n → Finpartition (Finset.univ : Finset Ω)) (i : Fin n) :
    Set (Ω → E) :=
  {x | 0 ≤ x ∧ IsInfoMeasurable Ω (info i) x}

structure EconomyData (E : Type*) (Ω : Type*) [AddCommGroup E] [Module ℝ E]
    [PartialOrder E] [TopologicalSpace E] [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (n : ℕ) where
  info : Fin n → Finpartition (Finset.univ : Finset Ω)
  pref : ∀ i, ↥(consumptionSet E Ω info i) → Set ↥(consumptionSet E Ω info i)
  pref_irrefl : ∀ i (x : ↥(consumptionSet E Ω info i)), x ∉ pref i x
  endow : Fin n → (Ω → E)
  endow_mem : ∀ i, endow i ∈ consumptionSet E Ω info i
  total_nonzero : ∑ i, endow i ≠ 0
  agents_nonempty : 1 ≤ n

abbrev Allocation (E : Type*) (Ω : Type*) [AddCommGroup E] [Module ℝ E]
    [PartialOrder E] [TopologicalSpace E] [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {n : ℕ} (d : EconomyData E Ω n) :=
  ∀ i, ↥(consumptionSet E Ω d.info i)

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

/-- **Differential information economies and their quasi-equilibria.** Over an ordered
Hausdorff locally convex commodity space `E` (`hE`) and a nonempty finite state space `Ω`,
an economy `d` is a family `(H i, P i, w i)` of private-information partitions
`H i : Finpartition Finset.univ`, strict (irreflexive, `x ∉ P i x`) preferences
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
public def_wanted differentialInformationEconomy (E : Type*) (Ω : Type*)
    [AddCommGroup E] [Module ℝ E] [PartialOrder E] [TopologicalSpace E]
    [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] (hE : OrderedHausdorffLCS E) (n : ℕ)
    (d : EconomyData E Ω n) : DifferentialInformationEconomy E Ω n d

end WantedExt.Economics.DifferentialInformationEconomyWanted
