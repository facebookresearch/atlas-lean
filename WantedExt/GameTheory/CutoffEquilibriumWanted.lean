/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Defs

@[expose] public section

namespace MathlibExt.GameTheory.CutoffEquilibriumWanted

open scoped BigOperators

structure PriorityOrder (α : Type*) where
  above : α → α → Prop
  irrefl : ∀ a, ¬ above a a
  trans : ∀ {a b c}, above a b → above b c → above a c
  total : ∀ {a b}, a ≠ b → above a b ∨ above b a

structure ReserveSystem (I C : Type*) [Fintype I] [Fintype C] where
  numUnits : ℕ
  reserve : C → ℕ
  reserve_sum : ∑ c, reserve c = numUnits
  priority : C → PriorityOrder (Option I)

def assignedCount {I C : Type*} [Fintype I] [DecidableEq C]
    (μ : I → Option C) (c : C) : ℕ :=
  Fintype.card {i : I // μ i = some c}

def IsMatching {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (sys : ReserveSystem I C) (μ : I → Option C) : Prop :=
  ∀ c, assignedCount μ c ≤ sys.reserve c

def CompliesWithEligibility {I C : Type*} [Fintype I] [Fintype C]
    (sys : ReserveSystem I C) (μ : I → Option C) : Prop :=
  ∀ (i : I) (c : C), μ i = some c → (sys.priority c).above (some i) none

def IsNonWasteful {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (sys : ReserveSystem I C) (μ : I → Option C) : Prop :=
  ∀ (i : I) (c : C), (sys.priority c).above (some i) none → μ i = none →
    assignedCount μ c = sys.reserve c

def RespectsPriorities {I C : Type*} [Fintype I] [Fintype C]
    (sys : ReserveSystem I C) (μ : I → Option C) : Prop :=
  ∀ (i i' : I) (c : C), μ i = some c → μ i' = none →
    (sys.priority c).above (some i) (some i')

def IsCutoffVector {I C : Type*} [Fintype I] [Fintype C]
    (sys : ReserveSystem I C) (f : C → Option I) : Prop :=
  ∀ c, f c = none ∨ (sys.priority c).above (f c) none

def budgetSet {I C : Type*} [Fintype I] [Fintype C]
    (sys : ReserveSystem I C) (f : C → Option I) (i : I) : Set C :=
  {c | some i = f c ∨ (sys.priority c).above (some i) (f c)}

structure CutoffEquilibriumBundle (I C : Type*) where
  compliesWithEligibility : (I → Option C) → Prop
  isNonWasteful : (I → Option C) → Prop
  respectsPriorities : (I → Option C) → Prop
  isCutoffEquilibrium : (C → Option I) × (I → Option C) → Prop

/-- **Cutoff equilibria of reserve systems.** A reserve system has a finite set `I` of
individuals, `q` identical units and a finite set `C` of categories, with `r c` units
reserved for each category and `∑ c, r c = q`; each category carries a priority order,
a strict total order on `Option I` whose `above` relation is `≻`, with `none` as `∅`
and `x ⪰ y` rendered as `x = y ∨ above x y`. A matching `μ : I → Option C` sends at
most `r c` individuals to each category; it complies with eligibility when assignment
implies `i ≻ ∅`, is non-wasteful when every unassigned eligible individual faces a
filled category, and respects priorities when every assignee lies above every
unassigned individual. A cutoff vector `f : C → Option I` has `f c ⪰ ∅` at each
category, and the budget set of `i` at `f` is `{c : i ⪰ f c}`. A cutoff equilibrium
is a cutoff vector and matching with choice within the budget set (every category
assigned to `i` lies in the budget set, and a nonempty budget set forces assignment)
and market clearing (an unfilled category has cutoff `∅`). Assigned counts use
`Fintype.card`, so equality on `C` is decidable.

Source: P. A. Pathak, T. Sönmez, M. U. Ünver and M. B. Yenmez, "Fair allocation of
vaccines, ventilators and antiviral treatments: Leaving no ethical value behind in
health care rationing", Management Science (2024), Sections 3.1–3.4, Definitions 1–3
and the definition of a cutoff equilibrium, read in the authors' arXiv version
(ArXiv:2008.00374v3). https://doi.org/10.1287/mnsc.2022.00930 -/
def_wanted cutoffEquilibrium {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (sys : ReserveSystem I C) :
    { B : CutoffEquilibriumBundle I C //
      (∀ (μ : I → Option C), B.compliesWithEligibility μ ↔
        ∀ (i : I) (c : C), μ i = some c → (sys.priority c).above (some i) none) ∧
      (∀ (μ : I → Option C), B.isNonWasteful μ ↔
        ∀ (i : I) (c : C), (sys.priority c).above (some i) none → μ i = none →
          assignedCount μ c = sys.reserve c) ∧
      (∀ (μ : I → Option C), B.respectsPriorities μ ↔
        ∀ (i i' : I) (c : C), μ i = some c → μ i' = none →
          (sys.priority c).above (some i) (some i')) ∧
      (∀ (f : C → Option I) (μ : I → Option C),
        B.isCutoffEquilibrium (f, μ) ↔
          IsCutoffVector sys f ∧
          IsMatching sys μ ∧
          (∀ (i : I) (c : C), μ i = some c → c ∈ budgetSet sys f i) ∧
          (∀ i : I, budgetSet sys f i ≠ ∅ → ∃ c, μ i = some c ∧ c ∈ budgetSet sys f i) ∧
          (∀ c : C, assignedCount μ c < sys.reserve c → f c = none)) }

end MathlibExt.GameTheory.CutoffEquilibriumWanted
