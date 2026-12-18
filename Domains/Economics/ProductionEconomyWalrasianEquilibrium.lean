/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.WithBot
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.Bornology.Constructions

/-!
# Production economy and Walrasian equilibrium

`ProductionEconomy I J K` is a production economy with `I > 0` consumers, `J` producers and `K`
goods: each consumer has a consumption set, a utility on all bundles with values in
`WithBot ℝ`, an endowment and nonnegative profit shares, the shares in each producer summing to
one over the consumers, and each producer has a production set. `excessDemand` is total
consumption minus total production minus total endowment, and `feasibleSet` is the set of
allocations in the consumption and production sets whose excess demand is nonpositive in every
good.

`WalrasianEquilibriumSpecification E` bundles, for an economy `E`, a Walrasian-equilibrium
predicate on a price vector, consumption vectors and production vectors, and three propositions
(feasibility, strict feasibility and boundedness of `E`), each with a field saying that it holds
exactly when an explicit condition does; `walrasianEquilibriumSpecification` defines each of the
four as its condition.
-/

@[expose] public section

namespace WantedExt.Economics.ProductionEconomyWalrasianEquilibriumWanted

open scoped BigOperators

structure ProductionEconomy (I J K : ℕ) where
  consumer_pos : 0 < I
  X : Fin I → Set (Fin K → ℝ)
  u : Fin I → (Fin K → ℝ) → WithBot ℝ
  e : Fin I → Fin K → ℝ
  θ : Fin I → Fin J → ℝ
  θ_nonneg : ∀ i j, 0 ≤ θ i j
  θ_sum : ∀ j, ∑ i, θ i j = 1
  Y : Fin J → Set (Fin K → ℝ)

def excessDemand {I J K : ℕ} (E : ProductionEconomy I J K)
    (x : Fin I → Fin K → ℝ) (y : Fin J → Fin K → ℝ) : Fin K → ℝ :=
  ∑ i, x i - ∑ j, y j - ∑ i, E.e i

def feasibleSet {I J K : ℕ} (E : ProductionEconomy I J K) :
    Set ((Fin I → Fin K → ℝ) × (Fin J → Fin K → ℝ)) :=
  {q | (∀ i, q.1 i ∈ E.X i) ∧ (∀ j, q.2 j ∈ E.Y j) ∧ excessDemand E q.1 q.2 ≤ 0}

structure WalrasianEquilibriumSpecification {I J K : ℕ} (E : ProductionEconomy I J K) where
  IsWalrasianEquilibrium :
    (Fin K → ℝ) → (Fin I → Fin K → ℝ) → (Fin J → Fin K → ℝ) → Prop
  equilibrium_iff : ∀ (p : Fin K → ℝ) (x : Fin I → Fin K → ℝ)
    (y : Fin J → Fin K → ℝ), IsWalrasianEquilibrium p x y ↔
    0 ≤ p ∧
    p ≠ 0 ∧
    (∀ i, x i ∈ E.X i) ∧
    (∀ i, p ⬝ᵥ x i ≤ p ⬝ᵥ (E.e i + ∑ j, E.θ i j • y j)) ∧
    (∀ i, ∀ z ∈ E.X i,
      p ⬝ᵥ z ≤ p ⬝ᵥ (E.e i + ∑ j, E.θ i j • y j) → E.u i z ≤ E.u i (x i)) ∧
    (∀ j, y j ∈ E.Y j) ∧
    (∀ j, ∀ w ∈ E.Y j, p ⬝ᵥ w ≤ p ⬝ᵥ y j) ∧
    excessDemand E x y ≤ 0 ∧
    p ⬝ᵥ excessDemand E x y = 0
  IsFeasible : Prop
  feasible_iff : IsFeasible ↔ (feasibleSet E).Nonempty
  IsStrictlyFeasible : Prop
  strictlyFeasible_iff : IsStrictlyFeasible ↔
    ∃ (x : Fin I → Fin K → ℝ) (y : Fin J → Fin K → ℝ),
      (∀ i, x i ∈ E.X i) ∧ (∀ j, y j ∈ E.Y j) ∧
      ∀ k, excessDemand E x y k < 0
  IsBounded : Prop
  bounded_iff : IsBounded ↔ Bornology.IsBounded (feasibleSet E)

/-- **Production economy and Walrasian equilibrium.** With `I > 0` consumers, `J` producers and `K`
goods (indexed by `Fin I`, `Fin J`, `Fin K`), consumer `i` has a consumption set `X i`, a utility
`u i` with values in `ℝ ∪ {-∞}` (`WithBot ℝ`), an endowment `e i`, and profit shares `θ i j ≥ 0`
with `∑ i, θ i j = 1` for every `j`; producer `j` has a production set `Y j`. Excess demand is
`z = ∑ i, x i - ∑ j, y j - ∑ i, e i`.

`(p, x, y)` is a Walrasian equilibrium when `0 ≤ p` and `p ≠ 0`, each `x i ∈ X i` is
budget-feasible (`p ⬝ᵥ x i ≤ p ⬝ᵥ (e i + ∑ j, θ i j • y j)`) and maximizes `u i` over the
budget-feasible bundles in `X i`, each `y j ∈ Y j` maximizes profit `p ⬝ᵥ w` over `Y j`,
and excess demand satisfies `z ≤ 0` and `p ⬝ᵥ z = 0`.

The economy is feasible when `A = {(x, y) : x i ∈ X i, y j ∈ Y j, z ≤ 0}` is nonempty,
strictly feasible when some `(x, y)` in the consumption and production sets gives
`z k < 0` for every `k`, and bounded when `A` is bounded (`Bornology.IsBounded`).

Budget feasibility of each equilibrium consumption `x i` and membership of the strictly
feasible allocation in the consumption and production sets are the source's reading of
"maximizes over" and "some choice"; utilities take the value `-∞` as `⊥ : WithBot ℝ`.

Source: A. Jofré, R. T. Rockafellar and R. J-B. Wets, "Variational inequalities and economic
equilibrium", Mathematics of Operations Research 32(1):32–50, 2007,
https://doi.org/10.1287/moor.1060.0233, Section 2, the model with (2.1)–(2.2), Definition 1
(conditions (E1)–(E4)) and Definition 2. -/
def walrasianEquilibriumSpecification (I J K : ℕ) (E : ProductionEconomy I J K) :
    WalrasianEquilibriumSpecification E where
  IsWalrasianEquilibrium p x y :=
    0 ≤ p ∧
    p ≠ 0 ∧
    (∀ i, x i ∈ E.X i) ∧
    (∀ i, p ⬝ᵥ x i ≤ p ⬝ᵥ (E.e i + ∑ j, E.θ i j • y j)) ∧
    (∀ i, ∀ z ∈ E.X i,
      p ⬝ᵥ z ≤ p ⬝ᵥ (E.e i + ∑ j, E.θ i j • y j) → E.u i z ≤ E.u i (x i)) ∧
    (∀ j, y j ∈ E.Y j) ∧
    (∀ j, ∀ w ∈ E.Y j, p ⬝ᵥ w ≤ p ⬝ᵥ y j) ∧
    excessDemand E x y ≤ 0 ∧
    p ⬝ᵥ excessDemand E x y = 0
  equilibrium_iff _ _ _ := Iff.rfl
  IsFeasible := (feasibleSet E).Nonempty
  feasible_iff := Iff.rfl
  IsStrictlyFeasible :=
    ∃ (x : Fin I → Fin K → ℝ) (y : Fin J → Fin K → ℝ),
      (∀ i, x i ∈ E.X i) ∧ (∀ j, y j ∈ E.Y j) ∧
      ∀ k, excessDemand E x y k < 0
  strictlyFeasible_iff := Iff.rfl
  IsBounded := Bornology.IsBounded (feasibleSet E)
  bounded_iff := Iff.rfl

end WantedExt.Economics.ProductionEconomyWalrasianEquilibriumWanted
