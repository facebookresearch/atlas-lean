/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Direct exchanges and the activity vector -/

namespace WantedExt.Chemistry

open scoped Matrix BigOperators

/-- The fixed-coefficient life-cycle inventory model: technology matrix `A`, intervention
matrix `B`, reference demand `f`, activity vector `x = A⁻¹ *ᵥ f` and inventory
`g = B *ᵥ x`.

`A` is square with one row per product and one column per process: entry `A i j` is the
net quantity of product `i` per reference activity of process `j`, counting outputs
positively and inputs negatively. `B` shares the process columns with one row per
elementary exchange with the environment, keeping product transfers between processes
separate from environmental exchanges. For a reference demand vector `f`, the activity
vector `x = A⁻¹ *ᵥ f` is the unique solution of the product balance `A *ᵥ x = f`, and
the inventory is `g = B *ᵥ x = (B * A⁻¹) *ᵥ f` with components
`g e = ∑ j, B e j * x j`. For one reference product `i₀` with required amount `r`,
the demand is `Pi.single i₀ r`: its `i₀` row holds `r`, the other product rows are
zero, and the product balance holds for that demand.

Finiteness of the index types (here `Fin`) and invertibility of `A` as
`IsUnit A.det` are the statement's explicit side conditions; squareness is the single
shared index type of `A`. A zero demand row means zero net delivery of that product,
not zero internal throughput. Each inventory row keeps its own unit, compartment and
direction: quantities such as kilograms of fossil CO₂ released to air and litres of
freshwater withdrawn stay distinct rows of `g` rather than summed values.

Sources: T. Schaubroeck, *A more basic modeling framework for life cycle methods to
cover non-linear, dynamic, and integrated effects*, Front. Sustain. 3 (2022), 957017,
Introduction, equation (1) and the following paragraph, restating the linear inverse
model of Heijungs and Suh, https://doi.org/10.3389/frsus.2022.957017;
*Foundations of Chemical and Biological Engineering I*, “Life Cycle Assessment”,
“Terminology” and “Step 2: Life Cycle Inventory”,
https://pressbooks.bccampus.ca/chbe220/chapter/life-cycle-assessment/. -/
public theorem_wanted directExchanges_activityVector
    (n e : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin e) (Fin n) ℝ)
    (f : Fin n → ℝ) (hA : IsUnit A.det) :
    A *ᵥ (A⁻¹ *ᵥ f) = f ∧
    (∀ y : Fin n → ℝ, A *ᵥ y = f → y = A⁻¹ *ᵥ f) ∧
    B *ᵥ (A⁻¹ *ᵥ f) = (B * A⁻¹) *ᵥ f ∧
    (∀ k : Fin e, (B *ᵥ (A⁻¹ *ᵥ f)) k = ∑ j, B k j * (A⁻¹ *ᵥ f) j) ∧
    ∀ (r : ℝ) (i₀ : Fin n),
      (Pi.single i₀ r : Fin n → ℝ) i₀ = r ∧
      (∀ i : Fin n, i ≠ i₀ → (Pi.single i₀ r : Fin n → ℝ) i = 0) ∧
      A *ᵥ (A⁻¹ *ᵥ (Pi.single i₀ r : Fin n → ℝ)) = Pi.single i₀ r

end WantedExt.Chemistry
