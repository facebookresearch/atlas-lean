/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace WantedExt.Economics.ProductionNetworkWithEntryWanted

open scoped BigOperators

structure ProductionNetworkData (n : ℕ) where
  consumption : (Fin n → ℝ) → ℝ
  output : Fin n → (Fin n → ℝ) → ℝ → ℝ → ℝ
  Active : (Fin n → ℝ) → Fin n → Fin n → Prop
  Feasible : (Fin n → ℝ) → (Fin n → Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → Prop
  IsEfficient : (Fin n → ℝ) → (Fin n → Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → Prop

/-- **Production network with entry and its efficient allocation.**
Firms `Fin n` (the page's `N = {1, …, n}`), each produce a differentiated
good from labor and intermediate inputs. A representative household supplies one unit of
labor inelastically and consumes the CES aggregate
`C(c) = (∑ j, β_j ^ (1/σ) * c_j ^ ((σ-1)/σ)) ^ (σ/(σ-1))` with `σ > 1` and `β_j ≥ 0`.
Firm `j` operates (`θ_j = 1`) only by paying the fixed labor cost `f_j ≥ 0`, else `θ_j = 0`;
operating output is
`y_j = A / (α_j ^ α_j * (1 - α_j) ^ (1 - α_j)) * z_j * θ_j
  * (∑ i, Ω_ij ^ (1/ε_j) * x_ij ^ ((ε_j-1)/ε_j)) ^ (ε_j/(ε_j-1) * α_j) * l_j ^ (1 - α_j)`
with `Ω_ij ≥ 0`, `∑ i, Ω_ij > 0`, `ε_j > 1`, `0 < 1 - α_j < 1`, and `A, z_j > 0`.
The matrix `Ω` is the network of potential connections; `(i, j)` is active when `Ω_ij > 0`
and both firms operate. An allocation is efficient when it solves the planner's problem:
it maximizes `C` over `c, x, l ≥ 0` and `θ ∈ {0, 1}^n` subject to `c_j + ∑ k, x_jk ≤ y_j`
for every good and `∑ j, l_j + ∑ j, θ_j * f_j ≤ 1`. Real powers are `Real.rpow`.
No characterization of labor productivities or GDP (Lemmas 1 and 2 of the source) is stated.

Source: M. Taschereau-Dumouchel, "Cascades and fluctuations in an economy with an endogenous
production network", Review of Economic Studies 93(2):1354–1392, 2026 (advance access
22 May 2025), https://doi.org/10.1093/restud/rdaf036: Section 2 (preferences (1), fixed
costs, the production function (2), potential and active connections, operating cycles) and
Section 3 (the planner's problem (3)–(5) and Lemmas 1 and 2). -/
public def_wanted productionNetworkWithEntry
    (n : ℕ)
    (β : Fin n → ℝ) (hβ : ∀ j, 0 ≤ β j)
    (σ : ℝ) (hσ : 1 < σ)
    (f : Fin n → ℝ) (hf : ∀ j, 0 ≤ f j)
    (Ω : Fin n → Fin n → ℝ) (hΩ : ∀ i j, 0 ≤ Ω i j)
    (hΩpos : ∀ j, 0 < ∑ i, Ω i j)
    (ε : Fin n → ℝ) (hε : ∀ j, 1 < ε j)
    (α : Fin n → ℝ) (hα : ∀ j, 0 < 1 - α j ∧ 1 - α j < 1)
    (A : ℝ) (hA : 0 < A)
    (z : Fin n → ℝ) (hz : ∀ j, 0 < z j) :
    { data : ProductionNetworkData n //
      (∀ c : Fin n → ℝ,
        data.consumption c =
          Real.rpow (∑ j, Real.rpow (β j) (1 / σ) * Real.rpow (c j) ((σ - 1) / σ))
            (σ / (σ - 1))) ∧
      (∀ j : Fin n, ∀ x : Fin n → ℝ, ∀ l θv : ℝ,
        data.output j x l θv =
          A / (Real.rpow (α j) (α j) * Real.rpow (1 - α j) (1 - α j)) * z j * θv *
            Real.rpow
              (∑ i, Real.rpow (Ω i j) (1 / ε j) * Real.rpow (x i) ((ε j - 1) / ε j))
              (ε j / (ε j - 1) * α j) * Real.rpow l (1 - α j)) ∧
      (∀ θ : Fin n → ℝ, ∀ i j : Fin n,
        data.Active θ i j ↔ Ω i j > 0 ∧ θ i = 1 ∧ θ j = 1) ∧
      (∀ c : Fin n → ℝ, ∀ x : Fin n → Fin n → ℝ, ∀ l θ : Fin n → ℝ,
        data.Feasible c x l θ ↔
          (∀ j, 0 ≤ c j) ∧
          (∀ i j, 0 ≤ x i j) ∧
          (∀ j, 0 ≤ l j) ∧
          (∀ j, θ j = 0 ∨ θ j = 1) ∧
          (∀ j, c j + ∑ k, x j k ≤ data.output j (fun i => x i j) (l j) (θ j)) ∧
          (∑ j, l j + ∑ j, θ j * f j ≤ 1)) ∧
      (∀ c : Fin n → ℝ, ∀ x : Fin n → Fin n → ℝ, ∀ l θ : Fin n → ℝ,
        data.IsEfficient c x l θ ↔
          data.Feasible c x l θ ∧
          ∀ c' : Fin n → ℝ, ∀ x' : Fin n → Fin n → ℝ, ∀ l' θ' : Fin n → ℝ,
            data.Feasible c' x' l' θ' → data.consumption c' ≤ data.consumption c) }

end WantedExt.Economics.ProductionNetworkWithEntryWanted
