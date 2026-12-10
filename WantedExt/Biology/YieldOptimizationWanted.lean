/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace WantedExt.Biology.YieldOptimizationWanted

open Matrix Filter Topology

/-- Fluxes satisfying the linear inequalities, including any encoded steady-state equations. -/
def fluxPolyhedron {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Set (Fin n → ℝ) :=
  {x | A *ᵥ x ≤ b}

/-- The feasible fluxes on which substrate uptake is strictly positive. -/
def positiveFluxes {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (d : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | x ∈ fluxPolyhedron A b ∧ 0 < d ⬝ᵥ x}

/-- Product flux divided by substrate uptake; used only with a positive denominator. -/
noncomputable def fluxYield {n : ℕ} (c d x : Fin n → ℝ) : ℝ :=
  (c ⬝ᵥ x) / (d ⬝ᵥ x)

/-- The Charnes–Cooper feasible set: pairs `(y, t)` in `ℝⁿ × ℝ` with `A y ≤ t • b`, `dᵀy = 1` and
`0 ≤ t` (the boundary `t = 0` included). -/
def transformedFluxes {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (d : Fin n → ℝ) : Set ((Fin n → ℝ) × ℝ) :=
  {p | A *ᵥ p.1 ≤ p.2 • b ∧ d ⬝ᵥ p.1 = 1 ∧ 0 ≤ p.2}

/-- Yield maximization over a nonempty flux polyhedron is equivalent to the Charnes–Cooper
linear program: feasibility, unboundedness above and supremal objective values agree.
The forward normalization and its inverse for `t > 0` preserve feasibility and objectives.
Feasible points with `t = 0` are normalized recession directions; their objectives are limits
of yields along feasible rays. If an LP optimizer exists and every LP optimizer has `t = 0`,
the optimal yield is approached but is not attained at any finite flux.

Suprema are taken in `EReal`, with infeasibility represented by `⊥` and unboundedness by `⊤`.
The optimizer premise makes the final refinement nonvacuous.

Sources: S. Klamt, S. Müller, G. Regensburger and J. Zanghellini, "A mathematical framework
for yield (vs. rate) optimization in constraint-based modeling and applications in metabolic
engineering", Metabolic Engineering (2018), Equations (3)–(4), (7)–(15), Section 2.2.2,
https://doi.org/10.1016/j.ymben.2018.02.001; A. Charnes and W. W. Cooper, "Programming with
linear fractional functionals", Naval Research Logistics Quarterly 9 (1962), 181–186,
https://doi.org/10.1002/nav.3800090303. -/
public theorem_wanted yieldOptimization_charnesCooper (m n : ℕ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c d : Fin n → ℝ)
    (hP : (fluxPolyhedron A b).Nonempty) :
    let Ppos := positiveFluxes A b d
    let P' := transformedFluxes A b d
    let yields := fluxYield c d '' Ppos
    let objectives := (fun p : (Fin n → ℝ) × ℝ => c ⬝ᵥ p.1) '' P'
    (Ppos.Nonempty ↔ P'.Nonempty) ∧
    (¬ BddAbove yields ↔ ¬ BddAbove objectives) ∧
    sSup ((fun r : ℝ => (r : EReal)) '' yields) =
      sSup ((fun r : ℝ => (r : EReal)) '' objectives) ∧
    (∀ x ∈ Ppos,
      ((d ⬝ᵥ x)⁻¹ • x, (d ⬝ᵥ x)⁻¹) ∈ P' ∧
      0 < (d ⬝ᵥ x)⁻¹ ∧
      c ⬝ᵥ ((d ⬝ᵥ x)⁻¹ • x) = fluxYield c d x) ∧
    (∀ p ∈ P', 0 < p.2 →
      p.2⁻¹ • p.1 ∈ Ppos ∧
      fluxYield c d (p.2⁻¹ • p.1) = c ⬝ᵥ p.1) ∧
    (∀ z : Fin n → ℝ, (z, 0) ∈ P' →
      A *ᵥ z ≤ 0 ∧ d ⬝ᵥ z = 1 ∧
      (∀ x ∈ fluxPolyhedron A b, ∀ a : ℝ, 0 ≤ a →
        x + a • z ∈ fluxPolyhedron A b) ∧
      (∀ x₀ ∈ Ppos,
        (∀ a : ℝ, 0 ≤ a → x₀ + a • z ∈ Ppos) ∧
        Tendsto (fun a : ℝ => fluxYield c d (x₀ + a • z)) atTop (𝓝 (c ⬝ᵥ z)))) ∧
    (∀ p ∈ P', IsGreatest objectives (c ⬝ᵥ p.1) →
      (∀ q ∈ P', IsGreatest objectives (c ⬝ᵥ q.1) → q.2 = 0) →
      (∀ x ∈ Ppos, fluxYield c d x < c ⬝ᵥ p.1) ∧
      (∀ ε : ℝ, 0 < ε → ∃ x ∈ Ppos, c ⬝ᵥ p.1 - ε < fluxYield c d x))

end WantedExt.Biology.YieldOptimizationWanted
