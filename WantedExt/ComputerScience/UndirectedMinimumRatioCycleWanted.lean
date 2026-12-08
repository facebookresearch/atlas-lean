/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.EndpointMapMultigraph.OrientedIncidence
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact

@[expose] public section

set_option autoImplicit false

namespace EndpointMapMultigraph

open Matrix

/-- A nonzero signed real edge vector satisfying incidence conservation. -/
def IsNonzeroCirculation {V E : Type*} [Fintype E] [DecidableEq V]
    (end₁ end₂ : E → V) (Δ : E → ℝ) : Prop :=
  orientedIncidence end₁ end₂ *ᵥ Δ = 0 ∧ Δ ≠ 0

/-- The weighted ℓ₁ denominator, with `ℓ` giving the edge lengths. -/
noncomputable def circulationLength {E : Type*} [Fintype E] (ℓ Δ : E → ℝ) : ℝ :=
  ∑ e, |ℓ e * Δ e|

/-- The minimum-ratio objective `(∑ e, g e * Δ e) / (∑ e, |ℓ e * Δ e|)`, used only for nonzero
circulations with positive lengths. -/
noncomputable def circulationRatio {E : Type*} [Fintype E] (g ℓ Δ : E → ℝ) : ℝ :=
  (∑ e, g e * Δ e) / circulationLength ℓ Δ

/-- An attained minimum of the ratio over all nonzero signed circulations. -/
noncomputable def IsMinimumRatioCycle {V E : Type*} [Fintype E] [DecidableEq V]
    (end₁ end₂ : E → V) (g ℓ Δ : E → ℝ) : Prop :=
  IsNonzeroCirculation end₁ end₂ Δ ∧
    IsLeast (circulationRatio g ℓ '' {δ | IsNonzeroCirculation end₁ end₂ δ})
      (circulationRatio g ℓ Δ)

/-- For `0 < κ ≤ 1`, a feasible nonzero circulation with ratio at most `κ` times the minimum. -/
noncomputable def IsApproximateMinimumRatioCycle {V E : Type*} [Fintype E] [DecidableEq V]
    (end₁ end₂ : E → V) (g ℓ : E → ℝ) (κ : ℝ) (Δ : E → ℝ) : Prop :=
  0 < κ ∧ κ ≤ 1 ∧ IsNonzeroCirculation end₁ end₂ Δ ∧
    ∃ Δstar : E → ℝ, IsMinimumRatioCycle end₁ end₂ g ℓ Δstar ∧
      circulationRatio g ℓ Δ ≤ κ * circulationRatio g ℓ Δstar

/-- **The undirected minimum-ratio cycle problem.** For a finite multigraph with chosen edge
orientations, arbitrary real gradients, and strictly positive edge lengths, a nonzero signed
circulation exists exactly when an undirected circuit exists. Circuits include loops and pairs
of parallel edges. Every nonzero vector has positive weighted length. Negation reverses the
ratio, and positive scaling preserves feasibility and the ratio. The circulations of weighted
length one form a compact set. A forest has only the zero circulation, whose denominator is
zero, and has no minimum-ratio cycle. Otherwise a minimum is attained at weighted length one
and is at most zero. For `0 < κ ≤ 1`, approximation is the inequality `r(Δ) ≤ κ r(Δstar)`
for this minimum. Finiteness is the finite-dimensional setting of the cited flow problems.

The incidence matrix here is vertex-by-edge, so conservation is `B *ᵥ Δ = 0`; the transposed
notation in the sources uses the opposite matrix convention. Edge coordinates may have either
sign, without a loopless or simple-graph hypothesis.

Sources: Li Chen et al., *Maximum Flow and Minimum-Cost Flow in Almost-Linear Time*, FOCS
(2022), arXiv:2203.00671; Jan van den Brand et al., *A Deterministic Almost-Linear Time
Algorithm for Minimum-Cost Flow*, FOCS (2023), arXiv:2309.16629. -/
theorem_wanted undirected_minimum_ratio_cycle {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] (end₁ end₂ : E → V) (g ℓ : E → ℝ) (hℓ : ∀ e, 0 < ℓ e) :
    ((∃ Δ : E → ℝ, IsNonzeroCirculation end₁ end₂ Δ) ↔
      ∃ F : Finset E, IsCircuit end₁ end₂ F) ∧
    (∀ Δ : E → ℝ, Δ ≠ 0 → 0 < circulationLength ℓ Δ) ∧
    (∀ Δ : E → ℝ, IsNonzeroCirculation end₁ end₂ Δ →
      IsNonzeroCirculation end₁ end₂ (-Δ) ∧
        circulationRatio g ℓ (-Δ) = -circulationRatio g ℓ Δ) ∧
    (∀ (Δ : E → ℝ) (c : ℝ), IsNonzeroCirculation end₁ end₂ Δ → 0 < c →
      IsNonzeroCirculation end₁ end₂ (c • Δ) ∧
        circulationRatio g ℓ (c • Δ) = circulationRatio g ℓ Δ) ∧
    IsCompact {Δ : E → ℝ | orientedIncidence end₁ end₂ *ᵥ Δ = 0 ∧
      circulationLength ℓ Δ = 1} ∧
    ((¬ ∃ F : Finset E, IsCircuit end₁ end₂ F) →
      (∀ Δ : E → ℝ, orientedIncidence end₁ end₂ *ᵥ Δ = 0 →
        Δ = 0 ∧ circulationLength ℓ Δ = 0) ∧
      ¬ ∃ Δ : E → ℝ, IsMinimumRatioCycle end₁ end₂ g ℓ Δ) ∧
    ((∃ F : Finset E, IsCircuit end₁ end₂ F) →
      ∃ Δstar : E → ℝ, IsMinimumRatioCycle end₁ end₂ g ℓ Δstar ∧
        circulationLength ℓ Δstar = 1 ∧ circulationRatio g ℓ Δstar ≤ 0 ∧
        ∀ (κ : ℝ) (Δ : E → ℝ), 0 < κ → κ ≤ 1 →
          (IsApproximateMinimumRatioCycle end₁ end₂ g ℓ κ Δ ↔
            IsNonzeroCirculation end₁ end₂ Δ ∧
              circulationRatio g ℓ Δ ≤ κ * circulationRatio g ℓ Δstar))

end EndpointMapMultigraph
