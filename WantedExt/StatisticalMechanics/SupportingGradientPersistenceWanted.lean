/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Hull
public import MathlibExt.Analysis.Convex.SupportingGradient

/-!
# Persistence of supporting slopes under quadratic attraction

The parameter plane and the slope plane both use the product max norm. A slope acts on a
parameter displacement by the usual coordinate pairing, not by a norm-dependent identification
with the dual.
-/

namespace WantedExt.StatisticalMechanics

open Metric Set MathlibExt.SupportingGradient

/-- Let `Ω` be the half-plane `β > 0`. For a real function on `Ω`, write `slopes f x` for
all vectors supporting `f` at `x` by an affine lower bound on all of `Ω`. Use the max norm
for every ball and the second component of a slope for its density.

Suppose `F` is finite and convex on `Ω` and the open ball of radius `r > 0` about `x₀` lies
in `Ω`. Its slope set at `x₀` contains the closed ball about `g` of radius `γ > 0` and equals
the convex hull of the union of three convex sets `K i`. Their density projections are pairwise
disjoint and each `K i` lies in the closed ball of radius `b` about `v i`.

For any `ε > 0` and real `C, D`, there are positive `S, δ` uniform in `0 < a < δ` and the
following pressures. Let `Q` be finite and convex on `Ω`. At each `y = (β, h)` in `Ω`, let
`P y` be the attained maximum over real `d` of `Q (β, h + β*a*d) - β*a*d²/2`. Assume that
`P x₀ ≤ Q x₀ + C*a` and, on the open radius-`r` ball, `|Q - F| ≤ a²` and `|d| ≤ D` for
every maximizer `d` that is also the density of a supporting slope of `Q` at the shifted point.

Then some `z` at distance strictly less than both `S*a` and `r` from `x₀` has `g` as a
supporting slope of `P`. The full slope set there equals the convex hull of the union of its
intersections with the three closed balls about `v i` of radius `b + ε`.

Source: [OpenAI, *openai/math*, revision 3344da59
(lean/OAI/Probability/ContinuumTransition/Persistence.lean, `three_group_persistence`,
lines 11–68)][openai2026math3344da59] for this formulation.
[OpenAI, *A continuum temperature singularity for a radial pair potential* (24 September 2026,
§5, Lemma 5.1, p. 21)][openai2026continuum] treats physical pressures and imposes additional
conditions on the initial groups; the paper does not prove this general statement there. -/
public theorem_wanted three_supporting_gradient_groups_persist
    (F : ℝ × ℝ → ℝ) (x₀ g : ℝ × ℝ) (v : Fin 3 → ℝ × ℝ) (K : Fin 3 → Set (ℝ × ℝ))
    (r γ b ε C D : ℝ) :
    let Ω := {y : ℝ × ℝ | 0 < y.1}
    let slopes := fun (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) =>
      {w : ℝ × ℝ | IsSupportingGradient f Ω x
        (w.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + w.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)}
    ConvexOn ℝ Ω F → 0 < r → ball x₀ r ⊆ Ω →
    0 < γ → closedBall g γ ⊆ slopes F x₀ →
    slopes F x₀ = convexHull ℝ (⋃ i, K i) →
    (∀ i, Convex ℝ (K i)) →
    Pairwise (fun i j => Disjoint (Prod.snd '' K i) (Prod.snd '' K j)) →
    (∀ i, K i ⊆ closedBall (v i) b) → 0 < ε →
    ∃ S > 0, ∃ δ > 0, ∀ a ∈ Ioo (0 : ℝ) δ, ∀ Q : ℝ × ℝ → ℝ, ConvexOn ℝ Ω Q →
      let shift := fun (y : ℝ × ℝ) (d : ℝ) => (y.1, y.2 + y.1 * a * d)
      let branch := fun (y : ℝ × ℝ) (d : ℝ) => Q (shift y d) - y.1 * a * d ^ 2 / 2
      ∀ P : ℝ × ℝ → ℝ, (∀ y ∈ Ω, IsGreatest (range (branch y)) (P y)) →
        (∀ y ∈ ball x₀ r, |Q y - F y| ≤ a ^ 2) → P x₀ ≤ Q x₀ + C * a →
        (∀ y ∈ ball x₀ r, ∀ d : ℝ, branch y d = P y →
          d ∈ Prod.snd '' slopes Q (shift y d) → |d| ≤ D) →
        ∃ z ∈ ball x₀ (S * a) ∩ ball x₀ r, g ∈ slopes P z ∧
          slopes P z = convexHull ℝ (⋃ i, slopes P z ∩ closedBall (v i) (b + ε))

end WantedExt.StatisticalMechanics
