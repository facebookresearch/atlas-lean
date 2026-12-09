/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

import MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple

/-!
# Earnshaw's theorem

An electrostatic potential harmonic on an open subset of Euclidean three-space has no strict
local minimum or maximum. The potential energy of a nonzero test charge has no strict local
minimum either. The proof applies the weak minimum principle on a small ball, then uses
negation and the sign of the charge.

Source: Earnshaw's theorem of electrostatics, as in R. P. Feynman, R. B. Leighton and M. Sands,
*The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Section 5-2.
-/

open Filter Topology InnerProductSpace

namespace MathlibExt.Physics

private theorem no_strict_min (U : Set (EuclideanSpace ℝ (Fin 3))) (hU : IsOpen U)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (hφ : HarmonicOnNhd φ U)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (hx₀ : x₀ ∈ U) :
    ¬ ∀ᶠ x in 𝓝[≠] x₀, φ x₀ < φ x := by
  intro hmin
  have hnear : ∀ᶠ x in 𝓝 x₀, x ∈ U ∧ (x ≠ x₀ → φ x₀ < φ x) :=
    Filter.Eventually.and (hU.mem_nhds hx₀) (eventually_nhdsWithin_iff.mp hmin)
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hnear
  have hcl : closure (Metric.ball x₀ r) ⊆ U := fun x hx =>
    (hball (Metric.closure_ball_subset_closedBall hx)).1
  obtain ⟨y, hy, hyle⟩ :=
    MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple.exists_mem_frontier_isMinOn_of_harmonicOnNhd
      Metric.isOpen_ball Metric.isBounded_ball ⟨x₀, Metric.mem_ball_self hr⟩
      (hφ.continuousOn.mono hcl) (hφ.mono (Metric.ball_subset_closedBall.trans
        (fun x hx => (hball hx).1)))
  have hyball := Metric.closure_ball_subset_closedBall (frontier_subset_closure hy)
  have hyne : y ≠ x₀ := by
    intro heq
    have hs := Metric.frontier_ball_subset_sphere hy
    exact hr.ne (by simpa [heq, Metric.mem_sphere] using hs)
  exact (not_lt_of_ge (hyle (subset_closure (Metric.mem_ball_self hr))))
    ((hball hyball).2 hyne)

/-- Let `U ⊆ ℝ³` be open, with the Euclidean structure, and let `φ` be harmonic on `U`
(`HarmonicOnNhd φ U`: `φ` is `C²` and `Δ φ = 0` near each point of `U`), which is the
electrostatic potential where the charge density vanishes: `E = -∇φ` and `∇ ⬝ E = ρ / ε₀ = 0`.
Then no point `x₀ ∈ U` is a strict local minimum of `φ`, and none is a strict local maximum,
where `x₀` is a strict local minimum when `φ x₀ < φ x` for all `x ≠ x₀` near `x₀`. Consequently,
for every charge `q ≠ 0` the potential energy `q * φ` of a test charge has no strict local minimum
in `U`.

Strictness matters: a constant potential has every point as a non-strict minimum. The statement
says nothing at a point carrying charge, where `φ` is not harmonic.

Source: Earnshaw's theorem of electrostatics, as in R. P. Feynman, R. B. Leighton and M. Sands,
*The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Section 5-2. -/
public theorem earnshaw_theorem (U : Set (EuclideanSpace ℝ (Fin 3))) (hU : IsOpen U)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (hφ : HarmonicOnNhd φ U) :
    (∀ x₀ ∈ U, ¬ ∀ᶠ x in 𝓝[≠] x₀, φ x₀ < φ x) ∧ (∀ x₀ ∈ U, ¬ ∀ᶠ x in 𝓝[≠] x₀, φ x < φ x₀) ∧
    ∀ q : ℝ, q ≠ 0 → ∀ x₀ ∈ U, ¬ ∀ᶠ x in 𝓝[≠] x₀, q * φ x₀ < q * φ x := by
  have hmin := no_strict_min U hU φ hφ
  have hmax : ∀ x₀ ∈ U, ¬ ∀ᶠ x in 𝓝[≠] x₀, φ x < φ x₀ := by
    intro x₀ hx₀ h
    apply no_strict_min U hU (-φ) hφ.neg x₀ hx₀
    simpa only [Pi.neg_apply, neg_lt_neg_iff] using h
  refine ⟨hmin, hmax, ?_⟩
  intro q hq x₀ hx₀ h
  rcases lt_or_gt_of_ne hq with hneg | hpos
  · apply hmax x₀ hx₀
    exact h.mono fun x hx => (mul_lt_mul_left_of_neg hneg).mp hx
  · apply hmin x₀ hx₀
    exact h.mono fun x hx => lt_of_mul_lt_mul_left hx hpos.le

end MathlibExt.Physics
