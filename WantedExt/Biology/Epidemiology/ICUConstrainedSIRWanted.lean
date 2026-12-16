/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.ICUConstrainedSIR

/-!
# Trajectories of the ICU-constrained SIR system under measurable controls

The controlled SIR system, its admissible controls, its trajectories and the invariant
triangle are in `Domains.Biology.Epidemiology.ICUConstrainedSIR`, together with uniqueness of
trajectories (`IsSolution.eq_of_initial`), invariance of the triangle (`IsSolution.mem_triangle`)
and existence for constant controls (`exists_isSolution_const`). Existence for an arbitrary
measurable control (a Carathéodory solution of an equation with a discontinuous time
dependence) is recorded below.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ICUConstrainedSIRWanted

open Domains.Biology.Epidemiology.ICUConstrainedSIR

/-- **Existence of controlled SIR trajectories** (Freddi and Goreac). Let `γ > 0`, let
`uMax < β`, and let `u` be an admissible control with bound `uMax` (Lebesgue measurable, with
values in `[0, uMax]`). For every initial state `(s₀, i₀)` of the triangle
`𝕋 = {(s, i) ∈ (0, 1]² : s + i ≤ 1}`, the system `s' = -(β - u) s i`,
`i' = (β - u) s i - γ i` has a trajectory on `[0, ∞)` in the Carathéodory sense (`IsSolution`)
with `s(0) = s₀` and `i(0) = i₀`.
Source: L. Freddi and D. Goreac, *Infinite horizon optimal control of a SIR epidemic under an
ICU constraint*, Journal of Convex Analysis 31(2) (2024), 525–562; preprint arXiv:2306.10513,
Theorem 2.1. -/
theorem_wanted exists_isSolution {β γ uMax : ℝ} {u : ℝ → ℝ} (hγ : 0 < γ) (huβ : uMax < β)
    (hu : IsAdmissible uMax u) {x : ℝ × ℝ} (hx : x ∈ triangle) :
    ∃ s i : ℝ → ℝ, IsSolution β γ u s i ∧ s 0 = x.1 ∧ i 0 = x.2

end WantedExt.Biology.Epidemiology.ICUConstrainedSIRWanted
