/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Global stability of coexistence in the additional-food predator–pest model

In the additional-food predator–pest model of `Domains.Biology.Ecology.AdditionalFoodPredatorPest`,
with `δ̂ = δ - β ξ / (1 + α ξ)`: if `δ̂ > 0`, a positive coexistence equilibrium exists and
`γ < (1 + α ξ) (β + δ̂) / (β - δ̂)`, then the coexistence equilibrium is globally asymptotically
stable for positive initial data. The positive equilibria, the inequalities that the hypotheses
force, the comparison with the classical condition `γ < 1 + α ξ`, and the local exponential
stability of the equilibrium, hence its Lyapunov stability
(`coexistence_isLocallyExponentiallyStable`), are proved in
`Domains.Biology.Ecology.AdditionalFoodCoexistence`. What is missing is the global attraction.
The Poincaré–Bendixson theorem is in the library, but the nonexistence of periodic orbits up to the
threshold is not. `rosenzweigMacArthur_reduction` derives the global attraction, for every `ξ` and
up to `γ ≤ 1 + α ξ + 2 x*`, from case (ii) as listed by Cheng for the Rosenzweig–MacArthur model,
the wanted theorem `Params.tendsto_coexistenceEq` of
`WantedExt.Biology.Ecology.RosenzweigMacArthurWanted`.

Source: U. Verma, A. Banerjee and R. D. Parshad, "T(w)o Patch or Not T(w)o Patch: A Novel
Biocontrol Model", Mathematical Methods in the Applied Sciences 49 (2026), 14697–14743; numbering
as in arXiv:2310.17003v2: Theorem 3 and Corollary 1 (Section 2).
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Domains.Biology.Ecology.AdditionalFoodCoexistence

@[expose] public section

namespace WantedExt.Biology.Ecology.AdditionalFoodCoexistenceWanted

open Domains.Biology.Ecology.AdditionalFoodPredatorPest
open Domains.Biology.Ecology.AdditionalFoodCoexistence
open MathlibExt.Analysis.ODE
open Filter Topology

/-- **Global stability of coexistence in the additional-food predator–pest model.** Let
`δ̂ = δ - β ξ / (1 + α ξ)`. Suppose that `δ̂ > 0`, that `(x, y)` is a positive equilibrium
(`x, y > 0` and the field vanishes at `(x, y)`), and that
`γ < (1 + α ξ) (β + δ̂) / (β - δ̂)`. Then `(x, y)` is globally asymptotically stable for positive
initial data: it is Lyapunov stable, and every solution on `[0, ∞)` with `x(0) > 0` and
`y(0) > 0` converges to it.

The source's version: Verma, Banerjee and Parshad state the conclusion for `α > 0` (additional
food of quality `1 / α`) under `γ < (1 + α ξ) (β + δ̂) / (β - δ̂)` alone (Corollary 1), without
assuming `δ̂ > 0` or that a positive equilibrium exists. That version fails without `δ̂ > 0`: when
`δ̂ < 0` and `δ < β`, every solution with positive initial densities has `y(t) → ∞` (part 1 of
`Domains.Biology.Ecology.AdditionalFoodPredatorPest.infiniteTime_blowUp`); for instance `γ = 1/2`,
`β = 1`, `δ = 1/2`, `α = 1/2` and `ξ = 2` give `δ̂ = -1/2` and the threshold `2/3 > γ`.

Source: U. Verma, A. Banerjee and R. D. Parshad, Mathematical Methods in the Applied Sciences 49
(2026), 14697–14743, arXiv:2310.17003v2, Section 2.3, Theorem 3 with `q₁ = 0`, and Section 2.4,
Corollary 1. -/
public theorem_wanted coexistence_globallyAsymptoticallyStable (p : Params)
    (hδ : 0 < effectiveDeath p) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hE : p.field (x, y) = 0)
    (hγ : p.γ < (1 + p.α * p.ξ) * (p.β + effectiveDeath p) / (p.β - effectiveDeath p)) :
    IsLyapunovStable p.field (x, y) ∧
      ∀ z : ℝ → ℝ × ℝ, p.IsSolution z → 0 < (z 0).1 → 0 < (z 0).2 →
        Tendsto z atTop (𝓝 (x, y))

end WantedExt.Biology.Ecology.AdditionalFoodCoexistenceWanted
