/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-! # Mean-field microtubule length regulation -/

@[expose] public section

namespace WantedExt.Biology.MicrotubuleLengthWanted

open Filter Set
open scoped Topology

/-- Parameters after scaling length by `L₀` and time by `1 / λ⁺_{s→g}`.
The indices `0` and `1` denote plus and minus ends. Speeds are divided by
`L₀ * λ⁺_{s→g}`; all rates are divided by `λ⁺_{s→g}`. Thus `rescue 0 = 1`,
`tubulin = T_tot / L₀`, `halfSaturation = F_{1/2} / L₀`, and
`strength = γ * L₀ / λ⁺_{s→g}`. The characteristic length is now `ℓ₀ = 1`,
and the source's `η⁺` and `η⁻` are `strength / catastrophe 0` and
`strength / catastrophe 1`. -/
structure Parameters where
  count : ℕ
  tubulin : ℝ
  halfSaturation : ℝ
  growth : Fin 2 → ℝ
  shrink : Fin 2 → ℝ
  rescue : Fin 2 → ℝ
  catastrophe : Fin 2 → ℝ
  minimumCatastrophe : ℝ
  strength : ℝ

/-- The nondimensional mean-field vector field. A state is `(ℓ, g)` with
`g 0 = g⁺` and `g 1 = g⁻`. The critical length is `shrink 0 * log 2`, since
`rescue 0 = 1`. Clamping shape-function arguments at zero extends their
nonnegative domains to the ambient real state space. On the physical box
this is exactly the source's system. The common catastrophe floor is scaled
by the plus-end rescue rate; the minus-end rescue rate remains in its equation. -/
noncomputable def field (p : Parameters) (φ ψ : ℝ → ℝ)
    (x : ℝ × (Fin 2 → ℝ)) : ℝ × (Fin 2 → ℝ) :=
  ((p.growth 0 * x.2 0 + p.growth 1 * x.2 1) *
      (p.tubulin - p.count * x.1) / (p.halfSaturation + p.tubulin - p.count * x.1) -
    (p.shrink 0 * (1 - x.2 0) + p.shrink 1 * (1 - x.2 1)) *
      ψ (max x.1 0 / (p.shrink 0 * Real.log 2)),
    fun i => (1 - x.2 i) * p.rescue i - x.2 i *
      max p.minimumCatastrophe (p.catastrophe i + p.strength * φ (max x.1 0)))

/-- The open physical box `(0, T̃ / N) × (0, 1) × (0, 1)`. -/
def stateSpace (p : Parameters) : Set (ℝ × (Fin 2 → ℝ)) :=
  {x | x.1 ∈ Ioo 0 (p.tubulin / p.count) ∧ ∀ i, x.2 i ∈ Ioo 0 1}

/-- The mean-field microtubule model has a unique global forward solution for
each interior initial state, its closed physical box is forward invariant
(also for boundary initial states and solutions on finite time intervals),
and it has exactly one interior equilibrium.

The shape function `φ` is continuous and non-decreasing, and locally Lipschitz on
[0, ∞), with `φ 0 = -1`, `φ 1 = 0`, and derivative `1` at `1`.
The remaining assumptions on `φ` and `ψ` are those of Definitions 2.1 and 3.1.
Here “increasing” for `ψ` is read strictly, as in the positive-shrinkage
argument of Proposition 3.3. Local Lipschitz regularity of `φ` is required
for uniqueness of solutions. No Weibull specialization is imposed.

Sources: Anna C. Nelson, Melissa M. Rolls, Maria-Veronica Ciocanel, Scott A.
McKinley, “Minimal Mechanisms of Microtubule Length Regulation in Living
Cells”, Bulletin of Mathematical Biology 86 (2024), 58,
https://doi.org/10.1007/s11538-024-01279-z; arXiv:2310.13666, Definitions 2.1,
3.1 and 3.2 and Proposition 3.3, https://doi.org/10.48550/arXiv.2310.13666. -/
theorem_wanted exists_unique_global_solution_and_equilibrium
    (p : Parameters) (φ ψ : ℝ → ℝ)
    (hcount : 0 < p.count) (htubulin : (p.count : ℝ) < p.tubulin)
    (hhalfSaturation : 0 < p.halfSaturation)
    (hgrowth : ∀ i, 0 < p.growth i) (hshrink : ∀ i, 0 < p.shrink i)
    (hrescue : ∀ i, 0 < p.rescue i) (hrescuePlus : p.rescue 0 = 1)
    (hminimum : 0 < p.minimumCatastrophe)
    (hcatastrophe : ∀ i, p.minimumCatastrophe < p.catastrophe i)
    (hstrength : 0 ≤ p.strength)
    (hφcontinuous : ContinuousOn φ (Ici 0)) (hφmono : MonotoneOn φ (Ici 0))
    (hφzero : φ 0 = -1) (hφone : φ 1 = 0) (hφderiv : HasDerivAt φ 1 1)
    (hφlip : LocallyLipschitzOn (Ici 0) φ)
    (hψsmooth : ContDiffOn ℝ 1 ψ (Ici 0)) (hψmono : StrictMonoOn ψ (Ici 0))
    (hψrange : ∀ u ∈ Ici 0, ψ u ∈ Icc 0 1) (hψzero : ψ 0 = 0)
    (hψlimit : Tendsto ψ atTop (𝓝 1)) :
    (∀ x₀ ∈ stateSpace p, ∃ x : ℝ → ℝ × (Fin 2 → ℝ),
      x 0 = x₀ ∧ IsIntegralCurveOn x (fun _ => field p φ ψ) (Ici 0) ∧
      ∀ y : ℝ → ℝ × (Fin 2 → ℝ), y 0 = x₀ →
        IsIntegralCurveOn y (fun _ => field p φ ψ) (Ici 0) → EqOn y x (Ici 0)) ∧
    (∀ b : ℝ, 0 ≤ b → ∀ x : ℝ → ℝ × (Fin 2 → ℝ),
      IsIntegralCurveOn x (fun _ => field p φ ψ) (Icc 0 b) →
      x 0 ∈ closure (stateSpace p) → ∀ t ∈ Icc 0 b, x t ∈ closure (stateSpace p)) ∧
    (∃! x : ℝ × (Fin 2 → ℝ), x ∈ stateSpace p ∧ field p φ ψ x = 0)

end WantedExt.Biology.MicrotubuleLengthWanted
