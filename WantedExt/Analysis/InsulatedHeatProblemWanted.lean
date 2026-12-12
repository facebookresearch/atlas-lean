/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Biophysics.CableTimeDependent
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Defs.Filter
public import MathlibExt.Probability.Diffusion.FokkerPlanckGradient

@[expose] public section

namespace MathlibExt.Analysis.InsulatedHeatProblemWanted

/-- **Heat problem on an interval with insulated ends.** For a wire of length `L > 0`,
constant thermal diffusivity `κ > 0`, and initial temperature profile `f`, `IsSolution u`
holds exactly when the temperature satisfies the following initial-boundary value problem.
In mathematical notation the arguments are space first, `u(x, t)`; Lean passes time first,
`u t x`. The spacetime function is `U q = u (q 1) (q 0)`, with coordinate `0` representing
space and coordinate `1` representing time.

On `0 < x < L`, `t > 0`, both `U` and its first spatial partial are differentiable, and
the heat equation `∂ₜu(x, t) = κ ∂ₓₓu(x, t)` holds, using
`MathlibExt.Probability.FokkerPlanck.pderiv`. These differentiability requirements ensure
that the partial derivatives have their differential meaning.
For every `t > 0`, the spatial derivatives at `0` and `L`, taken within `[0, L]`, exist
and equal zero: `∂ₓu(0, t) = ∂ₓu(L, t) = 0`.
For every `0 < x < L`, the initial value is `u(x, 0) = f(x)`. At each interior initial
point, `U` is jointly continuous within the physical domain `[0, L] × [0, ∞)`, so it
attains the initial data continuously as space and nonnegative time approach that point.

Source: Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, ed. 6,
version 6.11, §4.6.1, pp. 232–233 (wire, diffusivity, domain, insulation and initial data)
and §4.6.3, p. 238 (insulated-end problem),
https://www.jirka.org/diffyqs/diffyqs.pdf. -/
public def_wanted insulatedHeatProblem (L κ : ℝ) (f : ℝ → ℝ) (hL : 0 < L) (hκ : 0 < κ) :
    { IsSolution : (ℝ → ℝ → ℝ) → Prop //
      ∀ u, IsSolution u ↔
        let U : (Fin 2 → ℝ) → ℝ := fun q => u (q 1) (q 0);
        (∀ p : Fin 2 → ℝ, p 0 ∈ Set.Ioo (0 : ℝ) L → p 1 ∈ Set.Ioi (0 : ℝ) →
          DifferentiableAt ℝ U p ∧
            DifferentiableAt ℝ (MathlibExt.Probability.FokkerPlanck.pderiv 0 U) p) ∧
        (∀ p : Fin 2 → ℝ, p 0 ∈ Set.Ioo (0 : ℝ) L → p 1 ∈ Set.Ioi (0 : ℝ) →
          MathlibExt.Probability.FokkerPlanck.pderiv 1 U p =
            κ * MathlibExt.Probability.FokkerPlanck.pderiv 0
              (MathlibExt.Probability.FokkerPlanck.pderiv 0 U) p) ∧
        (∀ t ∈ Set.Ioi (0 : ℝ),
          HasDerivWithinAt (u t) 0 (Set.Icc 0 L) 0 ∧
            HasDerivWithinAt (u t) 0 (Set.Icc 0 L) L) ∧
        (∀ x ∈ Set.Ioo (0 : ℝ) L, u 0 x = f x) ∧
        ∀ p : Fin 2 → ℝ, p 0 ∈ Set.Ioo (0 : ℝ) L → p 1 = 0 →
          ContinuousWithinAt U {q : Fin 2 → ℝ | q 0 ∈ Set.Icc (0 : ℝ) L ∧ 0 ≤ q 1} p }

end MathlibExt.Analysis.InsulatedHeatProblemWanted
