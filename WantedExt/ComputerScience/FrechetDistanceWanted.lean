/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Geometry.FrechetDistance
public import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Cslib.Algorithms.Lean.Geometry

open unitInterval

/-- **Fréchet distance of continuous curves in Euclidean space.** For continuous curves
`π, σ : [0, 1] → ℝᵈ`, the Fréchet distance is the infimum, over pairs of continuous
bijections of the unit interval fixing both endpoints, of the maximum Euclidean separation
`‖π (f t) - σ (g t)‖` over the whole interval. The inner maximum is expressed by
`IsGreatest`; it is attained because the separation is continuous on a compact interval.

S. Har-Peled, *Geometric Approximation Algorithms*, revised online Chapter 33,
§33.1.3 and Definition 33.1.6,
https://sarielhp.org/book/chapters/frechet.pdf. -/
public theorem_wanted continuousFrechetDistance_eq_inf_max (d : ℕ)
    (c₁ c₂ : C(I, EuclideanSpace ℝ (Fin d))) :
    continuousFrechetDistance c₁ c₂ =
      sInf {r : ℝ | ∃ f g : CurveReparameterization,
        IsGreatest
          (Set.range fun t : I => ‖c₁ (f.toContinuousMap t) - c₂ (g.toContinuousMap t)‖) r}

end Cslib.Algorithms.Lean.Geometry
