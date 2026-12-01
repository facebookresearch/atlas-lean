/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Approximation.ChebyshevSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! # Tails of Chebyshev projections -/

namespace MathlibExt.Analysis.Approximation.ChebyshevInterpolationWanted

open Polynomial

/-- **Chebyshev projection error as a series tail.** For a function that is Lipschitz on
$[-1,1]$, at any $x \in [-1,1]$ the error of its degree-$n$ Chebyshev projection is the sum
of the terms of its Chebyshev series of indices $n+1,n+2,\ldots$. -/
public theorem hasSum_chebCoeff_tail_of_lipschitz {f : ℝ → ℂ} {L : NNReal}
    (hf : LipschitzOnWith L f (Set.Icc (-1) 1)) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) :
    HasSum (fun k : ℕ ↦
      chebCoeff f (k + (n + 1)) * (((Chebyshev.T ℝ (k + (n + 1))).eval x : ℝ) : ℂ))
      (f x - chebProj f n x) := by
  exact (hasSum_nat_add_iff' (n + 1)).mpr ((hasSum_chebCoeff_of_lipschitz hf).2 x hx)

end MathlibExt.Analysis.Approximation.ChebyshevInterpolationWanted
