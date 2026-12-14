/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Dynamics.ProjectiveSpaceSelfMapLift

open MathlibExt.Dynamics.RepellingPeriodicPointsProjectiveSpaceAMR119Problem0065Wanted

-- The coordinate polynomials lift the identity of `ℙᵏ`.
example (k : ℕ) (x : Fin (k + 1) → ℂ) : liftMap (fun i => MvPolynomial.X i) x = x := by
  funext i
  simp [liftMap]

-- They form a homogeneous lift of degree `1`: the identity of `ℙᵏ` is a holomorphic self-map.
example (k : ℕ) : IsHolomorphicSelfMapLift (k := k) (fun i => MvPolynomial.X i) 1 := by
  refine ⟨fun i => MvPolynomial.isHomogeneous_X ℂ i, fun x hx => ?_⟩
  funext i
  simpa [liftMap] using congrFun hx i
