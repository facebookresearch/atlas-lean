/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.AnalyticLocalDiffeomorph

/-!
# Tests for `AnalyticAt.isLocalDiffeomorphAt`
-/

@[expose] public section

open scoped ContDiff Manifold

#check @AnalyticAt.isLocalDiffeomorphAt

/-- The identity of `ℂ` is a local biholomorphism at `0`. -/
example : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (fun z : ℂ ↦ z) 0 :=
  analyticAt_id.isLocalDiffeomorphAt (by simp)
