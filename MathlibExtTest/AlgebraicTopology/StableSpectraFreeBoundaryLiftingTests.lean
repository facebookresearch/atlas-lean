/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.AlgebraicTopology.StableSpectraInfinitySource

/-! # Tests: free boundary images lift against level trivial fibrations -/

set_option autoImplicit false

noncomputable section

open CategoryTheory MathlibExt.SpectraSource
open MathlibExt.AlgebraicTopology.StableSpectraInfinitySource

/-- At spectrum level `2` and simplex dimension `1`, the free boundary image lifts against every
level trivial fibration. -/
example {X Y : SymmetricSpectrum} (f : X ⟶ Y) (hf : IsLevelTrivialFibration f) :
    HasLiftingProperty
      ((PointedSSet.addBasepoint ⋙ SymmetricSpectrum.free 2).map (SSet.boundary 1).ι) f :=
  free_addBasepoint_boundary_hasLiftingProperty 2 1 f hf

/-- The degree-zero instance. -/
example {X Y : SymmetricSpectrum} (f : X ⟶ Y) (hf : IsLevelTrivialFibration f) :
    HasLiftingProperty
      ((PointedSSet.addBasepoint ⋙ SymmetricSpectrum.free 0).map (SSet.boundary 0).ι) f :=
  free_addBasepoint_boundary_hasLiftingProperty 0 0 f hf
