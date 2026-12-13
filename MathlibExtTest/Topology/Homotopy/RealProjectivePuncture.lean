/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.RealProjectivePuncture
import Mathlib.Tactic

open RealProjectivePuncture Projectivization
open scoped LinearAlgebra.Projectivization

-- Maps out of the coordinate hyperplane extend, without changing their values there.
example (n : ℕ) {Y : Type} [TopologicalSpace Y] (f : C(ℙ ℝ (Fin n → ℝ), Y)) :
    ∃ g : C(↥({pole n}ᶜ : Set (ℙ ℝ (Fin (n + 1) → ℝ))), Y),
      g.comp (puncturedEquiv n).toFun = f := by
  exact ⟨f.comp (puncturedEquiv n).invFun, ContinuousMap.ext fun p ↦
    congrArg f (puncturedEquiv_left n p)⟩
