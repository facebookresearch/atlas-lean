/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.PuncturedEquatorialFold
import Mathlib.Tactic

open EquatorialAntipodes AlgebraicTopology
open scoped LinearAlgebra.Projectivization

-- Every continuous observation on the upper hemisphere extends over the punctured quotient.
example (n : ℕ) {Y : Type} [TopologicalSpace Y]
    (f : C(ℙ ℝ (Fin (n + 1 + 1) → ℝ), Y)) :
    ∃ g : C(↥({project (n + 1) (southPt (n + 1))}ᶜ : Set (Space (n + 1))), Y),
      g.comp (puncturedHemisphere (n + 1)) = f := by
  obtain ⟨r, l, _⟩ := punctured_retract n
  exact ⟨f.comp r, ContinuousMap.ext fun a ↦ congrArg f (l a)⟩
