/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.MorseTheorySharedDefs

namespace MathlibExt.Geometry.MorseTheoryShared

open scoped Manifold ContDiff

/-- A constant function on the real line has a critical point everywhere. -/
example (c x : ℝ) : IsCriticalPoint 𝓘(ℝ, ℝ) (fun _ : ℝ => c) x := by
  simp [IsCriticalPoint]

/-- Being a critical point of `id` on `ℝ` unfolds to the derivative condition. -/
example (x : ℝ) :
    IsCriticalPoint 𝓘(ℝ, ℝ) (id : ℝ → ℝ) x ↔
      mfderiv 𝓘(ℝ, ℝ) (modelWithCornersSelf ℝ ℝ) (id : ℝ → ℝ) x = 0 := by
  rfl

/-- Nondegeneracy is a critical point plus a trivial Hessian kernel. -/
example (f : ℝ → ℝ) (x : ℝ) :
    IsNondegenerateCritical 𝓘(ℝ, ℝ) f x ↔
      IsCriticalPoint 𝓘(ℝ, ℝ) f x ∧
        ∀ v : ℝ, (∀ w : ℝ, localHessian 𝓘(ℝ, ℝ) f x ![v, w] = 0) → v = 0 := by
  rfl

/-- The Morse count is the cardinality of the critical points of a given index. -/
example (f : ℝ → ℝ) (k : ℕ) :
    morseCount 𝓘(ℝ, ℝ) f k =
      {x : ℝ | IsCriticalPoint 𝓘(ℝ, ℝ) f x ∧ morseIndex 𝓘(ℝ, ℝ) f x = k}.ncard := by
  rfl

/-- The Betti number is the real rank of singular homology. -/
example (k : ℕ) :
    bettiNumber ℝ k =
      Module.finrank ℝ
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj
            (ModuleCat.of ℝ ℝ)).obj (TopCat.of ℝ)) := by
  rfl

end MathlibExt.Geometry.MorseTheoryShared
