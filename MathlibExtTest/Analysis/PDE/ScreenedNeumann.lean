/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.ScreenedNeumann

/-! With no decay the Neumann pairing cannot distinguish two different constant fields. -/

@[expose] public section

open ScreenedNeumann

example {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (c d : ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    pairing Ω 0 (fun _ => c) φ = pairing Ω 0 (fun _ => d) φ := by
  simp [pairing, gradient]
