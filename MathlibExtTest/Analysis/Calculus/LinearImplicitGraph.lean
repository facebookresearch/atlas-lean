/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.LinearImplicitGraph
import Mathlib.Analysis.Calculus.FDeriv.Linear

open ImplicitGraph Filter
open scoped Topology

private def addRow : ℤ × ℤ →ₗ[ℤ] ℤ := LinearMap.fst ℤ ℤ ℤ + LinearMap.snd ℤ ℤ ℤ

private lemma right_block :
    addRow.comp (LinearMap.inr ℤ ℤ ℤ) = (LinearEquiv.refl ℤ ℤ).toLinearMap := by
  ext
  simp [addRow]

-- Solve a nonzero level in an integer module and substitute the proposed solution back in.
example (x y : ℤ) : (x + y = 3 → y = 3 - x) ∧ (y = 3 - x → x + y = 3) := by
  have H := apply_eq_iff_of_snd_block_equiv addRow (LinearEquiv.refl ℤ ℤ) right_block x y 3
  simpa [addRow] using And.intro H.mp H.mpr

-- On the zero level the graph has slope minus one.
example (x : ℤ) : (x, -x) ∈ addRow.ker := by
  rw [ker_eq_graph_of_snd_block_equiv addRow (LinearEquiv.refl ℤ ℤ) right_block,
    LinearMap.mem_graph_iff]
  simp [addRow]

-- A nonzero offset of the implicit graph does not change its derivative.
example {T : ℝ →L[ℝ] ℝ} (hg : HasFDerivAt (fun t : ℝ => 3 - t) T 0) :
    T = -ContinuousLinearMap.id ℝ ℝ := by
  let A := ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ
  have hB : A ∘L ContinuousLinearMap.inr ℝ ℝ ℝ =
      (ContinuousLinearEquiv.refl ℝ ℝ).toContinuousLinearMap := by
    ext
    simp [A]
  have hl : ∀ᶠ t : ℝ in 𝓝 0, A (t, 3 - t) = 3 := by
    apply Eventually.of_forall
    intro t
    simp [A]
  have H := fderiv_eq_of_locally_constant_graph (H := A) A.hasFDerivAt hg hl
    (ContinuousLinearEquiv.refl ℝ ℝ) hB
  rw [H]
  ext
  simp [A]
