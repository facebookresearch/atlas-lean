/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.ProjectiveCoincidence
import Mathlib.Tactic

noncomputable section
open ProjectiveCoincidence Metric Projectivization
open scoped LinearAlgebra.Projectivization
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- A continuous map must not only fix a point: it coincides somewhere with any given
-- homeomorphism, which is not required to act on homogeneous coordinates linearly.
example (k : ℕ) (h : Module.finrank ℝ E = 2 * k + 1) (f : C(ℙ ℝ E, ℙ ℝ E))
    (e : ℙ ℝ E ≃ₜ ℙ ℝ E) : ∃ L, f L = e L := by
  let g : C(ℙ ℝ E, ℙ ℝ E) := ⟨e.symm, e.symm.continuous⟩
  obtain ⟨L, eq⟩ := fixed_line k h (g.comp f)
  exact ⟨L, (e.apply_symm_apply (f L)).symm.trans (congrArg e eq)⟩

-- The dimension-zero sphere has two points, so the sign in the alternative is necessary.
example : (∃ x : sphere (0 : ℝ) 1, -x = x ∨ -x = -x) ∧
    ¬ ∃ x : sphere (0 : ℝ) 1, -x = x := by
  refine ⟨sphere_alternative 0 (by simp) ⟨Neg.neg, continuous_neg⟩, ?_⟩
  rintro ⟨x, h⟩; exact ne_neg_of_mem_unit_sphere ℝ x h.symm

end
