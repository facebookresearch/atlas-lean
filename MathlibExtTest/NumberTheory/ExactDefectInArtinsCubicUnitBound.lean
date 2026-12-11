/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ExactDefectInArtinsCubicUnitBound

open MetaMathlibExt

example : ∃ x : ℕ → ℝ, StrictAnti (fun n ↦ 15+12*(x n)^3-4*(x n)^6) := by
  obtain ⟨x,_,E,D,_,_⟩ :=
    the_exact_asymptotic_defect_in_artins_bound_for_a_family_of_cubic_order_units
  exact ⟨x,(funext E) ▸ D⟩
