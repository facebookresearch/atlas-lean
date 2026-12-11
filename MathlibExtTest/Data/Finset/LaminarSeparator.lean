/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Data.Finset.LaminarSeparator
import Mathlib.Data.Fintype.Fin

open Finset

/-! Separating `{0, 2}` from `{3, 4}` must keep `1` with `0` to respect the cluster `{0, 1}`. -/

example : ∃ D : Finset (Fin 5), {0, 2} ⊆ D ∧ Disjoint D {3, 4} ∧ 1 ∈ D := by
  let F : Finset (Finset (Fin 5)) := {{0, 1}}
  obtain ⟨D, ha, hb, hlam⟩ := exists_laminar_separator (F := F) (A := {0, 2}) (B := {3, 4})
    (by decide) (by decide) (by decide)
  refine ⟨D, ha, hb, ?_⟩
  rcases hlam {0, 1} (by decide) with h | h | h
  · exact h (by decide)
  · exact absurd (h (ha (show (2 : Fin 5) ∈ ({0, 2} : Finset _) by decide))) (by decide)
  · exact (disjoint_left.mp h (show (0 : Fin 5) ∈ ({0, 1} : Finset _) by decide)
      (ha (by decide))).elim
