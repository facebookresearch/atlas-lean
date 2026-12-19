/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TraceAndInvariantLinesAboveLevelTwentyOne

open Matrix MetaMathlibExt

example : ∃ s : Set (Matrix.SpecialLinearGroup (Fin 2) (ZMod (21 ^ 2))),
    s.ncard = 441 := by
  obtain ⟨H, _⟩ := trace_fibers_and_invariant_lines_above_conrads_matrix_modulo_twenty_one 1
  exact ⟨_, (H 20 (by decide)).1⟩
