/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.SparsePatternBlocks
import Mathlib.Tactic.FinCases

/-! # Transversals, specializations, and a genuinely permuted block decomposition -/

open Matrix MetaMathlibExt.Matrix

/-- The two off-diagonal entries are allowed; the diagonal entries are forbidden.

Sources: original two-by-two test pattern for permutation transversals. -/
private abbrev cross (i j : Fin 2) : Prop := i ≠ j

example : (patternMatrix cross).det ≠ 0 := by
  apply (pattern_det_ne_zero_iff _).2
  refine ⟨Equiv.swap 0 1, ?_⟩
  intro j
  fin_cases j <;> decide

example : MvPolynomial.eval (fun p : Fin 2 × Fin 2 ↦ (!![0, 2; 3, 0] : Matrix _ _ ℝ) p.1 p.2)
    (patternMatrix cross).det = -6 := by
  rw [eval_pattern_det cross !![0, 2; 3, 0]]
  · norm_num [det_fin_two]
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [cross]

example (x y : ℝ) : (!![0, x; y, 0]).det = -(x * y) := by
  simp [det_fin_two]
