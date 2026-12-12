/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.ReactionClosureNonsemilinear
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! # Boundary and explicit cycle tests for the nonsemilinear example -/

open ReactionNetworkAlgebra ReactionNetworkAlgebra.Network
open MathlibExt.Biology.Dynamics.ComplexBalanced

-- One full cycle costs one phase counter increment and doubles the initial pool.
example : ([(0 : Fin 4), 1, 2, 3].map (pair doubling)).prod =
    ⟨![1, 0, 1, 0, 0], ![1, 0, 2, 0, 1]⟩ := by
  apply ReactionPair.ext <;> funext i <;> fin_cases i <;> rfl

-- The witness is a finite network, with no null reaction, in the usual additive count space.
example : ∃ N : ReactionNetwork (Fin 5) (Fin 4), (∀ j, N.src j ≠ N.prod j) ∧
    ¬ IsSemilinearSet {p : (Fin 5 → ℕ) × (Fin 5 → ℕ) | ⟨p.1, p.2⟩ ∈ closure N} := by
  exact ⟨doubling, by decide, not_isSemilinearSet_doubling_closure⟩
