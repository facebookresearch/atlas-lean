/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.LeastAtomMomentStability
import Mathlib.Tactic.NormNum

open MathlibExt.Probability Finset
open scoped BigOperators

example {I : Type*} [Fintype I] [Nonempty I] (w x : I → ℝ) (l : ℝ) (hl : 0 < l)
    (hw : ∀ i, l ≤ w i) (pos : 0 < ∑ i, w i * x i^2) (j k : I) (ne : j ≠ k)
    (hj : x j ≠ 0) (hk : x k ≠ 0) : l * (∑ i, w i*x i^4) < (∑ i, w i*x i^2)^2 := by
  have t := least_atom_moment_stability w x l hl hw pos
  refine lt_of_le_of_ne t.1 fun eq => ?_
  obtain ⟨a, _, van⟩ := t.2.1.mp eq
  by_cases h : j = a
  · exact hk (van k (h ▸ ne.symm))
  · exact hj (van j h)
