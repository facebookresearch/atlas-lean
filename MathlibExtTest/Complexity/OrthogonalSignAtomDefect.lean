/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OrthogonalSignAtomDefect
import Mathlib.Tactic.NormNum

open MathlibExt.Probability Finset
open scoped BigOperators

example {X I : Type*} [Fintype X] [Fintype I] [Nonempty I] [DecidableEq X] [DecidableEq I]
    (p : X → ℝ) (v : X → I → ℝ) (hp : ∀ x, 0 ≤ p x) (sgn : ∀ x i, v x i ^ 2 = 1)
    (orth : ∀ i j, (∑ x, p x * (v x i * v x j)) = if i = j then 1 else 0)
    (a x : X) (sat : p a = 1 / Fintype.card I) (different : x ≠ a) (positive : 0 < p x) :
    ∑ i, v a i * v x i = 0 :=
  (orthogonal_sign_atom_defect p v hp sgn orth a).2.2.mp sat x different positive
