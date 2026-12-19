/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.IntegerReplicateVarianceAllocation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

example {I : Type*} [Fintype I] [Nonempty I] (a : I → ℝ) (nn : ∀ i,0≤a i) (m : I → ℕ)
    (i j : I) (has : 0<m i) :
    let g := fun i (t : ℕ) => a i/(((t:ℝ)+1)*(t+2))
    g i (m i-1)<g j (m j) → ∃ q : I → ℕ,(∑ l,q l)=∑ l,m l ∧
      (∑ l,a l/((q l:ℝ)+1))<∑ l,a l/((m l:ℝ)+1) := by
  intro g gt; by_contra! no
  have all := (integer_replicate_variance_allocation a nn m).1.mp no
  exact gt.not_ge (all i j has)
