/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.LinearStencilSupport
import Mathlib.Data.Fintype.Basic

open MathlibExt.Numerical

private noncomputable def selector : ℕ →₀ ℤ := Finsupp.single 2 3

example (s : Set ℕ) : DependsOn (evalStencilRow selector) s ↔ 2 ∈ s := by
  rw [dependsOn_evalStencilRow_iff]
  simp [selector]

example : evalStencilRow selector (Finsupp.single 2 1) = 3 := by
  simp [selector]

private noncomputable def addBoth : Bool →₀ ℤ := Finsupp.single false 1 + Finsupp.single true 1
private noncomputable def oppositeReads (i : Bool) : ℕ →₀ ℤ :=
  Finsupp.single 0 (if i then -1 else 1)

-- Both intermediate rows read site zero, but the composed output has no essential read.
example : (∀ i, 0 ∈ (oppositeReads i).support) ∧
    DependsOn (fun u => evalStencilRow addBoth (fun i => evalStencilRow (oppositeReads i) u)) ∅ := by
  refine ⟨?_, (dependsOn_twoStencilRows_iff addBoth oppositeReads ∅).2 ?_⟩
  · intro i
    cases i <;> simp [oppositeReads]
  · intro j hj
    exfalso
    apply hj
    have all : (Finset.univ : Finset Bool) = {false, true} := by
      ext b
      cases b <;> simp
    rw [evalStencilRow,
      Finsupp.sum_fintype _ (fun i a => a * oppositeReads i j) (fun _ => zero_mul _),
      all, Finset.sum_pair (by decide)]
    by_cases he : j = 0
    · subst j
      simp [addBoth, oppositeReads]
    · have hzero (i : Bool) : oppositeReads i j = 0 := by simp [oppositeReads, he]
      simp only [hzero, mul_zero, add_zero]
