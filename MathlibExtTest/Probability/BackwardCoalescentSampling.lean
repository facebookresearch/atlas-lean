/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BackwardCoalescentSampling
import Mathlib.Tactic

/-! # A reset and a flip: an asymmetric backward sample

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §2.4.2 pp. 35–37 gives a fixed-horizon row-walk context. This
example contrasts stationary backward stopping with conditioning on a one-map deadline. -/

open MathlibExt.Probability.BackwardSample Matrix Finset

private noncomputable def p (a : Bool) : ℝ := if a then 2 / 3 else 1 / 3
private def update (a x : Bool) := if a then !x else false
private lemma pos a : 0 ≤ p a := by cases a <;> norm_num [p]
private lemma norm : ∑ a, p a = 1 := by norm_num [p]
private lemma tail1 : unresolved p update 1 = 2 / 3 := by
  norm_num [unresolved, avg, update, p, Bool.exists_bool, Bool.forall_bool, Function.comp_def]

-- Coalescing at length one forces false; both states have positive unconditional stopped mass.
example : first p update false 1 = 1 / 3 ∧ first p update true 1 = 0 := by
  norm_num [first, avg, update, p, Bool.forall_bool, Bool.exists_bool]

example : output p update false = 3 / 5 ∧ output p update true = 2 / 5 := by
  let law (x : Bool) : ℝ := if x then 2 / 5 else 3 / 5
  have e := unique p update pos norm (by decide : 0 < 1) (by rw [tail1]; norm_num) law
    (by norm_num [law]) (by funext x; cases x <;>
      norm_num [law, vecMul, dotProduct, kernel, update, p])
  exact ⟨(congrFun e false).symm, (congrFun e true).symm⟩

-- Forward exposure: flips before the first reset are bijective, then the reset outputs false.
example (k : ℕ) : Function.Injective ((update true)^[k]) ∧
    (update false ∘ (update true)^[k]) = fun _ ↦ false := by
  exact ⟨(show Function.Injective (update true) by decide +kernel).iterate k, rfl⟩

example : (∑' n, unresolved p update n) ≤ 3 := by
  have h := (cost p update pos norm (by decide : 0 < 1) (by rw [tail1]; norm_num)).2.2
  norm_num [tail1] at h; exact h
