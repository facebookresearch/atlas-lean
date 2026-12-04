/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ProbabilityMassFunction.Expectation
public import MathlibExt.Probability.ProbabilityMassFunction.MapBind

/-!
# Expectation under a bind of probability mass functions

Two computation rules for `PMF.expect` on finite types, for multi-stage experiments such as the
trajectories of Markov chains and decision processes:

* `PMF.expect_bind`: the expectation of `g` under `p.bind f` is the expectation under `p` of
  `a ↦ (f a).expect g`, from the masses `PMF.toReal_bind_apply_of_fintype` of a bind;
* `PMF.expect_const_add`: the expectation of `a ↦ c + g a` is `c + p.expect g`.
-/

@[expose] public section

namespace PMF

variable {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

-- The expectation of `c + g` is `c` plus the expectation of `g`, on a finite type.
theorem expect_const_add [Finite α] (p : PMF α) (c : ℝ) (g : α → ℝ) :
    p.expect (fun a => c + g a) = c + p.expect g := by
  have := Fintype.ofFinite α
  rw [show (fun a => c + g a) = (fun _ => c) + g from rfl, expect_add, expect_const]

-- The expectation of `g` under `p.bind f` is the expectation under `p` of the expectations of `g`
-- under the `f a`, on finite types.
theorem expect_bind [Finite α] [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (p : PMF α) (f : α → PMF β) (g : β → ℝ) :
    (p.bind f).expect g = p.expect fun a => (f a).expect g := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  simp only [expect_eq_sum, toReal_bind_apply_of_fintype, Finset.sum_mul, Finset.mul_sum,
    mul_assoc]
  exact Finset.sum_comm

end PMF
