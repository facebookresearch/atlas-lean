/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Probabilities of `map` and `bind` on a finite type

For a probability mass function `p` on a finite type `α`, the probabilities of `p.map f` and of
`p.bind g`, after `ENNReal.toReal`, are finite sums over `α` of real numbers.

## Main results

* `PMF.toReal_map_apply_of_fintype`: `((p.map f) b).toReal = ∑ a, (p a).toReal * [f a = b]`.
* `PMF.toReal_bind_apply_of_fintype`:
  `((p.bind g) b).toReal = ∑ a, (p a).toReal * ((g a) b).toReal`.
-/

@[expose] public section

namespace PMF

open Finset
open scoped ENNReal

/-- The probability that the image of `p` under `f` is `b`, as a real number, is the sum of the
probabilities of the points of the finite type `α` that `f` sends to `b`. -/
theorem toReal_map_apply_of_fintype {α β : Type*} [Fintype α] [DecidableEq β] (p : PMF α)
    (f : α → β) (b : β) :
    ((p.map f) b).toReal = ∑ a, (p a).toReal * if f a = b then 1 else 0 := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun a _ ↦ by
    split_ifs <;> simp [PMF.apply_ne_top]]
  refine sum_congr rfl fun a _ ↦ ?_
  by_cases h : f a = b <;> simp [h, Ne.symm]

/-- The probability of `b` under `p.bind g`, as a real number, is the average over the finite type
`α`, weighted by `p`, of the probabilities of `b` under `g a`. -/
theorem toReal_bind_apply_of_fintype {α β : Type*} [Fintype α] (p : PMF α) (g : α → PMF β)
    (b : β) : ((p.bind g) b).toReal = ∑ a, (p a).toReal * ((g a) b).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun a _ ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  simp_rw [ENNReal.toReal_mul]

end PMF
