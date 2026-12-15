/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.SteindlTransition

/-!
# The Steindl transition with growth rate 2, reset rate 1 and initial exponent 1

With growth rate `μ = 2`, reset rate `δ = 1` and initial density `p₀(x) = e^{-x}`, every
transition has the stationary value `e^{-1/2} / 2` at `(1, 1)`, behind the line `x = 2 t`, and
the transported initial value `e^{-2}` at `(3, 1)`, ahead of it; its local exponent there is `1/2`
and `1`. The variant of the formula whose first branch is `x < 2 t` is a transition too, and
differs from the formula at `(0, 0)`: the conditions leave the values on the line free.
-/

@[expose] public section

namespace DomainsTest.Economics.SteindlTransition

open MeasureTheory Set Real ProbabilityTheory Domains.Economics.SteindlModel

-- Behind the line, every transition takes the stationary value.
example (p : ℝ → ℝ → ℝ) (hp : IsTransition 2 1 (exponentialPDFReal 1) p) :
    p 1 1 = 1 / 2 * exp (-(1 / 2)) := by
  have h := ((transition_travelingDiscontinuity two_pos one_pos one_pos).2 p hp).1 1 1 zero_le_one
    (by norm_num)
  rw [h]
  norm_num

-- Ahead of the line, every transition takes the transported initial value.
example (p : ℝ → ℝ → ℝ) (hp : IsTransition 2 1 (exponentialPDFReal 1) p) :
    p 3 1 = exp (-2) := by
  have h := ((transition_travelingDiscontinuity two_pos one_pos one_pos).2 p hp).2.1 3 1
    zero_le_one (by norm_num)
  rw [h]
  norm_num

-- The local exponents at `(3, 1)` and `(1, 1)`: the initial exponent ahead of the line, the
-- stationary exponent behind it.
example (p : ℝ → ℝ → ℝ) (hp : IsTransition 2 1 (exponentialPDFReal 1) p) :
    -deriv (fun x => log (p x 1)) 3 = 1 ∧ -deriv (fun x => log (p x 1)) 1 = 1 / 2 := by
  have h := ((transition_travelingDiscontinuity two_pos one_pos one_pos).2 p hp).2.2.2.1
  exact ⟨h.1 3 1 zero_le_one (by norm_num), h.2 1 1 one_pos (by norm_num)⟩

-- The variant whose first branch is `x < 2 t` is a transition too: on the line `x = 2 t` it
-- takes the second branch, `e^{-t}`, which also decays at the reset rate along the line.
theorem isTransition_variant : IsTransition 2 1 (exponentialPDFReal 1) fun x t =>
    if x < 2 * t then 1 / 2 * exp (-(1 / 2 * x)) else 1 * exp (-(1 * x) + (1 - 1 / 2) * 2 * t) := by
  refine ⟨two_pos, one_pos,
    (transition_travelingDiscontinuity two_pos one_pos one_pos).1.2.2.1, fun x _ t _ => ?_,
    fun x hx => ?_, fun t ht => ?_, fun x hx t ht s hs => ?_⟩
  · dsimp only
    split_ifs
    · positivity
    · positivity
  · have hx' : ¬ x < 0 := not_lt.2 hx.le
    simp only [mul_zero, add_zero, hx', ↓reduceIte]
    simp [exponentialPDFReal, gammaPDFReal, hx.le]
  · have h0 : (0 : ℝ) < 2 * t := by positivity
    simp only [h0, ↓reduceIte, mul_zero, neg_zero, exp_zero]
    norm_num
  · dsimp only
    by_cases h : x < 2 * t
    · have h' : x + 2 * s < 2 * (t + s) := by linarith
      simp only [h, h', ↓reduceIte]
      have e : -(1 / 2 * (x + 2 * s)) = -1 * s + -(1 / 2 * x) := by ring
      rw [e, exp_add]
      ring
    · have h' : ¬ x + 2 * s < 2 * (t + s) := by
        intro h''
        exact h (by linarith)
      simp only [h, h', ↓reduceIte]
      have e : -(1 * (x + 2 * s)) + (1 - 1 / 2) * 2 * (t + s) =
          -1 * s + (-(1 * x) + (1 - 1 / 2) * 2 * t) := by ring
      rw [e, exp_add]
      ring

-- The two transitions differ at `(0, 0)`, on the line: there the formula takes the reset flow
-- `1/2`, the variant the initial value `1`.
example : (fun x t : ℝ => if x ≤ 2 * t then 1 / 2 * exp (-(1 / 2 * x))
      else 1 * exp (-(1 * x) + (1 - 1 / 2) * 2 * t)) 0 0 ≠
    (fun x t : ℝ => if x < 2 * t then 1 / 2 * exp (-(1 / 2 * x))
      else 1 * exp (-(1 * x) + (1 - 1 / 2) * 2 * t)) 0 0 := by
  norm_num

end DomainsTest.Economics.SteindlTransition
