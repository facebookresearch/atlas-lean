/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.FeedbackRatioBound
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tests for the feedback ratio bound

Three concrete pairs `(m, s)`, each with `s` the solution of `s' = α max(m', 0) - ω (s - α m)`, so
that the feedback inequality holds with equality: from `s(0) = 0` for the first two pairs and from
`s(0) = -1` for the third:

* `m(t) = 1 + t` (increasing), `α = 2`, `ω = 1`, `s(t) = 2 + 2t - 2e^{-t}`;
* `m(t) = e^{-t}` (decreasing, so `max(m', 0) = 0`), `α = 1`, `ω = 1`, `s(t) = t e^{-t}`;
* `m ≡ 1`, `α = 1`, `ω = 1`, `s(t) = 1 - 2e^{-t}`, which starts at `s(0) = -1 < 0` and breaks
  the conclusion at `t = 0`.
-/

@[expose] public section

open Real Set MathlibExt.Analysis.ODE.FeedbackRatioBound

namespace MathlibExtTest.Analysis.ODE.FeedbackRatioBound

private lemma hasDerivAt_lin (t : ℝ) : HasDerivAt (fun x : ℝ => 1 + x) 1 t :=
  (hasDerivAt_id' t).const_add 1

private lemma hasDerivAt_s₁ (t : ℝ) :
    HasDerivAt (fun x : ℝ => 2 + 2 * x - 2 * exp (-x)) (2 + 2 * exp (-t)) t := by
  have h := (((hasDerivAt_id' t).const_mul 2).const_add 2).sub
    ((hasDerivAt_neg' t).exp.const_mul 2)
  exact h.congr_deriv (by ring)

/-- **The feedback bound for an increasing `m`.** With `m(t) = 1 + t`, `α = 2`, `ω = 1` and
`s(t) = 2 + 2t - 2e^{-t}`, `2 (1 - e^{-t}) (1 + t) ≤ 2 + 2t - 2e^{-t}` for `t ≥ 0`.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section IV, Eqs. (9) and (12). -/
theorem increasing_pair {t : ℝ} (ht : 0 ≤ t) :
    2 * (1 - exp (-1 * t)) * (1 + t) ≤ 2 + 2 * t - 2 * exp (-t) :=
  mul_one_sub_exp_mul_le_of_feedback (m := fun x => 1 + x) (m' := fun _ => 1)
    (s := fun x => 2 + 2 * x - 2 * exp (-x)) (s' := fun x => 2 + 2 * exp (-x))
    (by norm_num) zero_le_one (fun x _ => (hasDerivAt_lin x).hasDerivWithinAt)
    (fun x _ => (hasDerivAt_s₁ x).hasDerivWithinAt) (by simp)
    (fun x _ => by norm_num; linarith) ht

/-- The bound of `increasing_pair` is not an equality for `t > 0`: the gap is `2 t e^{-t}`. -/
example : 2 * (1 - exp (-1 * 1)) * (1 + 1) < 2 + 2 * 1 - 2 * exp (-1) := by
  have := exp_pos (-1)
  norm_num
  linarith

/-- **The feedback bound for a decreasing `m`.** With `m(t) = e^{-t}`, `α = 1`, `ω = 1` and
`s(t) = t e^{-t}`, `(1 - e^{-t}) e^{-t} ≤ t e^{-t}` for `t ≥ 0`.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section IV, Eqs. (9) and (12). -/
theorem decreasing_pair {t : ℝ} (ht : 0 ≤ t) :
    1 * (1 - exp (-1 * t)) * exp (-t) ≤ t * exp (-t) := by
  refine mul_one_sub_exp_mul_le_of_feedback (m := fun x => exp (-x))
    (m' := fun x => -exp (-x)) (s := fun x => x * exp (-x))
    (s' := fun x => exp (-x) - x * exp (-x)) zero_le_one zero_le_one
    (fun x _ => ?_) (fun x _ => ?_) (by simp) (fun x _ => ?_) ht
  · exact ((hasDerivAt_neg' x).exp.hasDerivWithinAt).congr_deriv (by ring)
  · exact (((hasDerivAt_id' x).mul (hasDerivAt_neg' x).exp).hasDerivWithinAt).congr_deriv
      (by ring)
  · have h := exp_pos (-x)
    rw [max_eq_right (by linarith)]
    linarith

/-- The pair with `s(0) = -1` satisfies the feedback inequality with equality. -/
example (t : ℝ) : 1 * max (0 : ℝ) 0 - 1 * ((1 - 2 * exp (-t)) - 1 * 1) ≤ 2 * exp (-t) := by
  norm_num

/-- For that pair the conclusion fails at `t = 0`, so `s(0) ≥ 0` cannot be dropped. -/
example : ¬ ∀ t : ℝ, 0 ≤ t → 1 * (1 - exp (-1 * t)) * 1 ≤ 1 - 2 * exp (-t) := by
  intro h
  have := h 0 le_rfl
  norm_num at this

/-- Eventually `1 + t ≤ 2 + 2t - 2e^{-t}`, from the increasing pair with `α' = 1 < 2`. -/
example : ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → 1 * (1 + t) ≤ 2 + 2 * t - 2 * exp (-t) :=
  exists_forall_mul_le_of_feedback (m := fun x => 1 + x) (m' := fun _ => 1)
    (s := fun x => 2 + 2 * x - 2 * exp (-x)) (s' := fun x => 2 + 2 * exp (-x))
    (by norm_num : (0 : ℝ) < 2) one_pos (by norm_num : (1 : ℝ) < 2)
    (fun x _ => (hasDerivAt_lin x).hasDerivWithinAt)
    (fun x _ => (hasDerivAt_s₁ x).hasDerivWithinAt) (by simp) (fun x hx => by linarith)
    (fun x _ => by norm_num; linarith)

end MathlibExtTest.Analysis.ODE.FeedbackRatioBound
