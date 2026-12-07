/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Minimizers on a closed interval and projected stationary points

A differentiable function that attains its minimum over `[a, b]` at `t` satisfies the first-order
condition `g'(t) (w - t) ≥ 0` for every `w ∈ [a, b]`: the descent direction `-g'(t)` cannot point
into the interval. When the derivative has the affine form `A t - c` with `A > 0` (as for the
quadratic `A t ^ 2 / 2 - c t + const`), this variational inequality characterizes the projection of
the unconstrained stationary point `c / A` onto the interval: `t = min (max a (c / A)) b`.

## Main results

* `mul_sub_nonneg_of_isMinOn_Icc`: the first-order condition at a minimizer on `[a, b]`.
* `eq_min_max_div_of_forall_mul_sub_nonneg` and `forall_mul_sub_nonneg_min_max_div`: for
  `A > 0`, a point of `[a, b]` satisfies the variational inequality for `A t - c` exactly when it
  is `min (max a (c / A)) b`.
* `eq_min_max_div_of_isMinOn_Icc`: a minimizer on `[a, b]` whose derivative there is `A t - c`,
  with `A > 0`, is `min (max a (c / A)) b`. No convexity of `g` is assumed.

The first-order condition is Mathlib's `IsLocalMinOn.hasFDerivWithinAt_nonneg` applied to the
direction `w - t`, which lies in the positive tangent cone of the convex set `[a, b]` at `t`.

## References

* O. Zakary, M. Rachik and I. Elmouki, "On the analysis of a multi-regions discrete SIR epidemic
  model: an optimal control approach", *International Journal of Dynamics and Control* 5 (2017),
  917–930, proof of Theorem 3.2.2, <https://doi.org/10.1007/s40435-016-0233-2>.
-/

@[expose] public section

namespace MathlibExt.Analysis.Calculus.IntervalMinimizer

open Set

/-- **First-order condition at a minimizer on a closed interval.** If `t ∈ [a, b]` minimizes `g`
over `[a, b]` and `g` has derivative `g'` at `t`, then `0 ≤ g' * (w - t)` for every `w ∈ [a, b]`.

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930, proof of
Theorem 3.2.2 (the optimal control is obtained from the variation with respect to the control and
the control bounds), doi:10.1007/s40435-016-0233-2. -/
theorem mul_sub_nonneg_of_isMinOn_Icc {g : ℝ → ℝ} {a b t g' : ℝ} (ht : t ∈ Icc a b)
    (hmin : IsMinOn g (Icc a b) t) (hg : HasDerivAt g g' t) {w : ℝ} (hw : w ∈ Icc a b) :
    0 ≤ g' * (w - t) := by
  have hcone : w - t ∈ posTangentConeAt (Icc a b) t :=
    sub_mem_posTangentConeAt_of_segment_subset ((convex_Icc a b).segment_subset ht hw)
  have h := hmin.isLocalMinOn.hasFDerivWithinAt_nonneg hg.hasFDerivAt.hasFDerivWithinAt hcone
  simpa [mul_comm] using h

/-- **Variational inequality forces the projected stationary point.** Let `A > 0` and
`t ∈ [a, b]`. If `0 ≤ (A * t - c) * (w - t)` for every `w ∈ [a, b]`, then
`t = min (max a (c / A)) b`, the projection of `c / A` onto `[a, b]`.

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930, proof of
Theorem 3.2.2 (the unconstrained optimum `(ζ₁ - ζ₃) S / A` is cut off at the control bounds),
doi:10.1007/s40435-016-0233-2. -/
theorem eq_min_max_div_of_forall_mul_sub_nonneg {a b t A c : ℝ} (hA : 0 < A)
    (ht : t ∈ Icc a b) (h : ∀ w ∈ Icc a b, 0 ≤ (A * t - c) * (w - t)) :
    t = min (max a (c / A)) b := by
  obtain ⟨hat, htb⟩ := ht
  have hup : t < b → c / A ≤ t := fun hlt => by
    have hb := h b ⟨hat.trans htb, le_rfl⟩
    have h1 : 0 ≤ A * t - c := by
      by_contra hne
      exact absurd hb (not_le.2 (mul_neg_of_neg_of_pos (not_le.1 hne) (sub_pos.2 hlt)))
    rw [div_le_iff₀ hA]
    linarith
  have hlo : a < t → t ≤ c / A := fun hlt => by
    have ha := h a ⟨le_rfl, hat.trans htb⟩
    have h1 : A * t - c ≤ 0 := by
      by_contra hne
      exact absurd ha (not_le.2 (mul_neg_of_pos_of_neg (not_le.1 hne) (sub_neg.2 hlt)))
    rw [le_div_iff₀ hA]
    linarith
  rcases lt_or_eq_of_le htb with hlt | heq
  · rcases lt_or_eq_of_le hat with hlt' | heq'
    · rw [le_antisymm (hup hlt) (hlo hlt'), max_eq_right hat, min_eq_left htb]
    · subst heq'
      rw [max_eq_left (hup hlt), min_eq_left htb]
  · subst heq
    rcases lt_or_eq_of_le hat with hlt' | heq'
    · rw [min_eq_right (le_max_of_le_right (hlo hlt'))]
    · subst heq'
      simp

/-- **The projected stationary point satisfies the variational inequality.** Let `A > 0` and
`a ≤ b`, and let `m = min (max a (c / A)) b`. Then `0 ≤ (A * m - c) * (w - m)` for every
`w ∈ [a, b]`.

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930, proof of
Theorem 3.2.2 (the unconstrained optimum `(ζ₁ - ζ₃) S / A` is cut off at the control bounds),
doi:10.1007/s40435-016-0233-2. -/
theorem forall_mul_sub_nonneg_min_max_div {a b A c : ℝ} (hA : 0 < A) (hab : a ≤ b) :
    ∀ w ∈ Icc a b, 0 ≤ (A * min (max a (c / A)) b - c) * (w - min (max a (c / A)) b) := by
  intro w ⟨haw, hwb⟩
  rcases le_total (c / A) a with h1 | h1
  · have hc : c ≤ A * a := by rwa [div_le_iff₀' hA] at h1
    rw [max_eq_left h1, min_eq_left hab]
    exact mul_nonneg (by linarith) (by linarith)
  · rcases le_total (c / A) b with h2 | h2
    · rw [max_eq_right h1, min_eq_left h2, mul_div_cancel₀ c hA.ne', sub_self, zero_mul]
    · have hc : A * b ≤ c := by rwa [le_div_iff₀' hA] at h2
      rw [min_eq_right (le_max_of_le_right h2)]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

/-- **Minimizers on an interval with affine derivative are projected stationary points.** If
`t ∈ [a, b]` minimizes `g` over `[a, b]` and `g` has derivative `A * t - c` at `t` with `A > 0`,
then `t = min (max a (c / A)) b`. The function `g` need not be convex.

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930, proof of
Theorem 3.2.2 and Equation (12), doi:10.1007/s40435-016-0233-2. -/
theorem eq_min_max_div_of_isMinOn_Icc {g : ℝ → ℝ} {a b t A c : ℝ} (hA : 0 < A)
    (ht : t ∈ Icc a b) (hmin : IsMinOn g (Icc a b) t) (hg : HasDerivAt g (A * t - c) t) :
    t = min (max a (c / A)) b :=
  eq_min_max_div_of_forall_mul_sub_nonneg hA ht fun _ hw =>
    mul_sub_nonneg_of_isMinOn_Icc ht hmin hg hw

end MathlibExt.Analysis.Calculus.IntervalMinimizer
