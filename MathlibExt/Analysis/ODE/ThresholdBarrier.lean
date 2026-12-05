/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Staying below a threshold under a one-sided linear bound

Let `f` be differentiable on `[0, T]` with `f(0) ≤ c`. If `f'(t) ≤ L (f(t) - c)` at every time
`t ∈ [0, T)` at which `f` lies in the band `c < f(t) ≤ c + 1` just above the threshold, then
`f(t) ≤ c` on all of `[0, T]`. No bound on `f'` is assumed where `f(t) ≤ c` or `f(t) > c + 1`,
and `L` may have any sign.

Mathlib's Grönwall inequality `le_gronwallBound_of_liminf_deriv_right_le` needs the bound
`f' ≤ K f + ε` at every time; here it is only needed above the threshold. The proof compares
`f` with the barriers `c + ε e^{K t}`, `K = max L 0 + 1`, on which the derivative bound is
strict, through Mathlib's `image_le_of_deriv_right_lt_deriv_boundary'`, and lets `ε → 0`.

## Main results

* `le_of_deriv_le_mul_sub`: the estimate `f ≤ c` on `[0, T]`.
* `le_of_deriv_le_mul_sub_Ici`: the same estimate on `[0, ∞)`.
-/

@[expose] public section

open Real Set

namespace MathlibExt.Analysis.ODE.ThresholdBarrier

/-- **Staying below a threshold on `[0, T]`.** If `f` has derivative `f'(t)` at every
`t ∈ [0, T]`, `f(0) ≤ c`, and `f'(t) ≤ L (f(t) - c)` at every `t ∈ [0, T)` with
`c < f(t) ≤ c + 1`, then `f(t) ≤ c` for every `t ∈ [0, T]`.

Source: written for the admissibility bound of G. Albi, L. Pareschi and M. Zanella, *Control with
uncertain data of socially structured compartmental epidemic models*, J. Math. Biol. 82 (2021) 63,
Proposition 1; the barriers `c + ε e^{K t}` are compared with `f` by Mathlib's
`image_le_of_deriv_right_lt_deriv_boundary'`. -/
theorem le_of_deriv_le_mul_sub {f f' : ℝ → ℝ} {c L T : ℝ}
    (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (f' t) t) (h0 : f 0 ≤ c)
    (hbd : ∀ t ∈ Ico 0 T, c < f t → f t ≤ c + 1 → f' t ≤ L * (f t - c)) :
    ∀ t ∈ Icc 0 T, f t ≤ c := by
  set K := max L 0 + 1 with hK
  have hK0 : 0 < K := by positivity
  have key : ∀ ε, 0 < ε → ε * exp (K * T) ≤ 1 → ∀ t ∈ Icc 0 T,
      f t ≤ c + ε * exp (K * t) := by
    intro ε hε hεT
    have hB : ∀ t, HasDerivAt (fun t => c + ε * exp (K * t)) (ε * (exp (K * t) * K)) t := by
      intro t
      have h1 : HasDerivAt (fun t => K * t) K t := by
        simpa using (hasDerivAt_id t).const_mul K
      exact (h1.exp.const_mul ε).const_add c
    intro t ht
    refine image_le_of_deriv_right_lt_deriv_boundary' (f := f) (f' := f')
      (B := fun t => c + ε * exp (K * t)) (B' := fun t => ε * (exp (K * t) * K))
      (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hf x (Ico_subset_Icc_self hx)).hasDerivWithinAt) ?_
      (fun x _ => (hB x).continuousAt.continuousWithinAt)
      (fun x _ => (hB x).hasDerivWithinAt) ?_ ht
    · simp only [mul_zero, exp_zero, mul_one]
      linarith
    · intro x hx hfx
      have hpos : 0 < ε * exp (K * x) := by positivity
      have hle : ε * exp (K * x) ≤ 1 := by
        refine le_trans ?_ hεT
        gcongr
        exact hx.2.le
      have hd := hbd x hx (by rw [hfx]; linarith) (by rw [hfx]; linarith)
      have hsub : f x - c = ε * exp (K * x) := by rw [hfx]; ring
      rw [hsub] at hd
      have hL : L * (ε * exp (K * x)) ≤ max L 0 * (ε * exp (K * x)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le
      have : max L 0 * (ε * exp (K * x)) < ε * (exp (K * x) * K) := by
        rw [hK]; nlinarith
      linarith
  intro t ht
  by_contra hlt
  push Not at hlt
  set d := f t - c with hd
  have hd0 : 0 < d := by linarith
  set ε := min (exp (-(K * T))) (d / (2 * exp (K * t))) with hε
  have hε0 : 0 < ε := lt_min (exp_pos _) (by positivity)
  have hεT : ε * exp (K * T) ≤ 1 := by
    calc ε * exp (K * T) ≤ exp (-(K * T)) * exp (K * T) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (exp_pos _).le
      _ = 1 := by rw [← exp_add]; simp
  have h1 := key ε hε0 hεT t ht
  have h2 : ε * exp (K * t) ≤ d / 2 := by
    calc ε * exp (K * t) ≤ d / (2 * exp (K * t)) * exp (K * t) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (exp_pos _).le
      _ = d / 2 := by field_simp
  linarith

/-- **Staying below a threshold on `[0, ∞)`.** If `f` has derivative `f'(t)` at every
`t ≥ 0`, `f(0) ≤ c`, and `f'(t) ≤ L (f(t) - c)` at every `t ≥ 0` with `c < f(t) ≤ c + 1`,
then `f(t) ≤ c` for every `t ≥ 0`.

Source: written for the admissibility bound of G. Albi, L. Pareschi and M. Zanella, *Control with
uncertain data of socially structured compartmental epidemic models*, J. Math. Biol. 82 (2021) 63,
Proposition 1; it is `le_of_deriv_le_mul_sub` on every `[0, t]`. -/
theorem le_of_deriv_le_mul_sub_Ici {f f' : ℝ → ℝ} {c L : ℝ}
    (hf : ∀ t, 0 ≤ t → HasDerivAt f (f' t) t) (h0 : f 0 ≤ c)
    (hbd : ∀ t, 0 ≤ t → c < f t → f t ≤ c + 1 → f' t ≤ L * (f t - c)) :
    ∀ t, 0 ≤ t → f t ≤ c := fun t ht =>
  le_of_deriv_le_mul_sub (T := t) (fun s hs => hf s hs.1) h0 (fun s hs => hbd s hs.1) t
    ⟨ht, le_rfl⟩

end MathlibExt.Analysis.ODE.ThresholdBarrier
