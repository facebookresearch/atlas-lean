/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Relative growth with a common time-dependent signal -/

@[expose] public section

open Set Filter
open scoped Topology

namespace RelativeGrowth

/-- Suppose `u,v` are positive on the closed time interval `[0,t]`, `t ≥ 0`, are continuous
there, and in its interior have per-capita derivatives `b₁ s - c` and `b₂ s - c` for a common
signal `s` and loss `c`. If `b₁ ≤ b₂` and `s ≥ m` in the interior, then the ratio is bounded
above by its initial ratio times `exp ((b₁-b₂) m t)`.
Sources: Busse, Gwiazda and Marciniak-Czochra (2016), Lemma 2; common-signal formulation
derived by cancellation of the common loss in the logarithmic derivative. -/
theorem ratio_le_exp {u v s c : ℝ → ℝ} {b₁ b₂ m t : ℝ} (ht : 0 ≤ t) (hb : b₁ ≤ b₂)
    (hu : ContinuousOn u (Icc 0 t)) (hv : ContinuousOn v (Icc 0 t))
    (hup : ∀ x ∈ Icc 0 t, 0 < u x) (hvp : ∀ x ∈ Icc 0 t, 0 < v x)
    (hdu : ∀ x ∈ Ioo 0 t, HasDerivAt u ((b₁ * s x - c x) * u x) x)
    (hdv : ∀ x ∈ Ioo 0 t, HasDerivAt v ((b₂ * s x - c x) * v x) x)
    (hs : ∀ x ∈ Ioo 0 t, m ≤ s x) :
    u t / v t ≤ u 0 / v 0 * Real.exp ((b₁ - b₂) * m * t) := by
  rcases ht.eq_or_lt with hh | ht
  · subst t; simp
  let f x := Real.log (u x) - Real.log (v x)
  have hc : ContinuousOn f (Icc 0 t) :=
    (hu.log fun x hx => (hup x hx).ne').sub (hv.log fun x hx => (hvp x hx).ne')
  have hd (x : ℝ) (hx : x ∈ Ioo 0 t) : HasDerivAt f ((b₁ - b₂) * s x) x := by
    have h₁ := (hup x (Ioo_subset_Icc_self hx)).ne'
    have h₂ := (hvp x (Ioo_subset_Icc_self hx)).ne'
    convert ((hdu x hx).log h₁).sub ((hdv x hx).log h₂) using 1
    field_simp
    ring
  obtain ⟨z, hz, h⟩ := exists_hasDerivAt_eq_slope f _ ht hc hd
  have hmul := (eq_div_iff (by linarith : t - 0 ≠ 0)).mp h
  have hbd := mul_le_mul_of_nonpos_left (hs z hz) (sub_nonpos.mpr hb)
  have hle : f t ≤ f 0 + (b₁ - b₂) * m * t := by
    nlinarith only [hmul, mul_le_mul_of_nonneg_right hbd ht.le]
  have he := Real.exp_le_exp.mpr hle
  simpa only [f, Real.exp_add, Real.exp_sub, Real.exp_log (hup t (right_mem_Icc.mpr ht.le)),
    Real.exp_log (hvp t (right_mem_Icc.mpr ht.le)), Real.exp_log (hup 0 (left_mem_Icc.mpr ht.le)),
    Real.exp_log (hvp 0 (left_mem_Icc.mpr ht.le))] using he

/-- Positive continuous populations on `[0,t]`, `t ≥ 0`, with the same per-capita derivative
`r(x)` on `(0,t)` retain their initial ratio. No regularity of `r` itself is required.
Sources: Busse, Gwiazda and Marciniak-Czochra (2016), Corollary 1; common-rate formulation. -/
theorem ratio_eq_initial {u v r : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hu : ContinuousOn u (Icc 0 t)) (hv : ContinuousOn v (Icc 0 t))
    (hup : ∀ x ∈ Icc 0 t, 0 < u x) (hvp : ∀ x ∈ Icc 0 t, 0 < v x)
    (hdu : ∀ x ∈ Ioo 0 t, HasDerivAt u (r x * u x) x)
    (hdv : ∀ x ∈ Ioo 0 t, HasDerivAt v (r x * v x) x) : u t / v t = u 0 / v 0 := by
  have le {a b : ℝ → ℝ} (ha : ContinuousOn a (Icc 0 t)) (hb : ContinuousOn b (Icc 0 t))
      (hap : ∀ x ∈ Icc 0 t, 0 < a x) (hbp : ∀ x ∈ Icc 0 t, 0 < b x)
      (hda : ∀ x ∈ Ioo 0 t, HasDerivAt a (r x * a x) x)
      (hdb : ∀ x ∈ Ioo 0 t, HasDerivAt b (r x * b x) x) : a t / b t ≤ a 0 / b 0 := by
    simpa using ratio_le_exp (s := fun _ => (0 : ℝ)) (c := fun x => -r x)
      ht (le_refl (0 : ℝ)) ha hb hap hbp (by simpa using hda) (by simpa using hdb)
      (fun _ _ => le_refl (0 : ℝ))
  apply le_antisymm (le hu hv hup hvp hdu hdv)
  have he := (div_le_div_iff₀ (hup t (right_mem_Icc.mpr ht))
    (hup 0 (left_mem_Icc.mpr ht))).mp (le hv hu hvp hup hdv hdu)
  exact (div_le_div_iff₀ (hvp 0 (left_mem_Icc.mpr ht)) (hvp t (right_mem_Icc.mpr ht))).mpr
    (by linarith)

end RelativeGrowth
