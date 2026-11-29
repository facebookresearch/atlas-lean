/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.Deriv
public import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Landau's theorem on Dirichlet series with non-negative coefficients

* `MetaMathlibExt.landau_dirichlet_series`: a Dirichlet series with non-negative real coefficients
  and real abscissa of absolute convergence `σ_a` does not extend holomorphically to any
  neighbourhood of `σ_a`.

The iterated derivatives of the series at a real point `c > σ_a` are, up to sign, the series
`∑ a_n (log n)^k n^{-c}` (Mathlib's `LSeries_iteratedDeriv`), so the Taylor coefficients of a
holomorphic extension about `c` are non-negative; summing the double series in the other order
gives the Dirichlet series at a real point below `σ_a`.

## References

* K. S. Kedlaya, *Notes on analytic number theory*, online notes, Chapter 2, Section 2.1,
  Theorem 2.4.
-/

@[expose] public section

set_option autoImplicit false

open LSeries Complex Filter Topology

namespace MetaMathlibExt.Landau

-- `logMul^[n] f m = (log m)^n f m`.
theorem iterate_logMul_apply (f : ℕ → ℂ) (n m : ℕ) :
    (logMul^[n] f) m = ((Real.log m : ℝ) : ℂ) ^ n * f m := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, logMul, Complex.natCast_log]
    ring

-- The terms of `logMul^[n] a` at a real point `c`, for real `a`.
theorem term_iterate_logMul_ofReal (a : ℕ → ℝ) (n m : ℕ) (c : ℝ) :
    term (logMul^[n] fun k => (a k : ℂ)) (c : ℂ) m =
      ((if m = 0 then 0 else Real.log m ^ n * a m / (m : ℝ) ^ c : ℝ) : ℂ) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [term_of_ne_zero hm, iterate_logMul_apply]
    simp only [hm, ↓reduceIte]
    have : ((m : ℂ) ^ (c : ℂ)) = (((m : ℝ) ^ c : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (Nat.cast_nonneg m)]
      simp
    rw [this]
    push_cast
    ring

-- `∑_n (r log m)^n / n! = m^r` for `m ≥ 1`.
theorem hasSum_exp_log (r : ℝ) {m : ℕ} (hm : m ≠ 0) :
    HasSum (fun n : ℕ => (r * Real.log m) ^ n / n.factorial) ((m : ℝ) ^ r) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (r * Real.log m)
  rw [← Real.exp_eq_exp_ℝ] at h
  convert h using 1
  rw [Real.rpow_def_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hm), mul_comm]

end MetaMathlibExt.Landau

namespace MetaMathlibExt

open Landau

/-- **Landau's theorem on Dirichlet series with non-negative coefficients.** Let
`f(s) = ∑_{n ≥ 1} a_n n^{-s}` be a Dirichlet series with real coefficients `a_n ≥ 0`
(`LSeries (fun n => (a n : ℂ))`), and suppose that its abscissa of absolute convergence
`σ_a = abscissaOfAbsConv (fun n => (a n : ℂ))` is a real number `L`. Then `f` does not extend to a
holomorphic function on any neighbourhood of `s = L`: there are no neighbourhood `U` of `L` and
function `g` holomorphic on `U` with `g(s) = f(s)` for `s ∈ U`, `Re s > L`.

The proof expands `g` in its Taylor series about a real point `c ∈ (L, L + ε/2)`; its coefficients
`∑_n a_n n^{-c} (log n)^k / k!` are non-negative, so the double series converges absolutely at a
real point `c - r < L`, and so does the Dirichlet series there.

Source: K. S. Kedlaya, *Notes on analytic number theory*, online notes, Chapter 2, Section 2.1,
<https://kskedlaya.org/ant/part-1-3.html>, Theorem 2.4 (Landau) and its proof. -/
theorem landau_dirichlet_series (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) {L : ℝ}
    (hL : abscissaOfAbsConv (fun n => (a n : ℂ)) = L) :
    ¬∃ U ∈ 𝓝 (L : ℂ), ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧
      ∀ s ∈ U, L < s.re → g s = LSeries (fun n => (a n : ℂ)) s := by
  rintro ⟨U, hU, g, hg, hgL⟩
  set A : ℕ → ℂ := fun n => (a n : ℂ) with hA
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  set c : ℝ := L + ε / 4 with hc
  set r : ℝ := 3 * ε / 8 with hr
  have hr0 : 0 < r := by positivity
  -- the Taylor expansion of `g` at `c`
  have hsub : Metric.ball (c : ℂ) (ε / 2) ⊆ U := by
    intro w hw
    apply hball
    rw [Metric.mem_ball] at hw ⊢
    have hcL' : dist (c : ℂ) (L : ℂ) = ε / 4 := by
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hc,
        show L + ε / 4 - L = ε / 4 by ring, abs_of_pos (by positivity)]
    calc dist w (L : ℂ) ≤ dist w (c : ℂ) + dist (c : ℂ) (L : ℂ) := dist_triangle _ _ _
      _ < ε := by rw [hcL']; linarith
  have hzmem : ((c - r : ℝ) : ℂ) ∈ Metric.ball (c : ℂ) (ε / 2) := by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, show c - r - c = -r by ring, abs_neg, abs_of_pos hr0, hr]
    linarith
  have hT := Complex.hasSum_taylorSeries_on_ball (hg.mono hsub) hzmem
  -- near `c`, `g` is the L-series
  have hev : g =ᶠ[𝓝 (c : ℂ)] LSeries A := by
    have hopen : IsOpen (Metric.ball (c : ℂ) (ε / 2) ∩ {s : ℂ | L < s.re}) :=
      Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
    have hmem : (c : ℂ) ∈ Metric.ball (c : ℂ) (ε / 2) ∩ {s : ℂ | L < s.re} :=
      ⟨Metric.mem_ball_self (by positivity), by simp [hc]; linarith⟩
    filter_upwards [hopen.mem_nhds hmem] with w hw
    exact hgL w (hsub hw.1) hw.2
  have hcL : abscissaOfAbsConv A < ((c : ℂ).re : EReal) := by
    rw [hL]
    simp only [Complex.ofReal_re, EReal.coe_lt_coe_iff, hc]
    linarith
  -- the real terms
  obtain ⟨R, hRdef⟩ : ∃ R : ℕ → ℕ → ℝ,
      R = fun (n m : ℕ) => if m = 0 then 0 else Real.log m ^ n * a m / (m : ℝ) ^ c :=
    ⟨_, rfl⟩
  have hR0 : ∀ n m, 0 ≤ R n m := by
    intro n m
    simp only [hRdef]
    split_ifs with hm
    · exact le_rfl
    · have : 0 ≤ Real.log m := Real.log_natCast_nonneg m
      exact div_nonneg (mul_nonneg (pow_nonneg this n) (ha m))
        (Real.rpow_nonneg (Nat.cast_nonneg m) c)
  have hRsum : ∀ n, Summable (R n) := by
    intro n
    have hS : LSeriesSummable (logMul^[n] A) (c : ℂ) := by
      apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
      have : ∀ j, abscissaOfAbsConv (logMul^[j] A) = abscissaOfAbsConv A := by
        intro j
        induction j with
        | zero => rfl
        | succ j ih => rw [Function.iterate_succ_apply', abscissaOfAbsConv_logMul, ih]
      rw [this]
      exact hcL
    have : Summable fun m => ((R n m : ℝ) : ℂ) := by
      refine hS.congr fun m => ?_
      rw [term_iterate_logMul_ofReal, hRdef]
    exact Complex.summable_ofReal.1 this
  have hLS : ∀ n, LSeries (logMul^[n] A) (c : ℂ) = ((∑' m, R n m : ℝ) : ℂ) := by
    intro n
    rw [Complex.ofReal_tsum]
    exact tsum_congr fun m => by rw [term_iterate_logMul_ofReal, hRdef]
  -- the Taylor coefficients are the real sums
  have hTerm : ∀ n : ℕ, (n.factorial : ℂ)⁻¹ • (((c - r : ℝ) : ℂ) - c) ^ n •
      iteratedDeriv n g c = ((r ^ n / n.factorial * ∑' m, R n m : ℝ) : ℂ) := by
    intro n
    rw [hev.iteratedDeriv_eq, LSeries_iteratedDeriv n hcL, hLS,
      show (((c - r : ℝ) : ℂ) - c) = -(r : ℂ) by push_cast; ring, neg_pow]
    simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_natCast]
    have h1 : ((-1 : ℂ) ^ n * (-1) ^ n) = 1 := by rw [← mul_pow]; norm_num
    linear_combination ((n.factorial : ℂ)⁻¹ * (r : ℂ) ^ n * ((∑' m, R n m : ℝ) : ℂ)) * h1
  simp_rw [hTerm] at hT
  have hsumT : Summable fun n : ℕ => r ^ n / n.factorial * ∑' m, R n m :=
    Complex.summable_ofReal.1 hT.summable
  -- the double series
  have hW0 : 0 ≤ fun q : ℕ × ℕ => r ^ q.1 / q.1.factorial * R q.1 q.2 := fun q =>
    mul_nonneg (by positivity) (hR0 _ _)
  have hWsum : Summable fun q : ℕ × ℕ => r ^ q.1 / q.1.factorial * R q.1 q.2 :=
    (summable_prod_of_nonneg hW0).2 ⟨fun n => (hRsum n).mul_left (r ^ n / n.factorial),
      hsumT.congr fun n => (tsum_mul_left (f := fun y => R n y)).symm⟩
  have hWsum' : Summable fun q : ℕ × ℕ => r ^ q.2 / q.2.factorial * R q.2 q.1 :=
    (Equiv.prodComm ℕ ℕ).summable_iff.2 hWsum
  have hcol := ((summable_prod_of_nonneg (fun q => (hW0 (q.2, q.1) : _))).1 hWsum').2
  -- the inner sums are the terms of the L-series at `c - r`
  have hinner : ∀ m, ∑' n, r ^ n / n.factorial * R n m =
      if m = 0 then 0 else a m / (m : ℝ) ^ (c - r) := by
    intro m
    simp only [hRdef]
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · simp only [hm, ↓reduceIte]
      have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
      have h := (hasSum_exp_log r hm).mul_left (a m / (m : ℝ) ^ c)
      have e : a m / (m : ℝ) ^ (c - r) = a m / (m : ℝ) ^ c * (m : ℝ) ^ r := by
        rw [Real.rpow_sub hmpos]
        field_simp
      rw [e, ← h.tsum_eq]
      refine tsum_congr fun n => ?_
      rw [mul_pow]
      field_simp
  have hcol' : Summable fun m : ℕ => (if m = 0 then 0 else a m / (m : ℝ) ^ (c - r) : ℝ) :=
    hcol.congr hinner
  have hLSs : LSeriesSummable A ((c - r : ℝ) : ℂ) := by
    have : Summable fun m => ((if m = 0 then 0 else a m / (m : ℝ) ^ (c - r) : ℝ) : ℂ) :=
      Complex.summable_ofReal.2 hcol'
    refine this.congr fun m => ?_
    have := term_iterate_logMul_ofReal a 0 m (c - r)
    simp only [Function.iterate_zero, id, pow_zero, one_mul] at this
    exact this.symm
  have hle := hLSs.abscissaOfAbsConv_le
  rw [hL, Complex.ofReal_re, EReal.coe_le_coe_iff] at hle
  rw [hc, hr] at hle
  linarith

end MetaMathlibExt

