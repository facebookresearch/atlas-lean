/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.PowerSeries.RankinGeneratingFunction
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Rankin's local inequality

* `MetaMathlibExt.RankinLocalFactor.le_log_tsum`: if `S = ∑_r |h_r(α, β)|² t ^ r` converges, with
  `h_r(α, β) = ∑_{i + j = r} α ^ i β ^ j`, `t ≥ 0` and `|αβ| t < 1`, then
  `|α + β|² t + log (1 - |αβ|² t²) ≤ log S`: the local step of Rankin's bound for the mean square
  of Hecke eigenvalues.
-/

@[expose] public section

open PowerSeries Complex

namespace MetaMathlibExt.RankinLocalFactor

local notation "h" => PowerSeries.completeHomogeneousTwo

-- `conj h_r(α, β) = h_r(conj α, conj β)`.
theorem conj_h (r : ℕ) (α β : ℂ) :
    starRingEnd ℂ (h r α β) = h r (starRingEnd ℂ α) (starRingEnd ℂ β) := by
  simp [completeHomogeneousTwo, map_sum, map_mul, map_pow]

-- The coefficients of the generating function: the coefficient identity of #12880.
theorem sum_antidiagonal_eq (α β γ δ : ℂ) (r : ℕ) :
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal r, h x.1 α β * h x.1 γ δ *
      coeff x.2 ((1 - C (α * γ) * X) * (1 - C (α * δ) * X) * (1 - C (β * γ) * X) *
          (1 - C (β * δ) * X) : ℂ⟦X⟧) =
      coeff r (1 - C (α * β * γ * δ) * X ^ 2 : ℂ⟦X⟧) := by
  rw [← mk_completeHomogeneousTwo_mul α β γ δ, coeff_mul]
  simp only [coeff_mk]

-- **The local identity, evaluated.** If `∑_r h_r(α, β) h_r(γ, δ) t ^ r` converges absolutely, its
-- sum times `(1 - αγt)(1 - αδt)(1 - βγt)(1 - βδt)` is `1 - αβγδ t²`.
theorem tsum_mul_eq (α β γ δ t : ℂ) (hs : Summable fun r ↦ ‖h r α β * h r γ δ * t ^ r‖) :
    (∑' r, h r α β * h r γ δ * t ^ r) *
        ((1 - α * γ * t) * (1 - α * δ * t) * (1 - β * γ * t) * (1 - β * δ * t)) =
      1 - α * β * γ * δ * t ^ 2 := by
  classical
  set Pp : Polynomial ℂ := (1 - Polynomial.C (α * γ) * Polynomial.X) *
    (1 - Polynomial.C (α * δ) * Polynomial.X) * (1 - Polynomial.C (β * γ) * Polynomial.X) *
    (1 - Polynomial.C (β * δ) * Polynomial.X)
  have hP : (Pp : ℂ⟦X⟧) = (1 - C (α * γ) * X) * (1 - C (α * δ) * X) * (1 - C (β * γ) * X) *
      (1 - C (β * δ) * X) := by
    simp [Pp, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_C,
      Polynomial.coe_X]
  have hfin : ∀ j ∉ Finset.range (Pp.natDegree + 1), Pp.coeff j * t ^ j = 0 := fun j hj ↦ by
    rw [Finset.mem_range, not_lt] at hj
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  have hev : (1 - α * γ * t) * (1 - α * δ * t) * (1 - β * γ * t) * (1 - β * δ * t) =
      ∑' j, Pp.coeff j * t ^ j := by
    rw [tsum_eq_sum hfin, ← Polynomial.eval_eq_sum_range]
    simp [Pp]
  have hPs : Summable fun j ↦ ‖Pp.coeff j * t ^ j‖ :=
    summable_of_ne_finset_zero (s := Finset.range (Pp.natDegree + 1)) fun j hj ↦ by
      rw [hfin j hj, norm_zero]
  rw [hev, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs hPs]
  have hterm : ∀ n, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
      h kl.1 α β * h kl.1 γ δ * t ^ kl.1 * (Pp.coeff kl.2 * t ^ kl.2) =
      coeff n (1 - C (α * β * γ * δ) * X ^ 2 : ℂ⟦X⟧) * t ^ n := fun n ↦ by
    rw [← sum_antidiagonal_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
    rw [← hP, Polynomial.coeff_coe, ← hkl, pow_add]
    ring
  simp_rw [hterm]
  have hfin2 : ∀ n ∉ Finset.range 3,
      coeff n (1 - C (α * β * γ * δ) * X ^ 2 : ℂ⟦X⟧) * t ^ n = 0 := fun n hn ↦ by
    rw [Finset.mem_range, not_lt] at hn
    simp only [map_sub, coeff_one, coeff_C_mul_X_pow, show n ≠ 0 by omega,
      show n ≠ 2 by omega, ↓reduceIte, sub_zero, zero_mul]
  rw [tsum_eq_sum hfin2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, map_sub, coeff_one, coeff_C_mul_X_pow]
  norm_num
  ring

-- `((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z`.
theorem ofReal_norm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
  rw [Complex.mul_conj']; push_cast; rfl

-- `(‖z‖ : ℂ) ^ 2 = z * conj z`.
theorem ofReal_norm_pow_two (z : ℂ) : (‖z‖ : ℂ) ^ 2 = z * starRingEnd ℂ z := by
  rw [Complex.mul_conj']

-- **The local identity for `|h_r(α, β)|²`.** For real `t ≥ 0` with
-- `∑_r |h_r(α, β)|² t ^ r` convergent, its sum times
-- `(1 - |α|² t)(1 - |β|² t)|1 - α conj(β) t|²` is `1 - |αβ|² t²`.
theorem tsum_norm_sq_mul (α β : ℂ) {t : ℝ} (ht : 0 ≤ t)
    (hs : Summable fun r ↦ ‖h r α β‖ ^ 2 * t ^ r) :
    (∑' r, ‖h r α β‖ ^ 2 * t ^ r) *
        ((1 - ‖α‖ ^ 2 * t) * (1 - ‖β‖ ^ 2 * t) * ‖1 - α * starRingEnd ℂ β * t‖ ^ 2) =
      1 - ‖α * β‖ ^ 2 * t ^ 2 := by
  set γ := starRingEnd ℂ α
  set δ := starRingEnd ℂ β
  have hterm : ∀ r, h r α β * h r γ δ * (t : ℂ) ^ r = ((‖h r α β‖ ^ 2 * t ^ r : ℝ) : ℂ) :=
    fun r ↦ by rw [← conj_h, ← ofReal_norm_sq]; push_cast; rfl
  have hs' : Summable fun r ↦ ‖h r α β * h r γ δ * (t : ℂ) ^ r‖ := by
    refine hs.congr fun r ↦ ?_
    rw [hterm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have key := tsum_mul_eq α β γ δ t hs'
  rw [tsum_congr hterm, ← Complex.ofReal_tsum] at key
  apply Complex.ofReal_injective
  have hw : starRingEnd ℂ (1 - α * δ * t) = 1 - β * γ * t := by
    simp only [map_sub, map_one, map_mul, Complex.conj_ofReal, γ, δ, Complex.conj_conj]; ring
  push_cast at key ⊢
  generalize (∑' a, (‖h a α β‖ : ℂ) ^ 2 * (t : ℂ) ^ a) = S at key ⊢
  rw [ofReal_norm_pow_two, ofReal_norm_pow_two, ofReal_norm_pow_two, ofReal_norm_pow_two, hw,
    map_mul]
  linear_combination key

-- The local factor `D(t) = (1 - |α|² t)(1 - |β|² t)|1 - α conj(β) t|²`.
noncomputable def localDen (α β : ℂ) (t : ℝ) : ℝ :=
  (1 - ‖α‖ ^ 2 * t) * (1 - ‖β‖ ^ 2 * t) * ‖1 - α * starRingEnd ℂ β * t‖ ^ 2

-- Convergence of `∑_r |h_r(α, β)|² t ^ r` forces `|α|² t < 1` and `|β|² t < 1` when
-- `|αβ| t < 1`: otherwise `D` vanishes at some `t' ≤ t`, where the series converges too.
theorem norm_sq_mul_lt_one (α β : ℂ) {t : ℝ} (hb : ‖α * β‖ * t < 1)
    (hs : Summable fun r ↦ ‖h r α β‖ ^ 2 * t ^ r) :
    ‖α‖ ^ 2 * t < 1 ∧ ‖β‖ ^ 2 * t < 1 := by
  have hD : ∀ t' : ℝ, 0 ≤ t' → t' ≤ t → localDen α β t' ≠ 0 := fun t' h0 h1 hD ↦ by
    have hs' : Summable fun r ↦ ‖h r α β‖ ^ 2 * t' ^ r :=
      Summable.of_nonneg_of_le (fun r ↦ by positivity)
        (fun r ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 r) (by positivity)) hs
    have key := tsum_norm_sq_mul α β h0 hs'
    rw [← localDen, hD, mul_zero] at key
    have : (‖α * β‖ * t') ^ 2 < 1 := by
      have : ‖α * β‖ * t' < 1 :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) hb
      nlinarith [mul_nonneg (norm_nonneg (α * β)) h0]
    nlinarith
  have hone : ∀ z : ℂ, (∀ t' : ℝ, 0 ≤ t' → t' ≤ t → 1 - ‖z‖ ^ 2 * t' ≠ 0) → ‖z‖ ^ 2 * t < 1 :=
    fun z hz ↦ by
      by_contra hle
      replace hle := not_lt.1 hle
      have hz0 : 0 < ‖z‖ ^ 2 := by
        rcases (sq_nonneg ‖z‖).lt_or_eq with h0 | h0
        · exact h0
        · rw [← h0, zero_mul] at hle; linarith
      refine hz (1 / ‖z‖ ^ 2) (by positivity) ?_ (by rw [mul_one_div_cancel hz0.ne', sub_self])
      rw [div_le_iff₀ hz0]; linarith
  refine ⟨hone α fun t' h0 h1 he ↦ hD t' h0 h1 ?_, hone β fun t' h0 h1 he ↦ hD t' h0 h1 ?_⟩
  · rw [localDen, he, zero_mul, zero_mul]
  · rw [localDen, he, mul_zero, zero_mul]

-- `Re (-log (1 - z)) = -log |1 - z|`, and its Taylor series.
theorem hasSum_re_neg_log {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (z ^ n / n).re) (-Real.log ‖1 - z‖) := by
  have := (Complex.hasSum_taylorSeries_neg_log hz).mapL Complex.reCLM
  simpa [Complex.log_re] using this

/-- **Rankin's local inequality.** Let `α β : ℂ` and `t ≥ 0` with `|αβ| t < 1`. If
`S = ∑_r |h_r(α, β)|² t ^ r` converges, where `h_r(α, β) = ∑_{i + j = r} α ^ i β ^ j`, then
`|α + β|² t + log (1 - |αβ|² t²) ≤ log S`.

For the eigenvalue `a_p = α + β` of a Hecke eigenform, `αβ = ε(p) p^{k-1}` and `t = p^{-s}`, `S`
is the local factor at `p` of `∑_n |Λ(n)|² n^{-s}`. By the local identity
`S · (1 - |α|² t)(1 - |β|² t)|1 - α conj(β) t|² = 1 - |αβ|² t²` (`tsum_norm_sq_mul`, from
`PowerSeries.mk_completeHomogeneousTwo_mul`), `log S - log (1 - |αβ|² t²)` is
`∑_{m ≥ 1} |α ^ m + β ^ m|² t ^ m / m`, whose term `m = 1` is `|α + β|² t`.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, Démonstration 5.2, pp. 518–519 (the coefficients `|Tr(φ_p^m)|²/m` of
`log L(s)`). -/
theorem le_log_tsum (α β : ℂ) {t : ℝ} (ht : 0 ≤ t) (hb : ‖α * β‖ * t < 1)
    (hs : Summable fun r ↦ ‖h r α β‖ ^ 2 * t ^ r) :
    ‖α + β‖ ^ 2 * t + Real.log (1 - ‖α * β‖ ^ 2 * t ^ 2) ≤
      Real.log (∑' r, ‖h r α β‖ ^ 2 * t ^ r) := by
  obtain ⟨hx, hy⟩ := norm_sq_mul_lt_one α β hb hs
  set w : ℂ := α * starRingEnd ℂ β * t
  have hw : ‖w‖ < 1 := by
    have : ‖w‖ = ‖α‖ * ‖β‖ * t := by
      simp [w, Complex.norm_real, Real.norm_of_nonneg ht]
    rw [this]
    nlinarith [sq_nonneg (‖α‖ - ‖β‖), mul_nonneg (sq_nonneg (‖α‖ - ‖β‖)) ht]
  have hN : 0 < 1 - ‖α * β‖ ^ 2 * t ^ 2 := by
    nlinarith [mul_nonneg (norm_nonneg (α * β)) ht]
  have h1w : 0 < ‖1 - w‖ := norm_pos_iff.2 fun h0 ↦ by
    rw [sub_eq_zero] at h0; rw [← h0, norm_one] at hw; exact lt_irrefl _ hw
  have hD : 0 < localDen α β t := by
    unfold localDen; have := pow_pos h1w 2
    exact mul_pos (mul_pos (by linarith) (by linarith)) this
  have key := tsum_norm_sq_mul α β ht hs
  rw [← localDen] at key
  have hS : ∑' r, ‖h r α β‖ ^ 2 * t ^ r = (1 - ‖α * β‖ ^ 2 * t ^ 2) / localDen α β t := by
    rw [← key, mul_div_cancel_right₀ _ hD.ne']
  rw [hS, Real.log_div hN.ne' hD.ne']
  -- `-log D` is the sum of the series `∑_m |α ^ m + β ^ m|² t ^ m / m`
  set x : ℂ := ((‖α‖ ^ 2 * t : ℝ) : ℂ)
  set y : ℂ := ((‖β‖ ^ 2 * t : ℝ) : ℂ)
  have hx' : ‖x‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact hx
  have hy' : ‖y‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact hy
  have hw' : ‖starRingEnd ℂ w‖ < 1 := by rwa [Complex.norm_conj]
  have hsum := (((hasSum_re_neg_log hx').add (hasSum_re_neg_log hy')).add
    (hasSum_re_neg_log hw)).add (hasSum_re_neg_log hw')
  have hval : -Real.log ‖1 - x‖ + -Real.log ‖1 - y‖ + -Real.log ‖1 - w‖ +
      -Real.log ‖1 - starRingEnd ℂ w‖ = -Real.log (localDen α β t) := by
    have e1 : ‖1 - x‖ = 1 - ‖α‖ ^ 2 * t := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    have e2 : ‖1 - y‖ = 1 - ‖β‖ ^ 2 * t := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    have e3 : ‖1 - starRingEnd ℂ w‖ = ‖1 - w‖ := by
      rw [show (1 : ℂ) - starRingEnd ℂ w = starRingEnd ℂ (1 - w) by simp, Complex.norm_conj]
    rw [e1, e2, e3, localDen, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by linarith) (by linarith), Real.log_pow]
    push_cast; ring
  rw [hval] at hsum
  have hterm : ∀ n : ℕ, ((x ^ n / n).re + (y ^ n / n).re + (w ^ n / n).re +
      (starRingEnd ℂ w ^ n / n).re) = ‖α ^ n + β ^ n‖ ^ 2 * t ^ n / n := fun n ↦ by
    rw [← Complex.add_re, ← Complex.add_re, ← Complex.add_re, ← add_div, ← add_div, ← add_div]
    have : x ^ n + y ^ n + w ^ n + starRingEnd ℂ w ^ n =
        ((‖α ^ n + β ^ n‖ ^ 2 * t ^ n : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, ofReal_norm_sq]
      simp only [x, y, w, map_add, map_pow, map_mul, Complex.conj_ofReal, Complex.conj_conj]
      push_cast
      rw [ofReal_norm_pow_two, ofReal_norm_pow_two]
      ring
    rw [this, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
  simp_rw [hterm] at hsum
  have hle := le_hasSum hsum 1 fun n _ ↦ by positivity
  simp only [pow_one, Nat.cast_one, div_one] at hle
  linarith

end MetaMathlibExt.RankinLocalFactor
