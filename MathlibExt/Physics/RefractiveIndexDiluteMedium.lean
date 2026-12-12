/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.Trigonometric
/-!
# Refractive index of a dilute medium of bound charges

For finitely many species with signed charges, nonnegative densities, resonances and damping,
positive masses and vacuum permittivity, and positive frequency away from undamped resonances,
the dilute-medium index has the stated complex decomposition and nonnegative absorption.
For `c > 0`, the plane wave factors into attenuation and phase, its relative intensity is at most
one at nonnegative distance, and its constant-phase velocity is unique when the real index is
nonzero.
Zero damping, frequency below every resonance and some nonzero density-charge product give a real
index greater than one and positive frequency derivative. Zero resonances and damping give the
free-charge index and its square, with squared-index error of second order under density scaling.
Private lemmas establish the finite-sum algebra, exponential identities, derivative, and
error bound.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume I,
New Millennium Edition, Basic Books, 2010, Section 30-7 and Sections 31-1 to 31-5;
California Institute of Technology online edition:
https://www.feynmanlectures.caltech.edu/I_30.html and
https://www.feynmanlectures.caltech.edu/I_31.html.
-/

open Asymptotics Filter Topology
open scoped BigOperators
namespace MathlibExt.Physics
private theorem absorption {ι : Type*} [Fintype ι] (A ω₀ γ : ι → ℝ) (ω : ℝ) :
    -(1 + ∑ j, (A j : ℂ) /
      (((ω₀ j ^ 2 - ω ^ 2 : ℝ) : ℂ) + Complex.I * (γ j * ω : ℝ))).im =
      ∑ j, A j * (γ j * ω) / ((ω₀ j ^ 2 - ω ^ 2) ^ 2 + γ j ^ 2 * ω ^ 2) := by
  simp only [Complex.add_im, Complex.one_im, Complex.im_sum, zero_add]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Complex.div_im, Complex.ofReal_im, Complex.ofReal_re, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, mul_zero, sub_zero, add_zero, zero_add, zero_div,
    Complex.normSq_apply]
  ring
private theorem waves (n : ℂ) (ω c : ℝ) (hb : 0 ≤ -n.im) (hω : 0 < ω)
    (hc : 0 < c) :
    (∀ t z : ℝ,
      Complex.exp (Complex.I * (ω : ℂ) * ((t : ℂ) - n * (z : ℂ) / (c : ℂ))) =
        (Real.exp (-ω * (-n.im) * z / c) : ℂ) *
          Complex.exp (Complex.I * (ω * (t - n.re * z / c) : ℝ)) ∧
      Complex.normSq (Complex.exp
        (Complex.I * (ω : ℂ) * ((t : ℂ) - n * (z : ℂ) / (c : ℂ)))) =
        Real.exp (-2 * ω * (-n.im) * z / c)) ∧
    (∀ t z : ℝ, 0 ≤ z → Complex.normSq (Complex.exp
      (Complex.I * (ω : ℂ) * ((t : ℂ) - n * (z : ℂ) / (c : ℂ)))) ≤ 1) := by
  have he (t z : ℝ) :
      Complex.I * (ω : ℂ) * ((t : ℂ) - n * (z : ℂ) / (c : ℂ)) =
        ((-ω * (-n.im) * z / c : ℝ) : ℂ) +
          Complex.I * (ω * (t - n.re * z / c) : ℝ) := by
    apply Complex.ext
    · simp [Complex.mul_re, Complex.mul_im]
      ring
    · simp [Complex.mul_re, Complex.mul_im]
  have hn (t z : ℝ) : Complex.normSq (Complex.exp
      (Complex.I * (ω : ℂ) * ((t : ℂ) - n * (z : ℂ) / (c : ℂ)))) =
        Real.exp (-2 * ω * (-n.im) * z / c) := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp, he]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  refine ⟨fun t z => ⟨?_, hn t z⟩, ?_⟩
  · rw [he, Complex.exp_add, ← Complex.ofReal_exp]
  · intro t z hz
    rw [hn, Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) hb) hz) hc.le
private theorem velocity (r ω c : ℝ) (hr : r ≠ 0) (hω : 0 < ω) (hc : 0 < c)
    (v : ℝ) :
    (∀ t z s : ℝ, ω * (t + s - r * (z + v * s) / c) =
      ω * (t - r * z / c)) ↔ v = c / r := by
  constructor
  · intro h
    have hv := h 0 0 1
    have hmul : r * v = c := by
      field_simp at hv
      nlinarith [hω.ne', hc.ne']
    apply (eq_div_iff hr).2
    nlinarith
  · rintro rfl t z s
    field_simp
    ring
private theorem undamped_real {ι : Type*} [Fintype ι] (A ω₀ γ : ι → ℝ)
    (hg : ∀ j, γ j = 0) (ν : ℝ) :
    (1 + ∑ j, (A j : ℂ) /
      (((ω₀ j ^ 2 - ν ^ 2 : ℝ) : ℂ) + Complex.I * (γ j * ν : ℝ))).re =
      1 + ∑ j, A j / (ω₀ j ^ 2 - ν ^ 2) := by
  have he : 1 + ∑ j, (A j : ℂ) /
      (((ω₀ j ^ 2 - ν ^ 2 : ℝ) : ℂ) + Complex.I * (γ j * ν : ℝ)) =
        ((1 + ∑ j, A j / (ω₀ j ^ 2 - ν ^ 2) : ℝ) : ℂ) := by
    push_cast
    simp [hg]
  rw [he, Complex.ofReal_re]
private theorem dispersion {ι : Type*} [Fintype ι] (A ω₀ : ι → ℝ) (ω : ℝ)
    (hA : ∀ j, 0 ≤ A j) (hω : 0 < ω) (hbelow : ∀ j, ω < ω₀ j)
    (hactive : ∃ j, 0 < A j) :
    1 < 1 + ∑ j, A j / (ω₀ j ^ 2 - ω ^ 2) ∧
      0 < deriv (fun ν : ℝ => 1 + ∑ j, A j / (ω₀ j ^ 2 - ν ^ 2)) ω := by
  have hd (j : ι) : 0 < ω₀ j ^ 2 - ω ^ 2 := by
    nlinarith [hbelow j]
  have hs : 0 < ∑ j, A j / (ω₀ j ^ 2 - ω ^ 2) := by
    apply (Finset.sum_pos_iff_of_nonneg (fun j _ => div_nonneg (hA j) (hd j).le)).2
    obtain ⟨j, hj⟩ := hactive
    exact ⟨j, Finset.mem_univ j, div_pos hj (hd j)⟩
  have hder (j : ι) : HasDerivAt
      (fun ν : ℝ => A j / (ω₀ j ^ 2 - ν ^ 2))
      (2 * A j * ω / (ω₀ j ^ 2 - ω ^ 2) ^ 2) ω := by
    convert (hasDerivAt_const ω (A j)).div
      ((hasDerivAt_const ω (ω₀ j ^ 2)).sub ((hasDerivAt_id ω).fun_pow 2))
      (ne_of_gt (hd j)) using 1
    · rfl
    · simp
      ring
  have ht : HasDerivAt (fun ν : ℝ => 1 + ∑ j, A j / (ω₀ j ^ 2 - ν ^ 2))
      (∑ j, 2 * A j * ω / (ω₀ j ^ 2 - ω ^ 2) ^ 2) ω := by
    simpa using (HasDerivAt.fun_sum (fun j _ => hder j)).const_add 1
  refine ⟨by linarith, ?_⟩
  rw [ht.deriv]
  apply (Finset.sum_pos_iff_of_nonneg (fun j _ =>
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hA j)) hω.le) (sq_nonneg _))).2
  obtain ⟨j, hj⟩ := hactive
  exact ⟨j, Finset.mem_univ j, div_pos (by positivity) (sq_pos_of_pos (hd j))⟩
private theorem free_index {ι : Type*} [Fintype ι] (N q m : ι → ℝ) (ε₀ ω : ℝ)
    :
    1 + ∑ j, ((N j * q j ^ 2 / (2 * ε₀ * m j) : ℝ) : ℂ) /
      (((0 ^ 2 - ω ^ 2 : ℝ) : ℂ) + Complex.I * (0 * ω : ℝ)) =
      ((1 - (∑ j, N j * q j ^ 2 / (ε₀ * m j)) / (2 * ω ^ 2) : ℝ) : ℂ) := by
  have he (j : ι) : N j * q j ^ 2 / (2 * ε₀ * m j) / (0 ^ 2 - ω ^ 2) =
      -(N j * q j ^ 2 / (ε₀ * m j) / (2 * ω ^ 2)) := by
    field_simp
    ring
  simp only [zero_mul, Complex.ofReal_zero, mul_zero, add_zero,
    ← Complex.ofReal_div, ← Complex.ofReal_sum, ← Complex.ofReal_one, ← Complex.ofReal_add]
  congr 1
  simp_rw [he]
  rw [Finset.sum_neg_distrib, ← Finset.sum_div]
  ring
private theorem free_square (n : ℂ) (p ω : ℝ)
    (hn : n = ((1 - p / (2 * ω ^ 2) : ℝ) : ℂ)) :
    n ^ 2 = ((1 - p / ω ^ 2 + (p / (2 * ω ^ 2)) ^ 2 : ℝ) : ℂ) ∧
    (fun δ : ℝ => (1 + (δ : ℂ) * (n - 1)) ^ 2 -
      ((1 - δ * p / ω ^ 2 : ℝ) : ℂ)) =O[𝓝 0] fun δ : ℝ => δ ^ 2 := by
  have he (δ : ℝ) : (1 + (δ : ℂ) * (n - 1)) ^ 2 -
      ((1 - δ * p / ω ^ 2 : ℝ) : ℂ) =
        ((p / (2 * ω ^ 2)) ^ 2 : ℝ) * (δ : ℂ) ^ 2 := by
    rw [hn]
    push_cast
    ring
  refine ⟨?_, IsBigO.of_bound ‖(((p / (2 * ω ^ 2)) ^ 2 : ℝ) : ℂ)‖ ?_⟩
  · rw [hn]
    push_cast
    ring
  · exact Filter.Eventually.of_forall fun δ => by
      rw [he, Complex.norm_mul, ← Complex.ofReal_pow]
      simp only [Complex.norm_real]
      exact le_rfl
/-- The dilute-medium index for fields proportional to `exp (i ω t)`, with signed charges `q`,
nonnegative densities `N`, positive masses `m`, nonnegative resonances `ω₀` and damping rates `γ`,
and positive vacuum permittivity `ε₀`. Frequencies are positive and avoid undamped resonances.
This statement uses a finite family of species; no convergence claim for an infinite mixture
is made. The formula defines the first-order model, whose physical use requires `|n - 1| ≪ 1`;
this qualitative validity condition is not replaced by a numerical cutoff.

Writing `n = n' - i n''`, absorption is `n'' = -im n ≥ 0`. The plane wave
`exp (i ω (t - n z / c))` has the stated real phase and relative intensity attenuation factor
`exp (-2 ω n'' z / c)`. For `c > 0` and `n' ≠ 0`, its unique constant-phase velocity is `c / n'`.
Relative intensity means squared complex amplitude, normalized to the unit incident wave.
Undamped active species below every resonance give `n' > 1` and a positive frequency derivative.

For free charges, `ωpSq` is the squared plasma frequency and `n = 1 - ωpSq / (2 ω²)`.
Squaring this formula retains a quadratic correction. Scaling every density by a real parameter
`δ` gives squared-index error `O(δ²)` as `δ → 0`, expressing the first-order approximation.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume I,
New Millennium Edition, Basic Books, 2010, Section 30-7 and Sections 31-1 to 31-5;
California Institute of Technology online edition:
https://www.feynmanlectures.caltech.edu/I_30.html and
https://www.feynmanlectures.caltech.edu/I_31.html. -/
public theorem refractive_index_dilute_medium {ι : Type*} [Fintype ι]
    (N q m ω₀ γ : ι → ℝ) (ε₀ ω : ℝ)
    (hN : ∀ j, 0 ≤ N j) (hm : ∀ j, 0 < m j)
    (hω₀ : ∀ j, 0 ≤ ω₀ j) (hγ : ∀ j, 0 ≤ γ j)
    (hε₀ : 0 < ε₀) (hω : 0 < ω)
    (hAway : ∀ j, γ j = 0 → ω ≠ ω₀ j) :
    let A : ι → ℝ := fun j => N j * q j ^ 2 / (2 * ε₀ * m j)
    let n : ℝ → ℂ := fun ν => 1 + ∑ j,
      (A j : ℂ) / (((ω₀ j ^ 2 - ν ^ 2 : ℝ) : ℂ) + Complex.I * (γ j * ν : ℝ))
    let nReal : ℝ := (n ω).re
    let nAbs : ℝ := -(n ω).im
    let wave : ℝ → ℝ → ℝ → ℂ := fun c t z =>
      Complex.exp (Complex.I * (ω : ℂ) * ((t : ℂ) - n ω * (z : ℂ) / (c : ℂ)))
    let phase : ℝ → ℝ → ℝ → ℝ := fun c t z => ω * (t - nReal * z / c)
    let ωpSq : ℝ := ∑ j, N j * q j ^ 2 / (ε₀ * m j)
    n ω = (nReal : ℂ) - Complex.I * (nAbs : ℂ) ∧
    nAbs = ∑ j, A j * (γ j * ω) /
      ((ω₀ j ^ 2 - ω ^ 2) ^ 2 + γ j ^ 2 * ω ^ 2) ∧
    0 ≤ nAbs ∧
    (∀ c : ℝ, 0 < c →
      (∀ t z : ℝ,
        wave c t z = (Real.exp (-ω * nAbs * z / c) : ℂ) *
          Complex.exp (Complex.I * (phase c t z : ℂ)) ∧
        Complex.normSq (wave c t z) = Real.exp (-2 * ω * nAbs * z / c)) ∧
      (∀ t z : ℝ, 0 ≤ z → Complex.normSq (wave c t z) ≤ 1) ∧
      (nReal ≠ 0 → ∀ v : ℝ,
        (∀ t z s : ℝ, phase c (t + s) (z + v * s) = phase c t z) ↔ v = c / nReal)) ∧
    ((∀ j, γ j = 0) → (∀ j, ω < ω₀ j) → (∃ j, N j * q j ≠ 0) →
      1 < nReal ∧ 0 < deriv (fun ν : ℝ => (n ν).re) ω) ∧
    ((∀ j, ω₀ j = 0 ∧ γ j = 0) →
      n ω = ((1 - ωpSq / (2 * ω ^ 2) : ℝ) : ℂ) ∧
      (n ω) ^ 2 = ((1 - ωpSq / ω ^ 2 + (ωpSq / (2 * ω ^ 2)) ^ 2 : ℝ) : ℂ) ∧
      (fun δ : ℝ => (1 + (δ : ℂ) * (n ω - 1)) ^ 2 -
        ((1 - δ * ωpSq / ω ^ 2 : ℝ) : ℂ)) =O[𝓝 0] fun δ : ℝ => δ ^ 2)
    := by
  let A : ι → ℝ := fun j => N j * q j ^ 2 / (2 * ε₀ * m j)
  let n : ℝ → ℂ := fun ν => 1 + ∑ j,
    (A j : ℂ) / (((ω₀ j ^ 2 - ν ^ 2 : ℝ) : ℂ) + Complex.I * (γ j * ν : ℝ))
  have hA (j : ι) : 0 ≤ A j := div_nonneg
    (mul_nonneg (hN j) (sq_nonneg _))
    (mul_nonneg (mul_nonneg (by norm_num) hε₀.le) (hm j).le)
  have hden (j : ι) :
      0 < (ω₀ j ^ 2 - ω ^ 2) ^ 2 + γ j ^ 2 * ω ^ 2 := by
    by_cases hg : γ j = 0
    · have hd : ω₀ j ^ 2 - ω ^ 2 ≠ 0 := by
        intro hd
        apply hAway j hg
        nlinarith [hω₀ j]
      simpa [hg] using sq_pos_of_ne_zero hd
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (mul_pos (sq_pos_of_ne_zero hg) (sq_pos_of_pos hω))
  have ha := absorption A ω₀ γ ω
  have hb : 0 ≤ -(n ω).im := by
    rw [ha]
    apply Finset.sum_nonneg
    intro j _
    exact div_nonneg (mul_nonneg (hA j) (mul_nonneg (hγ j) hω.le))
      (hden j).le
  dsimp only
  refine ⟨?_, ha, hb, ?_, ?_, ?_⟩
  · change n ω = ((n ω).re : ℂ) - Complex.I * ((-(n ω).im : ℝ) : ℂ)
    rw [Complex.ofReal_neg, mul_neg, sub_neg_eq_add, mul_comm]
    exact (Complex.re_add_im (n ω)).symm
  · intro c hc
    obtain ⟨hw, hi⟩ := waves (n ω) ω c hb hω hc
    exact ⟨hw, hi, fun hr v => velocity (n ω).re ω c hr hω hc v⟩
  · intro hg hbelow hactive
    have he : (fun ν : ℝ => (n ν).re) =
        (fun ν : ℝ => 1 + ∑ j, A j / (ω₀ j ^ 2 - ν ^ 2)) :=
      funext (undamped_real A ω₀ γ hg)
    have hp : ∃ j, 0 < A j := by
      obtain ⟨j, hj⟩ := hactive
      have hn : N j ≠ 0 := fun h => hj (by simp [h])
      have hq : q j ≠ 0 := fun h => hj (by simp [h])
      exact ⟨j, div_pos (mul_pos (lt_of_le_of_ne (hN j) (Ne.symm hn))
        (sq_pos_of_ne_zero hq)) (mul_pos (mul_pos (by norm_num) hε₀) (hm j))⟩
    change 1 < (n ω).re ∧ 0 < deriv (fun ν : ℝ => (n ν).re) ω
    rw [congr_fun he ω, he]
    exact dispersion A ω₀ ω hA hω hbelow hp
  · intro hf
    have hn : n ω = ((1 - (∑ j, N j * q j ^ 2 / (ε₀ * m j)) /
        (2 * ω ^ 2) : ℝ) : ℂ) := by
      change 1 + ∑ j, (A j : ℂ) /
        (((ω₀ j ^ 2 - ω ^ 2 : ℝ) : ℂ) + Complex.I * (γ j * ω : ℝ)) = _
      simp_rw [fun j => (hf j).1, fun j => (hf j).2]
      exact free_index N q m ε₀ ω
    exact ⟨hn, free_square (n ω) (∑ j, N j * q j ^ 2 / (ε₀ * m j)) ω hn⟩
end MathlibExt.Physics
