/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.Toeplitz
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring

/-! # Szegő trace moments for banded Toeplitz sections

Products of finite translations clip only a fixed number of rows at the two ends. Their
normalized traces therefore pick out precisely the zero Fourier mode in the limit.
-/

public section

open Real Filter Finset MeasureTheory
open scoped BigOperators Topology

namespace Matrix

/-- **Banded Toeplitz sections.** For finitely supported complex coefficients $a_d$, the
order-$n$ Toeplitz section is the matrix with entries $a_{i-j}$ for $0\le i,j<n$. -/
@[expose] def bandToeplitz (a : ℤ →₀ ℂ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  of fun i j ↦ a ((i.val : ℤ) - j.val)

/-- **Entrywise real images of banded sections are Toeplitz.** Applying any function
$g:\mathbb C\to\mathbb R$ entrywise to a banded Toeplitz section of positive order gives a real
Toeplitz matrix. -/
theorem isToeplitzMatrix_map_bandToeplitz (a : ℤ →₀ ℂ) (n : ℕ) (g : ℂ → ℝ) :
    MetaMathlibExt.IsToeplitzMatrix ((bandToeplitz a (n + 1)).map g) :=
  MetaMathlibExt.isToeplitzMatrix_of_witness (c := fun d ↦ g (a d)) fun _ _ ↦ rfl

namespace SzegoMoment

-- A single translation with fixed lower and upper boundary margins on the row index.
private def clip (n : ℕ) (d : ℤ) (l h : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  of fun i j ↦ if l ≤ i.val ∧ i.val + h < n ∧ (i.val : ℤ) - j.val = d then 1 else 0

private lemma clip_zero (n : ℕ) : clip n 0 0 0 = 1 := by
  ext i j; by_cases e : i = j
  · subst j; simp [clip]
  · have hn : (i.val : ℤ) - j.val ≠ 0 := by intro h; exact e (Fin.ext (by omega))
    simp [clip, hn, e]

private lemma clip_mul (n : ℕ) (d e : ℤ) (l h : ℕ) :
    clip n d l h * clip n e 0 0 = clip n (d + e) (max l d.toNat) (max h (-d).toNat) := by
  classical
  ext i j; rw [Matrix.mul_apply]
  by_cases valid : max l d.toNat ≤ i.val ∧ i.val + max h (-d).toNat < n ∧
      (i.val : ℤ) - j.val = d + e
  · let k : Fin n := ⟨((i.val : ℤ) - d).toNat, by omega⟩
    have hk : (k.val : ℤ) = (i.val : ℤ) - d := by dsimp [k]; omega
    rw [sum_eq_single k]
    · simp only [clip, of_apply, ite_eq_left valid]
      rw [ite_eq_left (by omega), ite_eq_left (by omega), one_mul]
    · intro b _ hb
      have bad : ¬ (l ≤ i.val ∧ i.val + h < n ∧ (i.val : ℤ) - b.val = d) := by
        intro ok; exact hb (Fin.ext (by omega))
      simp [clip, bad]
    · simp
  · rw [show clip n (d + e) (max l d.toNat) (max h (-d).toNat) i j = 0 from ite_eq_right valid]
    apply sum_eq_zero; intro b _
    simp only [clip, of_apply]; split_ifs <;> first | omega | simp

private lemma band_sum (a : ℤ →₀ ℂ) (n : ℕ) :
    bandToeplitz a n = ∑ e ∈ a.support, a e • clip n e 0 0 := by
  ext i j; let d := (i.val : ℤ) - j.val
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, clip, of_apply, Nat.zero_le,
    true_and, Nat.add_zero, i.isLt]
  change a d = ∑ e ∈ a.support, a e * (if d = e then 1 else 0)
  simp [mul_ite]

private lemma clip_trace (n : ℕ) (d : ℤ) (l h : ℕ) :
    (clip n d l h).trace = if d = 0 then ((n - (l + h) : ℕ) : ℂ) else 0 := by
  classical
  by_cases hd : d = 0
  · subst d
    let P (i : Fin n) := l ≤ i.val ∧ i.val + h < n
    let s := univ.filter P
    let e : s ≃ Fin (n - (l + h)) :=
      { toFun := fun i ↦ ⟨i.1.val - l, by have := (mem_filter.mp i.2).2; dsimp [P] at this; omega⟩
        invFun := fun k ↦ ⟨⟨k.val + l, by have := k.isLt; omega⟩, mem_filter.mpr ⟨mem_univ _, by
          change l ≤ k.val + l ∧ k.val + l + h < n; have := k.isLt; omega⟩⟩
        left_inv := fun i ↦ by apply Subtype.ext; apply Fin.ext; change i.1.val - l + l = _
                               exact Nat.sub_add_cancel (mem_filter.mp i.2).2.1
        right_inv := fun k ↦ Fin.ext (by change k.val + l - l = k.val; omega) }
    have size := Fintype.card_congr e
    simp only [Fintype.card_coe, Fintype.card_fin] at size
    simp only [trace, diag_apply, clip, of_apply, sub_self, and_true, ite_true]
    change (∑ i : Fin n, if P i then (1 : ℂ) else 0) = _
    rw [← sum_filter]; simp [← size, s]
  · simp [trace, clip, hd, Ne.symm hd]


private noncomputable abbrev period := 2 * π
private noncomputable abbrev wave (d : ℤ) (θ : ℝ) := fourier d (θ : AddCircle period)
private noncomputable abbrev symbol (a : ℤ →₀ ℂ) (θ : ℝ) := ∑ e ∈ a.support, a e * wave e θ
private noncomputable abbrev avg (f : ℝ → ℂ) := period⁻¹ • ∫ θ in (0 : ℝ)..period, f θ

private lemma wave_cont (d : ℤ) : Continuous (wave d) :=
  (fourier (T := period) d).continuous.comp (AddCircle.continuous_mk' period)

private lemma avg_wave (d : ℤ) : avg (wave d) = if d = 0 then 1 else 0 := by
  let _ : Fact (0 < period) := ⟨by positivity⟩
  have h := fourierCoeff_eq_intervalIntegral (T := period) (fourier d) 0 0
  rw [fourierCoeff_fourier] at h
  simpa only [Pi.single_apply, neg_zero, fourier_zero, one_smul, zero_add, one_div,
    eq_comm (a := 0) (b := d)] using h.symm

private lemma base_limit (d : ℤ) (l h : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹ * (clip n d l h).trace) atTop (𝓝 (avg (wave d))) := by
  simp_rw [clip_trace]; rw [avg_wave]; by_cases hd : d = 0
  · simp only [hd, ite_true]; apply (tendsto_add_atTop_iff_nat (l + h)).mp
    simpa [Nat.cast_add, div_eq_mul_inv, mul_comm] using
      (tendsto_natCast_div_add_atTop (𝕜 := ℂ) ((l : ℂ) + h))
  · simp [hd]

private lemma avg_succ (a : ℤ →₀ ℂ) (k : ℕ) (d : ℤ) :
    avg (fun θ ↦ wave d θ * symbol a θ ^ (k + 1)) =
      ∑ e ∈ a.support, a e * avg (fun θ ↦ wave (d + e) θ * symbol a θ ^ k) := by
  have hc : Continuous (symbol a) :=
    continuous_finsetSum _ (fun e _ ↦ continuous_const.mul (wave_cont e))
  have point (θ : ℝ) : wave d θ * symbol a θ ^ (k + 1) =
      ∑ e ∈ a.support, a e * (wave (d + e) θ * symbol a θ ^ k) := by
    rw [pow_succ, mul_comm (symbol a θ ^ k), ← mul_assoc]; unfold symbol
    rw [Finset.mul_sum, Finset.sum_mul]; apply sum_congr rfl; intro e _
    simp only [wave, fourier_add]; ring
  simp_rw [avg, point]
  rw [intervalIntegral.integral_finsetSum, Finset.smul_sum]
  · apply sum_congr rfl; intro e _; rw [intervalIntegral.integral_const_mul, Algebra.smul_def,
      Algebra.smul_def]; ring
  · intro e _; exact (continuous_const.mul ((wave_cont _).mul (hc.pow k))).intervalIntegrable _ _

private theorem limit (a : ℤ →₀ ℂ) (k : ℕ) (d : ℤ) (l h : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹ * (clip n d l h * bandToeplitz a n ^ k).trace) atTop
      (𝓝 (avg (fun θ ↦ wave d θ * symbol a θ ^ k))) := by
  induction k generalizing d l h with
  | zero => simpa using base_limit d l h
  | succ k ih =>
    rw [avg_succ]; have lim := tendsto_finsetSum a.support fun e _ ↦
      (ih (d + e) (max l d.toNat) (max h (-d).toNat)).const_mul (a e)
    refine lim.congr (fun n ↦ ?_)
    rw [pow_succ', ← Matrix.mul_assoc]; nth_rw 2 [band_sum a n]
    simp only [Matrix.mul_smul, clip_mul, Matrix.sum_mul, Matrix.smul_mul,
      trace_sum, trace_smul, smul_eq_mul, Finset.mul_sum]
    apply sum_congr rfl; intro e _; ring

end SzegoMoment

open SzegoMoment in
/-- **Szegő trace moment limit for banded Toeplitz matrices.**
For finite Fourier coefficients $a_d$, write $f(\theta)=\sum_d a_d e^{id\theta}$ and let
$T_n$ be the order-$n$ matrix with entries $a_{i-j}$. For each fixed $k\ge 0$, its normalized
trace $\operatorname{tr}(T_n^k)/n$ tends to $(2\pi)^{-1}\int_0^{2\pi} f(\theta)^k\,d\theta$.
In particular this applies to real trigonometric polynomials and their Hermitian sections;
the moment identity does not require the coefficients to have conjugate symmetry.

Source: R. M. Gray, *Toeplitz and Circulant Matrices: A Review*, Foundations and Trends in
Communications and Information Theory 2(3) (2006), 155–239, doi:10.1561/0100000006,
§4.1, (4.5), (4.8), pp. 39–40 and §4.3, Theorem 4.1, (4.28), p. 47 of the author's copy
(https://ee.stanford.edu/~gray/toeplitz.pdf). Gray presents the banded case of Szegő’s eigenvalue
distribution theorem as a power-sum limit for positive exponents. We give its trace form; the
zeroth moment is derived here. -/
theorem tendsto_normalized_trace_bandToeplitz_pow (a : ℤ →₀ ℂ) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹ * (bandToeplitz a n ^ k).trace) atTop
      (𝓝 ((2 * π)⁻¹ • ∫ θ in (0 : ℝ)..2 * π,
        (∑ d ∈ a.support, a d * fourier d (θ : AddCircle (2 * π))) ^ k)) := by
  simpa only [clip_zero, one_mul, wave, fourier_zero] using limit a k 0 0 0

end Matrix
