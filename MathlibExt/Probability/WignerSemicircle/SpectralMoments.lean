/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import MathlibExt.Analysis.InnerProductSpace.SpectralLinearStatistics
public import MathlibExt.Probability.WignerMatrix
public import MathlibExt.Probability.WignerSemicircle.Walk

import MathlibExt.LinearAlgebra.Matrix.TracePowClosedWalks

/-!
# Spectral statistics of Wigner matrices

For the Wigner matrix `W_n` of an array `X` with eigenvalues `λ_1, …, λ_n`:

* for `k ≥ 1`, the `k`-th moment `n⁻¹ ∑_j (λ_j / √n)^k` of its normalized empirical spectral
  measure is the normalized trace moment `traceMoment X n k`, since `∑_j λ_jᵏ = tr W_nᵏ` is a sum
  over closed walks;
* for an `L`-Lipschitz `f`, `n⁻¹ ∑_j f (λ_j / √n)` moves by at most
  `L (n⁻² ∑_{i,j} (X_{ij} - Y_{ij})²)^{1/2}` when `X` is replaced by `Y`, by the Hoffman–Wielandt
  inequality (Tao, *Topics in Random Matrix Theory*, Lemma 2.4.3).
-/

@[expose] public section

namespace MathlibExt.Probability.WignerSemicircle

open Finset
open scoped NNReal
open MathlibExt.Analysis.WignerSemicircleWanted.Analysis.WignerSemicircleProblem

namespace SpectralMoments

/-- **Power sums of eigenvalues.** For a Hermitian `n × n` matrix `A` with eigenvalues `λ_j` and
`k : ℕ`, `tr (A ^ k) = ∑_j λ_j ^ k`. -/
private theorem trace_pow_eq_sum_eigenvalues_pow {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (k : ℕ) :
    (A ^ k).trace = ∑ j, ((hA.eigenvalues j : ℝ) : ℂ) ^ k := by
  calc (A ^ k).trace = (Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
        (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) ^ k)).trace := by
          rw [map_pow, ← hA.spectral_theorem]
    _ = ∑ j, ((hA.eigenvalues j : ℝ) : ℂ) ^ k := by
          rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
            one_mul, Matrix.diagonal_pow, Matrix.trace_diagonal]
          exact Finset.sum_congr rfl fun j _ => rfl

end SpectralMoments

/-- **The moments of the empirical spectral measure are trace moments.** For an array `X`, `n`,
`k ≥ 1` and `ω`, `n⁻¹ ∑_j (λ_j / √n)^k = traceMoment X n k ω`, where `λ_j` are the eigenvalues of
the Wigner matrix `W_n(ω)`. -/
theorem inv_mul_sum_eigenvalues_pow_eq_traceMoment {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ) (n : ℕ)
    {k : ℕ} (hk : 0 < k) (ω : Ω) :
    (n : ℝ)⁻¹ * ∑ j, ((wignerMatrix_isHermitian X n ω).eigenvalues j / Real.sqrt n) ^ k =
      traceMoment X n k ω := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have key : ∑ j, (wignerMatrix_isHermitian X n ω).eigenvalues j ^ (m + 1) =
      ∑ w : Fin (m + 1) → Fin n, ∏ t, X (walkEdge (fun s => (w s : ℕ)) t).1
        (walkEdge (fun s => (w s : ℕ)) t).2 ω := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_prod]
    rw [← SpectralMoments.trace_pow_eq_sum_eigenvalues_pow, Matrix.trace_pow_eq_sum_prod_cyclic]
    refine Finset.sum_congr rfl fun w _ => Finset.prod_congr rfl fun t _ => ?_
    rw [walkEdge, finRotate_apply]
    rfl
  rw [traceMoment, ← key]
  simp_rw [div_pow, ← Finset.sum_div]
  ring

/-- **Lipschitz spectral statistics of Wigner matrices are stable.** For arrays `X`, `Y`, `n`,
`ω` and an `L`-Lipschitz `f : ℝ → ℝ`, with `λ_j` and `λ'_j` the eigenvalues of the Wigner matrices
of `X` and `Y`,
`|n⁻¹ ∑_j f (λ_j / √n) - n⁻¹ ∑_j f (λ'_j / √n)| ≤ L (n⁻² ∑_{i,j < n} (X_{ij} - Y_{ij})²)^{1/2}`,
where `X_{ij}` stands for `X (min i j) (max i j) ω`. -/
theorem abs_inv_mul_sum_sub_inv_mul_sum_le {Ω : Type*} (X Y : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω)
    {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) :
    |(n : ℝ)⁻¹ * ∑ j, f ((wignerMatrix_isHermitian X n ω).eigenvalues j / Real.sqrt n) -
        (n : ℝ)⁻¹ * ∑ j, f ((wignerMatrix_isHermitian Y n ω).eigenvalues j / Real.sqrt n)| ≤
      L * Real.sqrt (((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
        (X (min (i : ℕ) j) (max (i : ℕ) j) ω - Y (min (i : ℕ) j) (max (i : ℕ) j) ω) ^ 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, sub_self, abs_zero]
    positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  -- `x ↦ f (x / √n)` is `L / √n`-Lipschitz.
  have hg : LipschitzWith (L * (NNReal.sqrt n)⁻¹) (fun x => f (x / Real.sqrt n)) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_mul, NNReal.coe_inv, Real.coe_sqrt, NNReal.coe_natCast]
    calc dist (f (x / Real.sqrt n)) (f (y / Real.sqrt n))
        ≤ L * dist (x / Real.sqrt n) (y / Real.sqrt n) := hf.dist_le_mul _ _
      _ = L * (Real.sqrt n)⁻¹ * dist x y := by
          rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hsn]
          ring
  have hnorm : ∑ i, ∑ j, Complex.normSq (wignerMatrix X n ω i j - wignerMatrix Y n ω i j) =
      ∑ i : Fin n, ∑ j : Fin n,
        (X (min (i : ℕ) j) (max (i : ℕ) j) ω - Y (min (i : ℕ) j) (max (i : ℕ) j) ω) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [wignerMatrix]
    rw [← Complex.ofReal_sub, Complex.normSq_ofReal, sq]
  have h : |∑ j, f ((wignerMatrix_isHermitian X n ω).eigenvalues j / Real.sqrt n) -
      ∑ j, f ((wignerMatrix_isHermitian Y n ω).eigenvalues j / Real.sqrt n)| ≤
      ((L * (NNReal.sqrt n)⁻¹ : ℝ≥0) : ℝ) * Real.sqrt n *
        Real.sqrt (∑ i, ∑ j, Complex.normSq (wignerMatrix X n ω i j - wignerMatrix Y n ω i j)) :=
    Matrix.IsHermitian.abs_sum_sub_sum_le_of_lipschitzWith _ _ hg
  rw [hnorm, NNReal.coe_mul, NNReal.coe_inv, Real.coe_sqrt, NNReal.coe_natCast,
    inv_mul_cancel_right₀ hsn.ne'] at h
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hn'),
    Real.sqrt_mul (inv_nonneg.2 (sq_nonneg _)), Real.sqrt_inv, Real.sqrt_sq hn'.le]
  calc _ ≤ (n : ℝ)⁻¹ * (L * Real.sqrt _) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.2 hn'.le)
    _ = _ := by ring

end MathlibExt.Probability.WignerSemicircle
