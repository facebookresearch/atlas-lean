/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.DelayedKuramoto.CharacteristicMatrix
import Mathlib.Tactic.Linarith

/-!
# Global frequency and linear stability of the delayed Kuramoto network

For the fixed-delay Kuramoto network of `Domains.Biology.Neuroscience.DelayedKuramoto`, if
`cos(Ω τᵢⱼ) > 0` on every edge, every root of the characteristic determinant other than `0` has
negative real part (`re_neg_of_det_characteristicMatrix_eq_zero`). With the results of
`Domains.Biology.Neuroscience.DelayedKuramoto.Field` and
`Domains.Biology.Neuroscience.DelayedKuramoto.CharacteristicMatrix`, this gives the in-phase
solutions, their frequency, the linearization along them, the characteristic matrix, its neutral
root and this sufficient condition for linear stability together (`synchronizedState_spec`).

Source: S. H. Park and J. Lefebvre, *Synchronization and resilience in the Kuramoto white
matter network model with adaptive state-dependent delays*, Journal of Mathematical
Neuroscience 10 (2020) 16, section "Synchronized state and stability with plastic delays",
Eqs. (15)–(17) with `κ = 0`, https://doi.org/10.1186/s13408-020-00091-y.
-/

@[expose] public section

namespace Domains.Biology.Neuroscience.DelayedKuramoto.Network

open Set Matrix MathlibExt.Analysis.ODE.DelayInstability

variable {N : ℕ} (G : Network N)

-- If `cos(Ω τᵢⱼ) > 0` on every edge, every root `z ≠ 0` of `det M(z) = 0` has `Re z < 0`: take a
-- kernel vector `v` and a coordinate `i` where `|vᵢ|` is largest; if `Re z ≥ 0`, its row gives
-- `|z + Kᵢ| ≤ Kᵢ` with `Kᵢ = (g/N) ∑_{j ∈ incoming i} cos(Ω τᵢⱼ) ≥ 0`, which forces `z = 0`.
-- Self-edges are allowed.
theorem re_neg_of_det_characteristicMatrix_eq_zero (Ω : ℝ)
    (hcos : ∀ i, ∀ j ∈ G.incoming i, 0 < Real.cos (Ω * G.lag i j))
    {z : ℂ} (hdet : (G.characteristicMatrix Ω z).det = 0) (hz : z ≠ 0) : z.re < 0 := by
  classical
  by_contra hre
  rw [not_lt] at hre
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_max_image Finset.univ (fun k => ‖v k‖) ⟨k, Finset.mem_univ k⟩
  have hvi : 0 < ‖v i‖ := lt_of_lt_of_le (norm_pos_iff.mpr hk) (hi k (Finset.mem_univ k))
  -- The coefficients `cᵢⱼ = (g/N) cos(Ω τᵢⱼ)` of the edges into `i` are nonnegative.
  have hc0 : ∀ j ∈ G.incoming i, 0 ≤ G.gain / N * Real.cos (Ω * G.lag i j) := fun j hj =>
    mul_nonneg (div_nonneg G.gain_pos.le (Nat.cast_nonneg _)) (hcos i j hj).le
  -- Row `i` of `M(z) v = 0`.
  have hrow : (z + ∑ j ∈ G.incoming i, ((G.gain / N * Real.cos (Ω * G.lag i j) : ℝ) : ℂ)) * v i =
      ∑ j ∈ G.incoming i, ((G.gain / N * Real.cos (Ω * G.lag i j) : ℝ) : ℂ) *
        Complex.exp (-(G.lag i j : ℝ) * z) * v j := by
    have h := congrFun hMv i
    simp only [characteristicMatrix, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal,
      Pi.zero_apply, sub_eq_zero] at h
    rw [h]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul,
      Finset.sum_ite_mem, Finset.univ_inter]
  set K : ℝ := ∑ j ∈ G.incoming i, G.gain / N * Real.cos (Ω * G.lag i j) with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg hc0
  have hKc : (∑ j ∈ G.incoming i, ((G.gain / N * Real.cos (Ω * G.lag i j) : ℝ) : ℂ)) =
      (K : ℂ) := by
    rw [hK, Complex.ofReal_sum]
  rw [hKc] at hrow
  -- Each delayed factor has modulus at most `1`, as `τᵢⱼ ≥ 0` and `Re z ≥ 0`.
  have hexp : ∀ j, ‖Complex.exp (-(G.lag i j : ℝ) * z)‖ ≤ 1 := fun j => by
    rw [Complex.norm_exp]
    have hre' : (-((G.lag i j : ℝ) : ℂ) * z).re = -(G.lag i j : ℝ) * z.re := by
      simp [Complex.mul_re]
    rw [hre', Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (G.lag i j).coe_nonneg) hre
  have hle : ‖(z + K)‖ * ‖v i‖ ≤ K * ‖v i‖ := by
    rw [← norm_mul, hrow, hK, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc0 j hj)]
    calc G.gain / N * Real.cos (Ω * G.lag i j) * ‖Complex.exp (-(G.lag i j : ℝ) * z)‖ * ‖v j‖
        ≤ G.gain / N * Real.cos (Ω * G.lag i j) * 1 * ‖v i‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hexp j) (hc0 j hj)) (hi j (Finset.mem_univ j))
            (norm_nonneg _) (mul_nonneg (hc0 j hj) zero_le_one)
      _ = G.gain / N * Real.cos (Ω * G.lag i j) * ‖v i‖ := by ring
  have hnorm : ‖z + K‖ ≤ K := le_of_mul_le_mul_right hle hvi
  -- `|z + K| ≤ K` with `Re z ≥ 0` and `K ≥ 0` forces `z = 0`.
  have hsq : ‖z + K‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [Complex.sq_norm, Complex.normSq_apply] at hsq
  have hre0 : (z + K).re = z.re + K := by simp
  have him0 : (z + K).im = z.im := by simp
  rw [hre0, him0] at hsq
  have hzre : z.re = 0 := by nlinarith [sq_nonneg z.im]
  have hzim : z.im = 0 := by
    rw [hzre, zero_add] at hsq
    nlinarith [sq_nonneg z.im]
  exact hz (Complex.ext hzre hzim)

/-- **Global frequency and linear stability of the delayed Kuramoto network.**
Let `G` be a network of `N ≥ 2` phase oscillators with common natural frequency `ω₀`, gain
`g > 0`, binary directed coupling given by the incoming sets (`j ∈ incoming i` when `aᵢⱼ = 1`),
no self-coupling (`i ∉ incoming i` for every `i`) and fixed delays `τᵢⱼ ≥ 0`, so that
`θᵢ'(t) = ω₀ + (g/N) ∑_{j ∈ incoming i} sin(θⱼ(t - τᵢⱼ) - θᵢ(t))`. Then:

* for all real `Ω` and `b`, the in-phase path `θᵢ(t) = Ωt + b` (with its history) is a solution
  exactly when `Ω = ω₀ + (g/N) ∑_{j ∈ incoming i} sin(-Ω τᵢⱼ)` for every `i`;
* the frequency `Ω` of every such solution lies in `[ω₀ - g, ω₀ + g]`;
* if every row has the same multiset of incoming delays, some `Ω ∈ [ω₀ - g, ω₀ + g]` makes
  `Ωt + b` a solution for every `b`;
* at each history segment of `Ωt + b`, the right-hand side has Fréchet derivative the linear
  delay map `ε ↦ ((g/N) ∑_{j ∈ incoming i} cos(Ω τᵢⱼ) (εⱼ(-τᵢⱼ) - εᵢ(0)))ᵢ`;
* a complex number `λ` is a characteristic root of this linear delay equation, that is,
  `t ↦ e^{λt} v` solves it for some nonzero `v ∈ ℂᴺ`, exactly when `det M_λ = 0`, where
  `(M_λ)ᵢᵢ = λ + (g/N) ∑_{j ∈ incoming i} cos(Ω τᵢⱼ)` and, for `i ≠ j`,
  `(M_λ)ᵢⱼ = -(g/N) cos(Ω τᵢⱼ) e^{-λ τᵢⱼ}` if `j ∈ incoming i` and `0` otherwise;
* `M_0` sends the all-ones vector to `0`, so `λ = 0` is a characteristic root (the common phase
  shift);
* if `cos(Ω τᵢⱼ) > 0` for every `i` and every `j ∈ incoming i`, every root of `det M_λ = 0`
  other than `λ = 0` has negative real part.

The last item holds for every real `Ω`, whether or not `Ωt` is a solution.

Source: S. H. Park and J. Lefebvre, "Synchronization and resilience in the Kuramoto white matter
network model with adaptive state-dependent delays", Journal of Mathematical Neuroscience 10
(2020) 16, section "Synchronized state and stability with plastic delays", Eqs. (15)–(17) with
`κ = 0`, https://doi.org/10.1186/s13408-020-00091-y. The source's Eq. (17) omits the self-coupling
term of the diagonal, which the hypothesis of no self-coupling makes zero; the last item is
derived here. -/
theorem synchronizedState_spec (hN : 2 ≤ N) (hloop : ∀ i, i ∉ G.incoming i) :
    (∀ Ω b : ℝ, IsSolution G.radius G.field (inPhase N Ω b) ↔
      ∀ i, Ω = G.rowFrequency Ω i) ∧
    (∀ Ω b : ℝ, IsSolution G.radius G.field (inPhase N Ω b) →
      Ω ∈ Icc (G.naturalFrequency - G.gain) (G.naturalFrequency + G.gain)) ∧
    ((∀ i k, G.lagProfile i = G.lagProfile k) →
      ∃ Ω ∈ Icc (G.naturalFrequency - G.gain) (G.naturalFrequency + G.gain),
        ∀ b : ℝ, IsSolution G.radius G.field (inPhase N Ω b)) ∧
    (∀ Ω b t : ℝ, HasFDerivAt G.field (G.linearField ℝ Ω)
      (segment G.radius (inPhase N Ω b) t)) ∧
    (∀ (Ω : ℝ) (z : ℂ),
      (∃ v : Fin N → ℂ, v ≠ 0 ∧ IsSolution G.radius (G.linearField ℂ Ω) (expSolution z v)) ↔
        (G.characteristicMatrix Ω z).det = 0) ∧
    (∀ (Ω : ℝ) (z : ℂ) (i : Fin N), G.characteristicMatrix Ω z i i =
      z + ∑ j ∈ G.incoming i, ((G.gain / N * Real.cos (Ω * G.lag i j) : ℝ) : ℂ)) ∧
    (∀ (Ω : ℝ) (z : ℂ) (i j : Fin N), i ≠ j → G.characteristicMatrix Ω z i j =
      if j ∈ G.incoming i then
        -(((G.gain / N * Real.cos (Ω * G.lag i j) : ℝ) : ℂ) *
          Complex.exp (-(G.lag i j : ℝ) * z))
      else 0) ∧
    (∀ Ω : ℝ, G.characteristicMatrix Ω 0 *ᵥ (1 : Fin N → ℂ) = 0) ∧
    (∀ Ω : ℝ, (∀ i, ∀ j ∈ G.incoming i, 0 < Real.cos (Ω * G.lag i j)) →
      ∀ z : ℂ, (G.characteristicMatrix Ω z).det = 0 → z ≠ 0 → z.re < 0) :=
  ⟨G.isSolution_inPhase_iff,
    fun _ _ h => G.frequency_mem_of_solution (by omega) h,
    G.exists_inPhase_of_lagProfile (by omega),
    G.hasFDerivAt_field_segment,
    G.exists_expSolution_iff_det,
    fun Ω z i => G.characteristicMatrix_diag Ω z i (hloop i),
    fun Ω z _ _ h => G.characteristicMatrix_offDiag Ω z h,
    G.characteristicMatrix_zero_one,
    fun Ω hcos _ hdet hz => G.re_neg_of_det_characteristicMatrix_eq_zero Ω hcos hdet hz⟩

end Domains.Biology.Neuroscience.DelayedKuramoto.Network
