/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.QuantumInformation.MutuallyUnbiasedBasesSix

/-!
# Tests for the maximum number of mutually unbiased bases in dimension six

Constructs a mutually unbiased pair from the standard basis and the normalized
Fourier vectors for a two-point and a three-point index. Verifies both the pair
and its two-member family, derives a maximum of at least two, and excludes every
larger family by restriction. A family repeating the standard basis fails mutual
unbiasedness.

W. K. Wootters, B. D. Fields, Optimal state-determination by mutually unbiased measurements,
Ann. Physics 191 (1989) 363-381, https://doi.org/10.1016/0003-4916(89)90322-9;
Published Lean statement and solution interface for MutuallyUnbiasedBasesSix,
https://raw.githubusercontent.com/openai/math/main/lean/docs/266.md.
-/

namespace MathlibExtTest.QuantumInformation.MutuallyUnbiasedBasesSix

open MathlibExt.QuantumInformation.MutuallyUnbiasedBasesSixWanted
open scoped InnerProductSpace

private noncomputable def omega : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

private theorem omega_add_star : omega + (starRingEnd ℂ) omega = -1 := by
  apply Complex.ext <;> norm_num [omega]

private theorem omega_mul_star : omega * (starRingEnd ℂ) omega = 1 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> norm_num [omega, Complex.mul_re, Complex.mul_im] <;> nlinarith

private theorem omega_sq : omega * omega = (starRingEnd ℂ) omega := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> norm_num [omega, Complex.mul_re, Complex.mul_im] <;> nlinarith

private noncomputable def phases : Fin 6 → Fin 6 → ℂ :=
  ![![1, 1, 1, 1, 1, 1],
    ![1, omega, (starRingEnd ℂ) omega, 1, omega, (starRingEnd ℂ) omega],
    ![1, (starRingEnd ℂ) omega, omega, 1, (starRingEnd ℂ) omega, omega],
    ![1, 1, 1, -1, -1, -1],
    ![1, omega, (starRingEnd ℂ) omega, -1, -omega, -(starRingEnd ℂ) omega],
    ![1, (starRingEnd ℂ) omega, omega, -1, -(starRingEnd ℂ) omega, -omega]]

private theorem phases_inner (i j : Fin 6) :
    dotProduct (phases j) (star (phases i)) = if i = j then 6 else 0 := by
  have hmul : (starRingEnd ℂ) omega * omega = 1 := by simpa [mul_comm] using omega_mul_star
  have hsq : (starRingEnd ℂ) omega * (starRingEnd ℂ) omega = omega := by
    simpa using congrArg (starRingEnd ℂ) omega_sq
  fin_cases i <;> fin_cases j <;>
    norm_num [phases, dotProduct, Fin.sum_univ_succ, omega_mul_star, omega_sq, hmul, hsq] <;>
    ring_nf <;> linear_combination 2 * omega_add_star

private noncomputable def vectors (j : Fin 6) : EuclideanSpace ℂ (Fin 6) :=
  WithLp.toLp 2 (fun k ↦ (Real.sqrt 6 : ℂ)⁻¹ * phases j k)

private theorem vectors_orthonormal : Orthonormal ℂ vectors := by
  rw [orthonormal_iff_ite]
  intro i j
  have hs6 : (Real.sqrt 6 : ℂ) * (Real.sqrt 6 : ℂ) = 6 := by
    norm_cast
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ k, ((Real.sqrt 6 : ℂ)⁻¹ * phases j k) *
    (starRingEnd ℂ) ((Real.sqrt 6 : ℂ)⁻¹ * phases i k)) = _
  simp only [map_mul, map_inv₀, Complex.conj_ofReal]
  have hmul (a b : ℂ) : (Real.sqrt 6 : ℂ)⁻¹ * a * ((Real.sqrt 6 : ℂ)⁻¹ * b) =
      ((Real.sqrt 6 : ℂ)⁻¹ * (Real.sqrt 6 : ℂ)⁻¹) * (a * b) := by ring
  simp_rw [hmul]
  rw [← Finset.mul_sum]
  change ((Real.sqrt 6 : ℂ)⁻¹ * (Real.sqrt 6 : ℂ)⁻¹) *
    dotProduct (phases j) (star (phases i)) = _
  rw [← mul_inv, hs6, phases_inner]
  split_ifs <;> norm_num

private noncomputable def mubBasis :
    OrthonormalBasis (Fin 6) ℂ (EuclideanSpace ℂ (Fin 6)) :=
  OrthonormalBasis.mk vectors_orthonormal
    (vectors_orthonormal.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge

private theorem mubBasis_apply (i : Fin 6) : mubBasis i = vectors i := by
  simp [mubBasis, OrthonormalBasis.coe_mk]

private theorem omega_normSq : Complex.normSq omega = 1 := by
  apply Complex.ofReal_injective
  rw [← Complex.mul_conj, Complex.ofReal_one]
  exact omega_mul_star

private theorem phases_normSq (i j : Fin 6) : Complex.normSq (phases i j) = 1 := by
  fin_cases i <;> fin_cases j <;> norm_num [phases, omega_normSq]

private theorem standard_mub_pair : IsMUBPair (EuclideanSpace.basisFun (Fin 6) ℂ) mubBasis := by
  intro i j
  rw [EuclideanSpace.basisFun_inner, mubBasis_apply]
  change ‖(Real.sqrt 6 : ℂ)⁻¹ * phases j i‖ ^ 2 = (1 / 6 : ℝ)
  rw [Complex.sq_norm, Complex.normSq_mul, Complex.normSq_inv, phases_normSq]
  norm_num

private noncomputable def pairFamily : Fin 2 →
    OrthonormalBasis (Fin 6) ℂ (EuclideanSpace ℂ (Fin 6)) :=
  ![EuclideanSpace.basisFun (Fin 6) ℂ, mubBasis]

private theorem pairFamily_unbiased : IsMUBFamily 2 pairFamily := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact standard_mub_pair
  · intro k l
    rw [← inner_conj_symm, RCLike.norm_conj]
    exact standard_mub_pair l k
  · exact (hij rfl).elim

example : IsMUBPair (EuclideanSpace.basisFun (Fin 6) ℂ) mubBasis := standard_mub_pair

example : IsMUBFamily 2 pairFamily := pairFamily_unbiased

example : ∃ N, 2 ≤ N ∧ IsMaxMUBNumberSix N ∧ ∀ M, N < M →
    ¬ ∃ F : Fin M → OrthonormalBasis (Fin 6) ℂ (EuclideanSpace ℂ (Fin 6)),
      IsMUBFamily M F := by
  obtain ⟨N, hN⟩ := conjecture_holds
  have htwo : 2 ≤ N := by
    by_contra h
    have hsmall : N + 1 ≤ 2 := by omega
    let e : Fin (N + 1) ↪ Fin 2 := Fin.castLEEmb hsmall
    apply hN.2
    refine ⟨pairFamily ∘ e, ?_⟩
    intro i j hij
    exact pairFamily_unbiased (e i) (e j) (fun he ↦ hij (e.injective he))
  refine ⟨N, htwo, hN, ?_⟩
  rintro M hM ⟨F, hF⟩
  let e : Fin (N + 1) ↪ Fin M := Fin.castLEEmb hM
  apply hN.2
  refine ⟨F ∘ e, ?_⟩
  intro i j hij
  exact hF (e i) (e j) (fun he ↦ hij (e.injective he))

example : ¬ IsMUBFamily 2
    (fun _ ↦ EuclideanSpace.basisFun (Fin 6) ℂ) := by
  intro h
  have hp := h 0 1 (by decide) 0 0
  have hs : ⟪EuclideanSpace.basisFun (Fin 6) ℂ 0,
      EuclideanSpace.basisFun (Fin 6) ℂ 0⟫_ℂ = 1 :=
    inner_self_eq_one_of_norm_eq_one ((EuclideanSpace.basisFun (Fin 6) ℂ).norm_eq_one 0)
  rw [hs] at hp
  norm_num at hp

end MathlibExtTest.QuantumInformation.MutuallyUnbiasedBasesSix
