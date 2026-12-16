/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.FiniteMarkovChainConvergence
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Rank-one perturbations of finite gene network chains

`WantedExt.Biology.GeneNetworkRankOneWanted.fundamentalMatrix` defines the fundamental matrix.
`WantedExt.Biology.GeneNetworkRankOneWanted.stationaryDistribution_rankOne` gives uniqueness,
nonsingularity, and the stationary distribution and fundamental matrix corrections for
irreducible row-stochastic rank-one perturbations.

## Main results

* `WantedExt.Biology.GeneNetworkRankOneWanted.stationaryDistribution_rankOne`.

## References

X. Qian, I. Ivanov, N. Ghaffari and E. R. Dougherty,
"Intervention in gene regulatory networks via greedy control policies based on
long-run behavior", BMC Systems Biology 3 (2009), 61, Theorems 1–3, Equation (12)
and the gene-flipping specialization, https://doi.org/10.1186/1752-0509-3-61.
-/

@[expose] public section

namespace WantedExt.Biology.GeneNetworkRankOneWanted

open Matrix
open MathlibExt.Probability.FiniteMarkovChainConvergence

/-- The fundamental matrix `(I - P + e πᵀ)⁻¹` of a square matrix `P` and a row vector `π`
(row-vector convention): `e πᵀ` is the matrix each of whose rows is `π`, and `⁻¹` is Lean's matrix
inverse, which is `0` when `I - P + e πᵀ` is singular. -/
noncomputable def fundamentalMatrix {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (π : S → ℝ) : Matrix S S ℝ :=
  (1 - P + vecMulVec (fun _ => 1) π)⁻¹

private theorem fixed_constant {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (P : Matrix S S ℝ) (hP : P ∈ rowStochastic ℝ S) (hirr : P.IsIrreducible)
    (v : S → ℝ) (hv : P *ᵥ v = v) : ∃ c : ℝ, v = fun _ => c := by
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  have hmax : ∀ y, v y ≤ v x := fun y => hx y (Finset.mem_univ y)
  have hpv : ∀ k : ℕ, P ^ k *ᵥ v = v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mulVec_mulVec, hv, ih]
  refine ⟨v x, funext fun y => ?_⟩
  obtain ⟨k, _, hk⟩ := (isIrreducible_iff_exists_pow_pos hirr.nonneg).1 hirr x y
  have hsum : ∑ z, (P ^ k) x z * (v x - v z) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_row_of_mem_rowStochastic (pow_mem hP k) x]
    have hh := congrFun (hpv k) x
    simpa [mulVec, dotProduct] using sub_eq_zero.2 hh.symm
  have hle : (P ^ k) x y * (v x - v y) ≤ 0 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun z _ => mul_nonneg
      (pow_apply_nonneg hirr.nonneg k x z) (sub_nonneg.2 (hmax z)))
      (Finset.mem_univ y)
  nlinarith [hmax y]

private theorem normalized_unique {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (π : S → ℝ) (hπ1 : ∑ y, π y = 1)
    (hπP : π ᵥ* P = π) (hdet : (1 - P + vecMulVec (fun _ => 1) π).det ≠ 0)
    (μ : S → ℝ) (hμ1 : ∑ y, μ y = 1) (hμP : μ ᵥ* P = μ) : μ = π := by
  let A := 1 - P + vecMulVec (fun _ => 1) π
  have hμA : μ ᵥ* A = π := by
    simp [A, vecMul_add, vecMul_sub, vecMul_vecMulVec, hμP, dotProduct, hμ1]
  have hπA : π ᵥ* A = π := by
    simp [A, vecMul_add, vecMul_sub, vecMul_vecMulVec, hπP, dotProduct, hπ1]
  have hAA : A * A⁻¹ = 1 := mul_nonsing_inv A (isUnit_iff_ne_zero.2 hdet)
  calc
    μ = (μ ᵥ* A) ᵥ* A⁻¹ := by rw [vecMul_vecMul, hAA, vecMul_one]
    _ = (π ᵥ* A) ᵥ* A⁻¹ := by rw [hμA, hπA]
    _ = π := by rw [vecMul_vecMul, hAA, vecMul_one]

private theorem normalized_fundamental_det {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (Q : Matrix S S ℝ) (hQ : Q ∈ rowStochastic ℝ S) (hirr : Q.IsIrreducible)
    (π ρ : S → ℝ) (hπ1 : ∑ y, π y = 1)
    (hρ : (∀ y, 0 ≤ ρ y) ∧ (∑ y, ρ y = 1) ∧ ρ ᵥ* Q = ρ) :
    (1 - Q + vecMulVec (fun _ => 1) π).det ≠ 0 := by
  have hleft : ρ ᵥ* (1 - Q + vecMulVec (fun _ => 1) π) = π := by
    simp [vecMul_add, vecMul_sub, vecMul_vecMulVec, hρ.2.2, dotProduct, hρ.2.1]
  intro hdet
  obtain ⟨v, hv, hAv⟩ := exists_mulVec_eq_zero_iff.2 hdet
  have hd : π ⬝ᵥ v = 0 := by
    rw [← hleft, ← dotProduct_mulVec, hAv, dotProduct_zero]
  have hfix : Q *ᵥ v = v := by
    have hh : v - Q *ᵥ v = 0 := by
      simpa [add_mulVec, sub_mulVec, vecMulVec_mulVec, hd] using hAv
    exact (sub_eq_zero.1 hh).symm
  obtain ⟨c, rfl⟩ := fixed_constant Q hQ hirr v hfix
  have hc : c = 0 := by simpa [dotProduct, ← Finset.sum_mul, hπ1] using hd
  exact hv (by funext y; exact hc)

/-- **Stationary distribution and fundamental matrix under a rank-one perturbation.**
For a finite nonempty state space, let `P` and `P + a bᵀ` be irreducible row-stochastic
matrices, with `∑ b = 0`. If `π` is the stationary distribution of `P`, the perturbed
stationary distribution is `π + ((πᵀ a) / (1 - bᵀ Z a)) bᵀ Z`, where
`Z = (I - P + e πᵀ)⁻¹`. Both stationary distributions are unique, both defining
matrices are nonsingular, and the denominator is nonzero. The perturbed fundamental
matrix is the product of the two displayed corrections. Aperiodicity is not assumed.

For Boolean states `Fin n → Bool`, control at state `x` that flips gene `g : Fin n`
is the instance `a = Pi.single x 1` and
`b y = P (Function.update x g (!(x g))) y - P x y`, assuming the controlled chain
is irreducible. This replaces row `x` by the flipped state's row, and specializes
`πᵀ a` to `π x` and `Z a` to column `x` of `Z`.

Source: X. Qian, I. Ivanov, N. Ghaffari and E. R. Dougherty,
"Intervention in gene regulatory networks via greedy control policies based on
long-run behavior", BMC Systems Biology 3 (2009), 61, Theorems 1–3, Equation (12)
and the gene-flipping specialization, https://doi.org/10.1186/1752-0509-3-61. -/
public theorem stationaryDistribution_rankOne
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (P : Matrix S S ℝ) (a b π : S → ℝ)
    (hP : P ∈ rowStochastic ℝ S) (hPirr : P.IsIrreducible)
    (hb : ∑ y, b y = 0)
    (hQ : P + vecMulVec a b ∈ rowStochastic ℝ S)
    (hQirr : (P + vecMulVec a b).IsIrreducible)
    (hπ0 : ∀ y, 0 ≤ π y) (hπ1 : ∑ y, π y = 1) (hπP : π ᵥ* P = π) :
    let Q := P + vecMulVec a b
    let π' := (exists_stationary hQ).choose
    let Z := fundamentalMatrix P π
    let d := 1 - b ⬝ᵥ (Z *ᵥ a)
    (∀ μ : S → ℝ, (∑ y, μ y = 1) → μ ᵥ* P = μ → μ = π) ∧
    (∀ μ : S → ℝ, (∑ y, μ y = 1) → μ ᵥ* Q = μ → μ = π') ∧
    (1 - P + vecMulVec (fun _ => 1) π).det ≠ 0 ∧
    d ≠ 0 ∧
    π' = π + ((π ⬝ᵥ a) / d) • (b ᵥ* Z) ∧
    (1 - Q + vecMulVec (fun _ => 1) π').det ≠ 0 ∧
    fundamentalMatrix Q π' =
      (1 - ((π ⬝ᵥ a) / d) • vecMulVec (fun _ => 1) (b ᵥ* Z)) *
        (Z + (1 / d) • vecMulVec (Z *ᵥ a) (b ᵥ* Z))
    := by
  classical
  dsimp only
  let Q := P + vecMulVec a b
  let ρ := (exists_stationary hQ).choose
  have hρ1 : ∑ y, ρ y = 1 := (exists_stationary hQ).choose_spec.2.1
  have hρQ : ρ ᵥ* Q = ρ := (exists_stationary hQ).choose_spec.2.2
  let A := 1 - P + vecMulVec (fun _ => 1) π
  let Z := fundamentalMatrix P π
  let M := A - vecMulVec a b
  let d := 1 - b ⬝ᵥ (Z *ᵥ a)
  have hA : A.det ≠ 0 := normalized_fundamental_det P hP hPirr π π hπ1 ⟨hπ0, hπ1, hπP⟩
  have hM : M.det ≠ 0 := by
    have heq : M = 1 - Q + vecMulVec (fun _ => 1) π := by
      dsimp [M, A, Q]
      abel
    rw [heq]
    exact normalized_fundamental_det Q hQ hQirr π ρ hπ1 (exists_stationary hQ).choose_spec
  have hAZ : A * Z = 1 := mul_nonsing_inv A (isUnit_iff_ne_zero.2 hA)
  have hZA : Z * A = 1 := nonsing_inv_mul A (isUnit_iff_ne_zero.2 hA)
  have hπA : π ᵥ* A = π := by
    simp [A, vecMul_add, vecMul_sub, vecMul_vecMulVec, hπP, dotProduct, hπ1]
  have hπZ : π ᵥ* Z = π := by
    calc
      π ᵥ* Z = (π ᵥ* A) ᵥ* Z := by rw [hπA]
      _ = π := by rw [vecMul_vecMul, hAZ, vecMul_one]
  have hMX : M *ᵥ (Z *ᵥ a) = d • a := by
    rw [sub_mulVec, mulVec_mulVec, hAZ, one_mulVec, vecMulVec_mulVec]
    ext y
    simp [d]
    ring
  have hd : d ≠ 0 := by
    intro hd
    have hX : Z *ᵥ a = 0 := eq_zero_of_mulVec_eq_zero hM (by simpa [hd] using hMX)
    have : d = 1 := by simp [d, hX]
    exact one_ne_zero (this.symm.trans hd)
  have hρA : ρ ᵥ* A = π + (ρ ⬝ᵥ a) • b := by
    have hdiff : ρ ᵥ* P = ρ - (ρ ⬝ᵥ a) • b := by
      have hh : ρ ᵥ* P + (ρ ⬝ᵥ a) • b = ρ := by
        simpa [Q, vecMul_add, vecMul_vecMulVec] using hρQ
      exact eq_sub_of_add_eq hh
    simp only [A, vecMul_add, vecMul_sub, vecMul_one, hdiff, vecMul_vecMulVec]
    have hsum : ρ ⬝ᵥ (fun _ => 1) = 1 := by simpa [dotProduct] using hρ1
    rw [hsum, one_smul]
    abel
  have hρformula : ρ = π + (ρ ⬝ᵥ a) • (b ᵥ* Z) := by
    calc
      ρ = (ρ ᵥ* A) ᵥ* Z := by rw [vecMul_vecMul, hAZ, vecMul_one]
      _ = π + (ρ ⬝ᵥ a) • (b ᵥ* Z) := by
        rw [hρA, add_vecMul, smul_vecMul, hπZ]
  have hscalar : ρ ⬝ᵥ a = (π ⬝ᵥ a) / d := by
    have hh := congrArg (fun v => v ⬝ᵥ a) hρformula
    rw [add_dotProduct, smul_dotProduct, ← dotProduct_mulVec] at hh
    simp only [smul_eq_mul] at hh
    apply (eq_div_iff hd).2
    dsimp only [d]
    nlinarith
  have hB : (1 - Q + vecMulVec (fun _ => 1) ρ).det ≠ 0 :=
    normalized_fundamental_det Q hQ hQirr ρ ρ hρ1 (exists_stationary hQ).choose_spec
  refine ⟨fun μ hμ1 hμP => normalized_unique P π hπ1 hπP hA μ hμ1 hμP,
    fun μ hμ1 hμQ => normalized_unique Q ρ hρ1 hρQ hB μ hμ1 hμQ,
    hA, hd, ?_, hB, ?_⟩
  · change ρ = π + ((π ⬝ᵥ a) / d) • (b ᵥ* Z)
    rw [← hscalar]
    exact hρformula
  · let e : S → ℝ := fun _ => 1
    let r := b ᵥ* Z
    let t := (π ⬝ᵥ a) / d
    let B := 1 - Q + vecMulVec e ρ
    let W := Z + (1 / d) • vecMulVec (Z *ᵥ a) r
    have hPe : P *ᵥ e = e := one_vecMul_of_mem_rowStochastic hP
    have hAe : A *ᵥ e = e := by
      rw [add_mulVec, sub_mulVec, one_mulVec, hPe, sub_self]
      ext y
      simp [e, vecMulVec_mulVec, dotProduct, hπ1]
    have hZe : Z *ᵥ e = e := by
      calc
        Z *ᵥ e = Z *ᵥ (A *ᵥ e) := by rw [hAe]
        _ = e := by rw [mulVec_mulVec, hZA, one_mulVec]
    have hre : r ⬝ᵥ e = 0 := by
      change b ᵥ* Z ⬝ᵥ e = 0
      rw [← dotProduct_mulVec, hZe]
      simpa [e, dotProduct] using hb
    have hMe : M *ᵥ e = e := by
      rw [sub_mulVec, hAe, vecMulVec_mulVec]
      have hbe : b ⬝ᵥ e = 0 := by simpa [e, dotProduct] using hb
      simp [hbe]
    have hMZ : M * Z = 1 - vecMulVec a r := by
      rw [sub_mul, hAZ, vecMulVec_mul]
    have hMW : M * W = 1 := by
      dsimp only [W]
      rw [mul_add, Matrix.mul_smul, mul_vecMulVec, hMX, smul_vecMulVec, smul_smul,
        hMZ, one_div_mul_cancel hd, one_smul, sub_add_cancel]
    have hBM : B = M + t • vecMulVec e r := by
      have hf : ρ = π + t • r := by
        dsimp only [t, r]
        rw [← hscalar]
        exact hρformula
      dsimp only [B, M, A, Q]
      rw [hf, vecMulVec_add, vecMulVec_smul]
      abel
    have hBe : B *ᵥ e = e := by
      rw [hBM, add_mulVec, smul_mulVec, hMe, vecMulVec_mulVec]
      simp [hre]
    have hBcorr : B * (1 - t • vecMulVec e r) = M := by
      rw [mul_sub, mul_one, Matrix.mul_smul, mul_vecMulVec, hBe, hBM, add_sub_cancel_right]
    change B⁻¹ = (1 - t • vecMulVec e r) * W
    apply inv_eq_right_inv
    rw [← mul_assoc, hBcorr, hMW]

end WantedExt.Biology.GeneNetworkRankOneWanted
