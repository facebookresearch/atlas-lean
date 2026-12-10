/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.SpectralRadiusBounds
import MathlibExt.LinearAlgebra.Matrix.SpectralRadiusMulComm

/-!
# Bounding the spectral radius using a positive vector

Scaling the coordinates by the entries of the test vector reduces its upper bound to a
row-sum bound without changing the spectrum.
-/

@[expose] public section

open scoped NNReal ENNReal

namespace Matrix

/-- **Spectral radius bound from a positive vector.** Let $K$ be a nonnegative real square
matrix of positive order and $v$ a vector whose entries are strictly positive. If $\beta\ge0$
and $Kv\le\beta v$ entrywise, the spectral radius of the complexification of $K$ is at most
$\beta$. The matrix need not be irreducible.

Source: S. Friedland, *The Collatz–Wielandt quotient for pairs of nonnegative operators*,
Applications of Mathematics 65 (2020), 557–597, equation (2), p. 558
(https://dml.cz/manakin/bitstream/handle/10338.dmlcz/148366/AplMat_65-2020-5_3.pdf), for
$\rho(K)=\inf_{x>0}\max_i (Kx)_i/x_i$. The upper bound in terms of $Kv\le\beta v$ is the
single-vector consequence derived here. -/
theorem spectralRadius_le_of_mulVec_le_smul {ι : Type*} [Fintype ι] [Nonempty ι]
    {K : Matrix ι ι ℝ} (hK : ∀ i j, 0 ≤ K i j) {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    {β : ℝ≥0} (h : K *ᵥ v ≤ (β : ℝ) • v) : spectralRadius ℂ (K.map (algebraMap ℝ ℂ)) ≤ β := by
  classical
  let D := diagonal v
  let E := diagonal fun i ↦ (v i)⁻¹
  let B := E * K * D
  have hDE : D * E = 1 := by simp [D, E, diagonal_mul_diagonal, (hv _).ne']
  have hρ : spectralRadius ℂ (K.map (algebraMap ℝ ℂ)) =
      spectralRadius ℂ (B.map (algebraMap ℝ ℂ)) := by
    have hprod : D * (E * K) = K := by rw [← Matrix.mul_assoc, hDE, Matrix.one_mul]
    calc
      _ = spectralRadius ℂ ((D * (E * K)).map (algebraMap ℝ ℂ)) := by rw [hprod]
      _ = _ := by simpa only [B, Matrix.map_mul] using
          spectralRadius_mul_comm (D.map (algebraMap ℝ ℂ)) ((E * K).map (algebraMap ℝ ℂ))
  have hentry (i j : ι) : B i j = (v i)⁻¹ * (K i j * v j) := by
    simp [B, D, E, mul_assoc]
  rw [hρ]
  have hnonneg (i j : ι) : 0 ≤ B i j := by
    rw [hentry]
    exact mul_nonneg (inv_nonneg.mpr (hv i).le) (mul_nonneg (hK i j) (hv j).le)
  refine (spectralRadius_le_ofReal_sup'_rowSum hnonneg).trans ?_
  refine (ENNReal.ofReal_le_ofReal ?_).trans_eq ENNReal.ofReal_coe_nnreal
  apply Finset.sup'_le
  intro i _
  simp_rw [hentry, ← Finset.mul_sum]
  change (v i)⁻¹ * (K *ᵥ v) i ≤ (β : ℝ)
  rw [← div_eq_inv_mul]
  exact (div_le_iff₀ (hv i)).mpr (h i)

end Matrix
