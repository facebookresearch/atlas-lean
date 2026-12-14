/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MoorePenrose
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Field.Basic

/-!
# Regularization limits for the Moore–Penrose inverse

The shifted Gram matrices are invertible at every positive parameter, even when the unshifted
Gram matrices are singular. The regularized inverses converge to the Moore–Penrose inverse.
-/

@[expose] public section

namespace Matrix

open Filter
open scoped Topology

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [DecidableEq m] in
private lemma isUnit_det_shifted_gram (A : Matrix m n ℝ) {ε : ℝ} (hε : 0 < ε) :
    IsUnit (Aᵀ * A + ε • 1).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.PosDef.isUnit
  rw [add_comm]
  exact (Matrix.PosDef.one.smul hε).add_posSemidef
    (by simpa using Matrix.posSemidef_conjTranspose_mul_self A)

/-- **Regularization limits for the Moore–Penrose inverse.** Let $A$ be a finite real matrix,
not necessarily of full rank. As $\varepsilon$ tends to zero through positive real values,
both $(A^{\mathsf T}A+\varepsilon I)^{-1}A^{\mathsf T}$ and
$A^{\mathsf T}(AA^{\mathsf T}+\varepsilon I)^{-1}$ converge to the Moore–Penrose inverse
$A^+$. Each identity matrix has the size of the Gram matrix to which it is added.

Source: J. C. A. Barata and M. S. Hussein, *The Moore–Penrose Pseudoinverse: A Tutorial Review of
the Theory*, Brazilian Journal of Physics 42 (2012), 146–165,
[DOI](https://doi.org/10.1007/s13538-011-0052-z), read in arXiv:1110.6882v1,
[Theorem 4.3, (31)–(32), p. 9](https://arxiv.org/pdf/1110.6882v1#page=9). They give both limits
for complex matrices with the adjoint. Here the real case with positive regularization parameters
and arbitrary finite row and column labels, including empty index sets, is proved directly.
See also S. Treil, *Linear Algebra Done Wrong* (2017), Chapter 6, §4. -/
theorem tendsto_regularized_gram_inverses_moorePenrose (A : Matrix m n ℝ) :
    Tendsto (fun ε : ℝ ↦ (Aᵀ * A + ε • 1)⁻¹ * Aᵀ) (𝓝[>] 0) (𝓝 A.moorePenrose) ∧
    Tendsto (fun ε : ℝ ↦ Aᵀ * (A * Aᵀ + ε • 1)⁻¹) (𝓝[>] 0) (𝓝 A.moorePenrose) := by
  let B := A.moorePenrose
  obtain ⟨hABA, hBAB, hAB, hBA⟩ := A.isMoorePenroseInverse_moorePenrose
  change A * B * A = A at hABA
  change B * A * B = B at hBAB
  change (A * B)ᵀ = A * B at hAB
  change (B * A)ᵀ = B * A at hBA
  have hG : Aᵀ * A * B = Aᵀ := by
    calc
      _ = Aᵀ * (A * B)ᵀ := by rw [hAB, Matrix.mul_assoc]
      _ = (A * B * A)ᵀ := (transpose_mul _ _).symm
      _ = Aᵀ := by rw [hABA]
  have hB : Aᵀ * (Bᵀ * B) = B := by rw [← Matrix.mul_assoc, ← transpose_mul, hBA, hBAB]
  -- Unlike the Gram matrix, K is invertible at zero; it gives a continuous formula for the limit.
  let K (ε : ℝ) : Matrix m m ℝ := 1 + ε • (Bᵀ * B)
  have hK : Continuous K := by dsimp [K]; fun_prop
  have hi : ContinuousAt (fun ε ↦ (K ε)⁻¹) 0 := by
    apply (continuousAt_matrix_inv _ _).comp hK.continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (by simp [K])
  have hlim : Tendsto (fun ε ↦ B * (K ε)⁻¹) (𝓝[>] 0) (𝓝 B) := by
    have hmul : Continuous (fun Y : Matrix m m ℝ ↦ B * Y) :=
      continuous_const.matrix_mul continuous_id
    have hcont := hmul.continuousAt.comp hi
    simpa [K, Function.comp_def] using (hcont.continuousWithinAt (s := Set.Ioi 0)).tendsto
  have left : Tendsto (fun ε : ℝ ↦ (Aᵀ * A + ε • 1)⁻¹ * Aᵀ) (𝓝[>] 0) (𝓝 B) := by
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hpos : 0 < ε := hε
    have hk : IsUnit (K ε).det := (Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.PosDef.one.add_posSemidef ((Matrix.posSemidef_conjTranspose_mul_self B).smul
        hpos.le)).isUnit
    have hid : (Aᵀ * A + ε • 1) * B = Aᵀ * K ε := by
      simp [K, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hG, hB]
    calc
      _ = ((Aᵀ * A + ε • 1)⁻¹ * ((Aᵀ * A + ε • 1) * B)) * (K ε)⁻¹ := by
        rw [Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_det_shifted_gram A hpos)]
      _ = _ := by rw [hid, ← Matrix.mul_assoc _ Aᵀ, Matrix.mul_nonsing_inv_cancel_right _ _ hk]
  refine ⟨left, left.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hpos : 0 < ε := hε
  let G := Aᵀ * A + ε • 1
  let H := A * Aᵀ + ε • 1
  have hH : IsUnit H.det := by simpa [H] using isUnit_det_shifted_gram Aᵀ hpos
  have heq : G * Aᵀ = Aᵀ * H := by
    simp [G, H, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  change G⁻¹ * Aᵀ = Aᵀ * H⁻¹
  calc
    _ = G⁻¹ * (Aᵀ * H * H⁻¹) := by rw [Matrix.mul_nonsing_inv_cancel_right _ _ hH]
    _ = _ := by rw [← heq, ← Matrix.mul_assoc G⁻¹,
      Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_det_shifted_gram A hpos)]

end Matrix
