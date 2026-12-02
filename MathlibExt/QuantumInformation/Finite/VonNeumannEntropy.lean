/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import MathlibExt.QuantumInformation.Finite.State

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.PosDef

/-!
# Finite-dimensional von Neumann entropy

The entropy of a density matrix in nats is the real trace of the continuous
functional calculus of `Real.negMulLog` on its underlying matrix. The spectral
formula uses unitary diagonalization. Scalar logarithm inequalities on the
eigenvalues give the log-dimension bound and the bound on the deficit from it
in terms of purity. Continuity along Hermitian matrix families follows from
continuity of the functional calculus and the trace.

Promoted from this repository's FormalizedPapers formalization of Bennett,
Devetak, Shor and Smolin, *Inequalities and Separations among Assisted Capacities
of Quantum Channels* (arXiv:quant-ph/0406086). That formalization uses bits.
-/

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace QuantumInformation.Finite

/-- Von Neumann entropy in nats, defined as the real trace of the functional calculus
of `x ↦ -x * log x`. Zero eigenvalues contribute zero. On non-Hermitian matrices,
Mathlib's real functional calculus returns zero. -/
@[expose] public noncomputable def vonNeumannEntropy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : ℝ :=
  (cfc Real.negMulLog A).trace.re

/-- The entropy of a Hermitian matrix is the sum of `-λ * log λ` over its eigenvalues. -/
public theorem vonNeumannEntropy_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    vonNeumannEntropy A = ∑ i, Real.negMulLog (hA.eigenvalues i) := by
  unfold vonNeumannEntropy
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
  simp only [Function.comp_apply, Complex.re_sum]
  rfl

/-- The spectral formula in bits, obtained by dividing the entropy in nats by `log 2`. -/
public theorem vonNeumannEntropy_div_log_two_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    vonNeumannEntropy A / Real.log 2 = (∑ i, Real.negMulLog (hA.eigenvalues i)) / Real.log 2 := by
  rw [vonNeumannEntropy_eq_sum hA]

private theorem sum_eigenvalues_densityMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : DensityMatrix ι) :
    ∑ i, ρ.posSemidef.isHermitian.eigenvalues i = 1 := by
  have h := congrArg Complex.re ρ.posSemidef.isHermitian.trace_eq_sum_eigenvalues
  have hcast (x : ℝ) : (RCLike.ofReal x : ℂ).re = x := rfl
  simpa only [ρ.trace_one, Complex.one_re, Complex.re_sum, hcast] using h.symm

private theorem card_pos_of_sum_eq_one {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (hs : ∑ i, p i = 1) :
    0 < Fintype.card ι := by
  by_contra! h
  have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
  simp at hs

private theorem sum_negMulLog_le_log_card {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) :
    ∑ i, Real.negMulLog (p i) ≤ Real.log (Fintype.card ι) := by
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (card_pos_of_sum_eq_one p hs)
  have hterm (i : ι) :
      Real.negMulLog (p i) - p i * Real.log (Fintype.card ι) ≤
        (Fintype.card ι : ℝ)⁻¹ - p i := by
    have h := Real.negMulLog_le_one_sub_self (mul_nonneg hd.le (hp i))
    rw [Real.negMulLog_mul] at h
    unfold Real.negMulLog at h ⊢
    apply (mul_le_mul_iff_right₀ hd).mp
    have hcancel : (Fintype.card ι : ℝ)⁻¹ * Fintype.card ι = 1 :=
      inv_mul_cancel₀ hd.ne'
    nlinarith
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hterm i)
  simpa only [Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hd.ne',
    sub_self, sub_nonpos] using hsum

/-- The entropy of a density matrix in nats is at most the natural logarithm of its dimension. -/
public theorem vonNeumannEntropy_le_log_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : DensityMatrix ι) :
    vonNeumannEntropy ρ.mat ≤ Real.log (Fintype.card ι) := by
  rw [vonNeumannEntropy_eq_sum ρ.posSemidef.isHermitian]
  exact sum_negMulLog_le_log_card _ ρ.posSemidef.eigenvalues_nonneg
    (sum_eigenvalues_densityMatrix ρ)

private theorem log_card_sub_sum_negMulLog_le {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) :
    Real.log (Fintype.card ι) - ∑ i, Real.negMulLog (p i) ≤
      Fintype.card ι * (∑ i, p i ^ 2) - 1 := by
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (card_pos_of_sum_eq_one p hs)
  have hterm (i : ι) :
      p i * Real.log (Fintype.card ι) - Real.negMulLog (p i) ≤
        Fintype.card ι * p i ^ 2 - p i := by
    rcases eq_or_lt_of_le (hp i) with hi | hi
    · simp [← hi, Real.negMulLog]
    · have h := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (mul_pos hd hi)) (hp i)
      rw [Real.log_mul hd.ne' hi.ne'] at h
      unfold Real.negMulLog
      nlinarith
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hterm i)
  simpa only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hs, one_mul]
    using hsum

private theorem trace_sq_re_eq_sum_sq_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (A * A).trace.re = ∑ i, hA.eigenvalues i ^ 2 := by
  conv_lhs => arg 1; arg 1; rw [hA.spectral_theorem]
  rw [← _root_.map_mul]
  simp only [Matrix.diagonal_mul_diagonal, Function.comp_apply, Unitary.conjStarAlgAut_apply]
  rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal,
    Complex.re_sum]
  congr 1
  funext i
  change ((hA.eigenvalues i : ℂ) * (hA.eigenvalues i : ℂ)).re = _
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, pow_two]

/-- For a density matrix of dimension `d`, the deficit from `log d` in nats is at
most `d * tr(ρ²) - 1`. -/
public theorem log_card_sub_vonNeumannEntropy_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : DensityMatrix ι) :
    Real.log (Fintype.card ι) - vonNeumannEntropy ρ.mat ≤
      Fintype.card ι * (ρ.mat * ρ.mat).trace.re - 1 := by
  rw [vonNeumannEntropy_eq_sum ρ.posSemidef.isHermitian,
    trace_sq_re_eq_sum_sq_eigenvalues ρ.posSemidef.isHermitian]
  exact log_card_sub_sum_negMulLog_le _ ρ.posSemidef.eigenvalues_nonneg
    (sum_eigenvalues_densityMatrix ρ)

/-- Entropy in nats is continuous along every continuous family of Hermitian matrices. -/
public theorem continuous_vonNeumannEntropy {ι X : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace X]
    {A : X → Matrix ι ι ℂ} (hA : Continuous A) (hHermitian : ∀ x, (A x).IsHermitian) :
    Continuous (fun x ↦ vonNeumannEntropy (A x)) := by
  have hc : Continuous (fun x ↦ cfc Real.negMulLog (A x)) :=
    Continuous.cfc_of_mem_nhdsSet (s := Set.univ) Real.negMulLog
      Filter.univ_mem hA hHermitian Real.continuous_negMulLog.continuousOn
  unfold vonNeumannEntropy
  apply Complex.continuous_re.comp
  exact continuous_finsetSum _ (fun i _ ↦ hc.matrix_elem i i)

end QuantumInformation.Finite
