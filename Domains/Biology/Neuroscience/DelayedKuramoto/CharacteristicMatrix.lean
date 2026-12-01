/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.DelayedKuramoto.Field
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-!
# Characteristic matrix of the fixed-delay Kuramoto phase equation

Consider `N ≥ 2` oscillators with common natural angular frequency, positive gain, a loopless
directed binary graph and fixed nonnegative edge-specific delays. Along a common affine solution
with matching history, the real history derivative extends complex linearly. Its linear delay
equation has a nonzero exponential mode at `z` exactly when the characteristic matrix at `z`
has zero determinant. The constant phase vector lies in the kernel at zero; neither simplicity
of the neutral mode nor a nonlinear stability criterion follows.

Source: S. H. Park and J. Lefebvre, *Synchronization and resilience in the Kuramoto white
matter network model with adaptive state-dependent delays* (2020), Eqs. (16)–(17),
https://doi.org/10.1186/s13408-020-00091-y. No adaptive-delay dynamics are modeled.
-/

@[expose] public section

namespace Domains.Biology.Neuroscience.DelayedKuramoto.Network

open MathlibExt.Analysis.ODE.DelayInstability Matrix

variable {N : ℕ} (G : Network N)

/-- Assume `N ≥ 2` oscillators with common real natural frequency, positive gain, loopless
directed binary coupling and fixed nonnegative edge-specific lags. On an embedded real
history, the complex-linear operator at any common affine slope agrees with the real
derivative. -/
theorem linearField_ofReal (Ω : ℝ) (ψ : G.History ℝ) (i : Fin N) :
    G.linearField ℂ Ω (⟨fun s j => (ψ s j : ℂ), by fun_prop⟩ : G.History ℂ) i =
      (G.linearField ℝ Ω ψ i : ℂ) := by
  simp [linearField, edgeDiff, Complex.real_smul]

/-- The complex characteristic matrix for `N ≥ 2` oscillators with common natural frequency,
positive gain, loopless directed binary coupling and fixed nonnegative delays, at common
slope `Ω` and spectral parameter `z`. Each incoming column uses its own delayed exponential. -/
noncomputable def characteristicMatrix (Ω : ℝ) (z : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  diagonal (fun i => z + ∑ j ∈ G.incoming i,
    ((G.gain / N * Real.cos (Ω * G.lag i j) : ℝ) : ℂ)) -
  Matrix.of fun i j => if j ∈ G.incoming i then
    ((G.gain / N * Real.cos (Ω * G.lag i j) : ℝ) : ℂ) * Complex.exp (-(G.lag i j : ℝ) * z)
    else 0

/-- Assume `N ≥ 2` oscillators with common real natural frequency, positive gain, loopless
directed binary coupling and fixed nonnegative edge-specific lags. The diagonal entry at slope
`Ω` and exponent `z` is `z` plus the total incoming cosine coefficient; there is no delayed
self-term. -/
theorem characteristicMatrix_diag (Ω : ℝ) (z : ℂ) (i : Fin N) :
    G.characteristicMatrix Ω z i i = z + ∑ j ∈ G.incoming i,
      ((G.gain / N * Real.cos (Ω * G.lag i j) : ℝ) : ℂ) := by
  simp [characteristicMatrix, G.no_self]

/-- Assume `N ≥ 2` oscillators with common real natural frequency, positive gain, loopless
directed binary coupling and fixed nonnegative edge-specific lags. At common slope `Ω` and
exponent `z`, an off-diagonal incoming edge contributes its negative cosine coefficient times
its own delayed exponential; an absent edge contributes zero. -/
theorem characteristicMatrix_offDiag (Ω : ℝ) (z : ℂ) {i j : Fin N} (h : i ≠ j) :
    G.characteristicMatrix Ω z i j = if j ∈ G.incoming i then
      -(((G.gain / N * Real.cos (Ω * G.lag i j) : ℝ) : ℂ) *
        Complex.exp (-(G.lag i j : ℝ) * z)) else 0 := by
  by_cases he : j ∈ G.incoming i <;> simp [characteristicMatrix, h, he]

/-- Assume `N ≥ 2` oscillators with common real natural frequency, positive gain, loopless
directed binary coupling and fixed nonnegative edge-specific lags. At any common affine slope,
applying the characteristic matrix to a complex amplitude gives exactly the residual of its
exponential path in the complexified linear equation. -/
theorem characteristicMatrix_mulVec (Ω : ℝ) (z : ℂ) (v : Fin N → ℂ) :
    G.characteristicMatrix Ω z *ᵥ v = z • v - G.linearField ℂ Ω (expSegment G.radius z v) := by
  rw [characteristicMatrix, Matrix.sub_mulVec]
  funext i
  simp only [Pi.sub_apply, Matrix.mulVec_diagonal]
  simp only [Matrix.mulVec, dotProduct, of_apply, ite_mul, zero_mul, Finset.sum_ite_mem,
    Finset.univ_inter, linearField, ContinuousLinearMap.pi_apply, smul_apply, sum_apply,
    edgeDiff, sub_apply, ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply,
    ContinuousLinearMap.proj_apply, lagPoint, expSegment_apply, Complex.ofReal_zero,
    Complex.exp_zero, one_smul, Complex.ofReal_neg, Pi.smul_apply, Complex.real_smul,
    smul_eq_mul, Complex.ofReal_mul, add_mul, Finset.sum_mul, Finset.mul_sum]
  rw [add_sub_assoc, ← Finset.sum_sub_distrib]
  conv_rhs => rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- For a finite loopless directed binary network of `N ≥ 2` oscillators with common natural
frequency, positive gain and fixed nonnegative lags, an exponential path solves the complex
linear delay equation at common affine slope `Ω` iff its amplitude is in the matrix kernel. -/
theorem isSolution_exp_iff_mulVec (Ω : ℝ) (z : ℂ) (v : Fin N → ℂ) :
    IsSolution G.radius (G.linearField ℂ Ω) (expSolution z v) ↔
      G.characteristicMatrix Ω z *ᵥ v = 0 := by
  rw [isSolution_expSolution_iff, G.characteristicMatrix_mulVec, sub_eq_zero, eq_comm]

/-- For `N ≥ 2` oscillators with common natural frequency, positive gain, directed binary
coupling without loops and fixed nonnegative edge lags, the linear equation from the derivative
at common affine slope `Ω` admits an exponential solution of exponent `z` and nonzero amplitude
exactly when its characteristic determinant vanishes. Along a synchronized solution this is its
variational equation; no attraction, stability or simplicity is asserted. -/
theorem exists_expSolution_iff_det (Ω : ℝ) (z : ℂ) :
    (∃ v : Fin N → ℂ, v ≠ 0 ∧ IsSolution G.radius (G.linearField ℂ Ω) (expSolution z v)) ↔
      (G.characteristicMatrix Ω z).det = 0 := by
  let M := G.characteristicMatrix Ω z
  have hinj : Function.Injective M.mulVec ↔ M.det ≠ 0 :=
    Matrix.mulVec_injective_iff_isUnit.trans ((Matrix.isUnit_iff_isUnit_det M).trans
      isUnit_iff_ne_zero)
  have hk : (∀ v, M *ᵥ v = 0 → v = 0) ↔ Function.Injective M.mulVec :=
    Matrix.ker_mulVecLin_eq_bot_iff.symm.trans LinearMap.ker_eq_bot
  simp_rw [G.isSolution_exp_iff_mulVec]
  change (∃ v, v ≠ 0 ∧ M *ᵥ v = 0) ↔ M.det = 0
  constructor
  · rintro ⟨v, hv, hz⟩
    by_contra hd
    exact hv ((hk.trans hinj).mpr hd v hz)
  · intro hd
    by_contra! h
    apply ((hk.trans hinj).mp ?_) hd
    intro v hz
    by_contra hv
    exact h v hv hz

/-- Assume `N ≥ 2` oscillators with common real natural frequency, positive gain, loopless
directed binary coupling and fixed nonnegative edge-specific lags. The zero-exponent matrix
kills the all-ones vector at every common affine slope, independently of connectivity. -/
theorem characteristicMatrix_zero_one (Ω : ℝ) :
    G.characteristicMatrix Ω 0 *ᵥ (1 : Fin N → ℂ) = 0 := by
  rw [G.characteristicMatrix_mulVec]
  ext i
  simp [linearField, edgeDiff, lagPoint]

end Domains.Biology.Neuroscience.DelayedKuramoto.Network
