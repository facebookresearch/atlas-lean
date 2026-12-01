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

For finite binary directed coupling with common natural frequency, positive gain and fixed
nonnegative edge-specific lags, the real history derivative at a common affine slope extends
complex linearly. The complex linear delay equation admits a nonzero exponential amplitude at
`z` exactly when the characteristic determinant vanishes. Along a common affine solution with
matching initial history this is its variational equation. Self-inputs contribute their own
delayed exponential on the diagonal. In the physical specialization with `N ≥ 2` and no loops,
the diagonal simplifies to Eq. (17) and the all-ones vector gives a neutral mode. This does not
establish its simplicity or nonlinear stability.

Source: S. H. Park and J. Lefebvre, *Synchronization and resilience in the Kuramoto white
matter network model with adaptive state-dependent delays* (2020), Eqs. (16)–(17),
https://doi.org/10.1186/s13408-020-00091-y. No adaptive-delay dynamics are modeled.
-/

@[expose] public section

namespace Domains.Biology.Neuroscience.DelayedKuramoto.Network

open MathlibExt.Analysis.ODE.DelayInstability Matrix

variable {N : ℕ} (G : Network N)

/-- For finite directed binary coupling with common real natural frequency `ω₀`, positive gain
`g` and fixed nonnegative edge lags `τᵢⱼ`, the complex-linear map at any affine slope `Ω`,
applied to an embedded real history, is the complex embedding of its real derivative on that
history. -/
theorem linearField_ofReal (Ω : ℝ) (ψ : G.History ℝ) (i : Fin N) :
    G.linearField ℂ Ω (⟨fun s j => (ψ s j : ℂ), by fun_prop⟩ : G.History ℂ) i =
      (G.linearField ℝ Ω ψ i : ℂ) := by
  simp [linearField, edgeDiff, Complex.real_smul]

/-- For finite directed binary coupling with common real natural frequency `ω₀`, positive gain
`g` and fixed nonnegative edge lags `τᵢⱼ`, set `cᵢⱼ = (g/N) cos(Ω τᵢⱼ)` on active incoming
edges and zero otherwise. At common slope `Ω` and exponent `z`, `Mᵢᵢ = z + ∑ⱼ cᵢⱼ − cᵢᵢ
exp(−τᵢᵢ z)`. For `j ≠ i`, `Mᵢⱼ = −cᵢⱼ exp(−τᵢⱼ z)`. Without a self-edge at `i` the last term
on its diagonal vanishes, giving the printed Eq. (17). -/
noncomputable def characteristicMatrix (Ω : ℝ) (z : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  diagonal (fun i => z + ∑ j ∈ G.incoming i,
    ((G.gain / N * Real.cos (Ω * G.lag i j) : ℝ) : ℂ)) -
  Matrix.of fun i j => if j ∈ G.incoming i then
    ((G.gain / N * Real.cos (Ω * G.lag i j) : ℝ) : ℂ) * Complex.exp (-(G.lag i j : ℝ) * z)
    else 0

/-- For finite directed binary coupling with common real natural frequency `ω₀`, positive gain
`g` and fixed nonnegative edge lags `τᵢⱼ`, suppose row `i` has no self-input. At common slope
`Ω` and exponent `z`, its diagonal entry is `z + (g/N) ∑_{j ∈ incoming i} cos(Ω τᵢⱼ)`. Other
rows need not be loopless. -/
theorem characteristicMatrix_diag (Ω : ℝ) (z : ℂ) (i : Fin N) (hi : i ∉ G.incoming i) :
    G.characteristicMatrix Ω z i i = z + ∑ j ∈ G.incoming i,
      ((G.gain / N * Real.cos (Ω * G.lag i j) : ℝ) : ℂ) := by
  simp [characteristicMatrix, hi]

/-- For finite directed binary coupling with common real natural frequency `ω₀`, positive gain
`g` and fixed nonnegative edge lags `τᵢⱼ`, for `i ≠ j` the entry at slope `Ω` and exponent
`z` is `−(g/N) cos(Ω τᵢⱼ) exp(−τᵢⱼ z)` if `j` is an incoming neighbor of `i`, and zero
otherwise. Self-edges elsewhere do not change this formula. -/
theorem characteristicMatrix_offDiag (Ω : ℝ) (z : ℂ) {i j : Fin N} (h : i ≠ j) :
    G.characteristicMatrix Ω z i j = if j ∈ G.incoming i then
      -(((G.gain / N * Real.cos (Ω * G.lag i j) : ℝ) : ℂ) *
        Complex.exp (-(G.lag i j : ℝ) * z)) else 0 := by
  by_cases he : j ∈ G.incoming i <;> simp [characteristicMatrix, h, he]

/-- For finite directed binary coupling with common real natural frequency `ω₀`, positive gain
`g` and fixed nonnegative edge lags `τᵢⱼ`, at any common affine slope `Ω`, multiplying a
complex amplitude `v` by the matrix at `z` gives `z v` minus the complexified history
derivative on the segment `s ↦ exp(sz)v`. This includes any delayed self-input. -/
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

/-- For finite directed binary coupling with common real natural frequency `ω₀`, positive gain
`g` and fixed nonnegative edge lags `τᵢⱼ`, the path `t ↦ exp(tz)v` solves the complex linear
delay equation at common affine slope `Ω` exactly when the characteristic matrix at `z` kills
`v`. No self-edge exclusion is needed. -/
theorem isSolution_exp_iff_mulVec (Ω : ℝ) (z : ℂ) (v : Fin N → ℂ) :
    IsSolution G.radius (G.linearField ℂ Ω) (expSolution z v) ↔
      G.characteristicMatrix Ω z *ᵥ v = 0 := by
  rw [isSolution_expSolution_iff, G.characteristicMatrix_mulVec, sub_eq_zero, eq_comm]

/-- For finite directed binary coupling with common real natural frequency `ω₀`, positive gain
`g` and fixed nonnegative edge lags `τᵢⱼ`, the linear equation at common affine slope `Ω` has
an exponential solution with exponent `z` and nonzero amplitude exactly when `det M(z) = 0`.
Along an affine solution with matching initial history this linear equation is its
variational equation. No simplicity, attraction or stability is asserted. -/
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

/-- For finite directed binary coupling with common real natural frequency `ω₀`, positive gain
`g` and fixed nonnegative edge lags `τᵢⱼ`, the matrix at exponent zero kills the all-ones
vector at every common affine slope. A self-edge contributes equal and opposite terms on this
vector. When there is at least one oscillator, this vector is nonzero. -/
theorem characteristicMatrix_zero_one (Ω : ℝ) :
    G.characteristicMatrix Ω 0 *ᵥ (1 : Fin N → ℂ) = 0 := by
  rw [G.characteristicMatrix_mulVec]
  ext i
  simp [linearField, edgeDiff, lagPoint]

end Domains.Biology.Neuroscience.DelayedKuramoto.Network
