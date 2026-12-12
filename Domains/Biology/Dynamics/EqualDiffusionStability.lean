/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Calculus.Jacobian
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
import Mathlib.Tactic.Linarith

/-!
# Equal diffusion rates exclude diffusion-driven instability

For a reaction term differentiable at a homogeneous equilibrium, with Hurwitz Jacobian and
constant diffusion rate `δ ≥ 0`, every Fourier mode with squared wavenumber `μ > 0` remains
Hurwitz. Equal diffusion shifts the spectrum left by `μ * δ`. This excludes zero determinant,
nonzero purely imaginary eigenvalues, and real or nonreal eigenvalues with positive real part.

Source: E. Villar-Sepúlveda and A. R. Champneys, *General conditions for Turing and wave
instabilities in reaction–diffusion systems*, J. Math. Biol. 86 (2023), 39, Section 4,
Theorem 3, doi:10.1007/s00285-023-01870-3.
-/

@[expose] public section

namespace Domains.Biology.EqualDiffusionStability

open Matrix

/-- **Equal diffusion rates exclude diffusion-driven instability** (Villar-Sepúlveda–Champneys
2023, Theorem 3). Let `f : ℝⁿ → ℝⁿ` be the reaction term of `∂ₜ u = D ∇² u + f(u)`,
differentiable at a homogeneous equilibrium `P` (`f(P) = 0`), and let `J` be the Jacobian matrix
of `f` at `P`. Suppose `P` is stable without diffusion: every complex eigenvalue of `J` has
negative real part (`J` is Hurwitz). Let `D = diag(D₁, …, Dₙ)` with `D₁ = ⋯ = Dₙ = δ ≥ 0`. Then
for every `μ > 0` (the squared wavenumber `|k|²` of a Fourier mode):

* every eigenvalue of `J - μ D` has negative real part (`J - μ D` is Hurwitz);
* there is no neutral mode: no Turing neutral mode (`det (J - μ D) ≠ 0`, i.e. `0` is not an
  eigenvalue) and no wave neutral mode (no eigenvalue `i ω` with real `ω ≠ 0`; since the
  spectrum of a real matrix is closed under conjugation this excludes the pair `± i ω`); in
  particular there is no crossing, which is a neutral mode;
* there is no growing mode: no real eigenvalue with positive real part (Turing instability) and
  no nonreal eigenvalue with positive real part (wave instability).

Eigenvalues are the complex spectrum of the complexified matrix, as in `Matrix.IsHurwitz`. The
source assumes smooth kinetics; only differentiability at `P` is assumed here.

Source: E. Villar-Sepúlveda and A. R. Champneys, *General conditions for Turing and wave
instabilities in reaction–diffusion systems*, J. Math. Biol. 86 (2023), 39, Section 4,
Theorem 3, doi:10.1007/s00285-023-01870-3. -/
public theorem isHurwitz_sub_smul_diagonal_of_forall_eq {n : ℕ}
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (P : Fin n → ℝ) (hf : DifferentiableAt ℝ f P)
    (hP : f P = 0) {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : MetaMathlibExt.jacobianMatrix f P = J) (hstab : J.IsHurwitz)
    (D : Fin n → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) (hD : ∀ i, D i = δ)
    (μ : ℝ) (hμ : 0 < μ) :
    (J - μ • diagonal D).IsHurwitz ∧
      (J - μ • diagonal D).det ≠ 0 ∧
      (∀ ω : ℝ, ω ≠ 0 →
        (ω : ℂ) * Complex.I ∉ spectrum ℂ ((J - μ • diagonal D).map (algebraMap ℝ ℂ))) ∧
      (∀ z ∈ spectrum ℂ ((J - μ • diagonal D).map (algebraMap ℝ ℂ)),
        z.im = 0 → ¬ 0 < z.re) ∧
      (∀ z ∈ spectrum ℂ ((J - μ • diagonal D).map (algebraMap ℝ ℂ)),
        z.im ≠ 0 → ¬ 0 < z.re)
    := by
  have _ := hf
  have _ := hP
  have _ := hJ
  have hdiag : diagonal D = δ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [smul_one_eq_diagonal]
    exact congrArg diagonal (funext hD)
  have hstable : (J - μ • diagonal D).IsHurwitz := by
    rw [hdiag, smul_smul]
    intro z hz
    rw [Matrix.map_sub _ (map_sub _), map_smul_one_algebraMap] at hz
    have hz' : z + ((μ * δ : ℝ) : ℂ) ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)) := by
      rw [spectrum.add_mem_iff]
      simpa only [sub_eq_add_neg, add_comm] using hz
    have hnegative := hstab _ hz'
    simp only [Complex.add_re, Complex.ofReal_re] at hnegative
    linarith [mul_nonneg hμ.le hδ]
  have hzero : (0 : ℂ) ∉ spectrum ℂ ((J - μ • diagonal D).map (algebraMap ℝ ℂ)) := by
    intro hz
    exact (lt_irrefl (0 : ℝ)) (hstable 0 hz)
  have hunit := spectrum.isUnit_of_zero_notMem ℂ hzero
  have hdet := ((isUnit_iff_isUnit_det _).mp hunit).ne_zero
  refine ⟨hstable, ?_, ?_, ?_, ?_⟩
  · intro hd
    apply hdet
    change ((algebraMap ℝ ℂ).mapMatrix (J - μ • diagonal D)).det = 0
    rw [← RingHom.map_det, hd, map_zero]
  · intro ω _ hω
    have hnegative := hstable _ hω
    simp at hnegative
  · intro z hz _
    exact not_lt_of_ge (hstable z hz).le
  · intro z hz _
    exact not_lt_of_ge (hstable z hz).le

end Domains.Biology.EqualDiffusionStability
