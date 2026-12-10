/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.WignerMatrixReal
public import Mathlib.Probability.Independence.Basic
public import WantedExt.Probability.BenArousGuionnetWanted
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Fin.Rev

/-!
# Joint eigenvalue density of the GOE and GUE (wanted)

The Gaussian ensembles are normalized so that their limiting spectra fill `[-2, 2]`.
The ordered eigenvalue density is supported on the strict Weyl chamber. Its normalizer
is the Gaussian Selberg integral divided by `N! `.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open MathlibExt.Probability.WignerMatrixMomentsWanted
open MathlibExt.Probability.BenArousGuionnetWanted

namespace MathlibExt.Probability.GaussianEigenvalueDensityWanted

/-- The eigenvalues in increasing order, with multiplicities, obtained by reversing
Mathlib's decreasing enumeration. -/
noncomputable def increasingEigenvalues {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (i : Fin N) : ℝ :=
  hH.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm i.rev)

/-- Reversing the decreasing enumeration gives an increasing enumeration. -/
lemma increasingEigenvalues_monotone {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) : Monotone (increasingEigenvalues hH) := by
  intro i j hij
  apply hH.eigenvalues₀_antitone
  simpa using (Fin.rev_le_rev.mpr hij)

/-- The strict Weyl chamber `λ₀ < ⋯ < λₙ₋₁`. -/
def strictWeylChamber (N : ℕ) : Set (Fin N → ℝ) := {x | StrictMono x}

/-- The Gamma-product expression used as the normalizer in
`joint_eigenvalue_density_gaussian`: the rescaled Gaussian Selberg product, including the
scaling from `exp(-∑ xᵢ² / 2)` to `exp(-(β N / 4) ∑ xᵢ²)` and the factor `1 / N! `.
Under that theorem's hypotheses (`N ≥ 1`, `β ∈ {1, 2}`) this equals the chamber integral
of `betaEnsembleWeight` and is positive; for other parameters it is just this real-valued
formula. -/
noncomputable def gaussianEigenvalueNormalizer (β : ℝ) (N : ℕ) : ℝ :=
  (2 * Real.pi) ^ ((N : ℝ) / 2) *
    (2 / (β * N)) ^ ((N : ℝ) / 2 + β * N * ((N : ℝ) - 1) / 4) *
    (∏ j : Fin N, Real.Gamma (1 + ((j : ℕ) + 1 : ℝ) * β / 2) /
      Real.Gamma (1 + β / 2)) / (N.factorial : ℝ)

/-- Let `Z` be `gaussianEigenvalueNormalizer β N`. Off the strict Weyl chamber the function is zero.
On the chamber it is `betaEnsembleWeight β N` times the reciprocal of `max(Z, 0)` in the extended
nonnegative reals, where the reciprocal of zero is infinity and zero times infinity is zero. Under
the hypotheses of `joint_eigenvalue_density_gaussian` (`N ≥ 1`, `β ∈ {1, 2}`) this is the normalized
ordered eigenvalue density; for other parameters it is just this chamber-supported function. -/
noncomputable def gaussianEigenvalueDensity (β : ℝ) (N : ℕ) (x : Fin N → ℝ) : ℝ≥0∞ :=
  (strictWeylChamber N).indicator
    (fun y => (ENNReal.ofReal (gaussianEigenvalueNormalizer β N))⁻¹ *
      betaEnsembleWeight β N y) x

/-- The real coordinates of a Hermitian matrix: diagonal entries, together with both
real and imaginary parts of strict upper-triangular entries. -/
def gueCoordinate {Ω : Type*} {N : ℕ} (H : Ω → Matrix (Fin N) (Fin N) ℂ) :
    (Fin N ⊕ ({p : Fin N × Fin N // p.1 < p.2} × Bool)) → Ω → ℝ
  | .inl i, ω => (H ω i i).re
  | .inr (p, b), ω => if b then (H ω p.1.1 p.1.2).im else (H ω p.1.1 p.1.2).re

/-- **Joint eigenvalue density of the normalized GOE and GUE.** For `N ≥ 1`, the spectrum
is almost surely simple and the increasingly ordered eigenvalues have the
Vandermonde–Gaussian density on the strict Weyl chamber, zero elsewhere. The chamber
normalizer is positive and is explicitly evaluated by the Gaussian Selberg integral.

The GOE branch uses the unscaled Wigner array: diagonal variance `2`, off-diagonal
variance `1`, followed by division by `√N`. The GUE branch uses normalized entries:
diagonal variance `1/N` and variance `1/(2N)` for each off-diagonal real coordinate.
Its single independence hypothesis includes the diagonal, real, and imaginary families
jointly. `HasLaw` includes almost-everywhere measurability of each coordinate.

The last equality relates the ordered law to the existing full-space `betaEnsemble`
by restriction to the chamber and multiplication by `N! `.

Sources: G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random
Matrices*, Cambridge University Press (2010), §2.5, Theorem 2.5.2,
https://doi.org/10.1017/CBO9780511801334; T. Tao, *Topics in Random Matrix Theory*,
AMS (2012), §2.6, https://doi.org/10.1090/gsm/132.
-/
theorem_wanted joint_eigenvalue_density_gaussian {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {N : ℕ} (hN : 0 < N)
    (β : ℝ) (hβ : β = 1 ∨ β = 2) (H : Ω → Matrix (Fin N) (Fin N) ℂ)
    (hH : ∀ ω, (H ω).IsHermitian)
    (hensemble :
      (β = 1 ∧ ∃ Z : ℕ → ℕ → Ω → ℝ,
        (∀ ω i j, H ω i j = (wignerMatrixReal Z N ω i j : ℂ)) ∧
        iIndepFun (fun p : {p : Fin N × Fin N // p.1 ≤ p.2} =>
          Z p.1.1 p.1.2) P ∧
        (∀ p : {p : Fin N × Fin N // p.1 ≤ p.2},
          HasLaw (Z p.1.1 p.1.2)
            (gaussianReal 0 (if p.1.1 = p.1.2 then 2 else 1)) P)) ∨
      (β = 2 ∧ iIndepFun (gueCoordinate H) P ∧
        ∀ q, HasLaw (gueCoordinate H q)
          (gaussianReal 0 (match q with
            | .inl _ => 1 / (N : ℝ≥0)
            | .inr _ => 1 / (2 * (N : ℝ≥0)))) P)) :
    let eigs := fun ω => increasingEigenvalues (hH ω)
    (∀ᵐ ω ∂P, Function.Injective (eigs ω)) ∧
    (∀ᵐ ω ∂P, eigs ω ∈ strictWeylChamber N) ∧
    HasLaw eigs (volume.withDensity (gaussianEigenvalueDensity β N)) P ∧
    (∀ x ∈ strictWeylChamber N, gaussianEigenvalueDensity β N x =
      ENNReal.ofReal (((∏ i, ∏ j ∈ Finset.univ.filter (fun j => i < j),
        (x j - x i) ^ β) * Real.exp (-(β * N / 4) * ∑ i, x i ^ 2)) /
          gaussianEigenvalueNormalizer β N)) ∧
    (∀ x ∉ strictWeylChamber N, gaussianEigenvalueDensity β N x = 0) ∧
    0 < gaussianEigenvalueNormalizer β N ∧
    (∫⁻ x in strictWeylChamber N, betaEnsembleWeight β N x) =
      ENNReal.ofReal (gaussianEigenvalueNormalizer β N) ∧
    P.map eigs = (N.factorial : ℝ≥0∞) •
      (betaEnsemble β (by rcases hβ with h | h <;> simp [h]) N).restrict
        (strictWeylChamber N)

end MathlibExt.Probability.GaussianEigenvalueDensityWanted
