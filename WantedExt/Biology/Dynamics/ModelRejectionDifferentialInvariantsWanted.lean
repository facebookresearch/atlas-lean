/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.ModelRejectionDifferentialInvariants

/-!
# The Gaussian tail bound and the `p`-value bound of the parameter-free model rejection test

For the noise model `IsHadamardNoise` of
`Domains.Biology.Dynamics.ModelRejectionDifferentialInvariants`:

* `gaussian_hadamard_tail`: the tail bound `P (‖C ∘ Z‖ ≥ x) ≤ (m + n) exp (−x² / (2σ²))` for the
  Hadamard product of a fixed matrix with a standard Gaussian matrix (Theorem 4.1);
* `gaussian_linear_combination_law`: the additivity formula `∑ₖ aₖ Zₖ = ‖a‖ Z` for independent
  standard Gaussians, used to derive the noise model from multiplicative measurement noise;
* `rejection_pvalue_bound`: the computable `p`-value bound for `τ = σ_{n+1}([A', b'])` under the
  null hypothesis, from the augmented-matrix test and the tail bound.

## References

* H. A. Harrington, K. L. Ho and N. Meshkat, *A parameter-free model comparison test using
  differential algebra*, Complexity 2019 (2019), 6041981, <https://doi.org/10.1155/2019/6041981>;
  read as the preprint arXiv:1603.09730v1 (2016), Section 4; the published text was not checked.
-/

@[expose] public section

namespace WantedExt.Biology.Dynamics.ModelRejectionDifferentialInvariantsWanted

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Matrix.Norms.L2Operator
open Domains.Biology.Dynamics.ModelRejectionDifferentialInvariants

/-- **The Gaussian tail bound for a Hadamard product.** If `C` is a fixed `m × n` matrix with
`m, n ≥ 1` and `Z` has independent standard normal entries, then for every `x ≥ 0`
`P (‖C ∘ Z‖ ≥ x) ≤ (m + n) exp (−x² / (2σ²))`, where `‖·‖` is the operator `2`-norm and
`σ² = max (max_i ∑_j C_{ij}², max_j ∑_i C_{ij}²)` (`noiseScale C`; when `σ² = 0` the bound is
`m + n ≥ 1`).

Source: Harrington, Ho and Meshkat (2019), Theorem 4.1 (a matrix Bernstein-type inequality for
Gaussian series; Tropp, *User-friendly tail bounds for sums of random matrices*, 2012, Theorem 4.1).
The preprint writes only `Z_{ij} ∼ N(0, 1)`; the independence of the entries, stated on the page, is
needed (for correlated entries the bound can fail) and is part of `IsStdGaussianMatrix`. -/
theorem_wanted gaussian_hadamard_tail {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (C : Matrix (Fin m) (Fin n) ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : Ω → Matrix (Fin m) (Fin n) ℝ) (hZ : IsStdGaussianMatrix P Z)
    {x : ℝ} (hx : 0 ≤ x) :
    P {ω | x ≤ ‖C ⊙ Z ω‖} ≤
      ENNReal.ofReal ((m + n) * Real.exp (-(x ^ 2) / (2 * noiseScale C)))

/-- **The additivity formula for independent standard Gaussians**: `∑ₖ aₖ Zₖ` has the normal law
with mean `0` and variance `∑ₖ aₖ²`, that is `∑ₖ aₖ Zₖ = ‖a‖ Z` in law for a standard normal `Z`
(the source corrects an earlier use of `a Z₁ + b Z₂ = (a + b) Z`, which is conservative).

Source: Harrington, Ho and Meshkat (2019), Section 4.1, equation (4.1) and its footnote. -/
theorem_wanted gaussian_linear_combination_law {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : Ω → Fin K → ℝ) (hlaw : ∀ k, HasLaw (fun ω => Z ω k) (gaussianReal 0 1) P)
    (hindep : iIndepFun (fun k ω => Z ω k) P) (a : Fin K → ℝ) :
    HasLaw (fun ω => ∑ k, a k * Z ω k)
      (gaussianReal 0 ⟨∑ k, a k ^ 2, Finset.sum_nonneg fun k _ => sq_nonneg (a k)⟩) P

/-- **A computable `p`-value bound for the rejection statistic.** Under the null hypothesis
`b ∈ range A` and the Gaussian noise models `A' - A = ε C ∘ Z` and `b' - b = ε c ∘ Z_b`
(`ε > 0`), the statistic `τ = σ_{n+1}([A', b'])` satisfies, for every `x ≥ 0`,
`P (τ ≥ x) ≤ (m + n) exp (−x² / (8 ε² σ²(C))) + (m + 1) exp (−x² / (8 ε² ∑ⱼ cⱼ²))`.

This is derived here from the augmented-matrix test (`augmented_test`: `τ ≤ ‖A' - A‖ + ‖b' - b‖`),
the union bound over the events `‖A' - A‖ ≥ x / 2` and `‖b' - b‖ ≥ x / 2`, and the Gaussian tail
bound (`gaussian_hadamard_tail`, for `b` the case of one column); the source obtains sharper
explicit Gaussian-integral bounds `P₁(x) + P₂(x)` by convolving the two noise terms.

Source: Harrington, Ho and Meshkat (2019), Section 4 (the form of the bound is derived here). -/
theorem_wanted rejection_pvalue_bound {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (hnull : ∃ κ : Fin n → ℝ, A *ᵥ κ = b)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {ε : ℝ} (hε : 0 < ε)
    (C : Matrix (Fin m) (Fin n) ℝ) (Z : Ω → Matrix (Fin m) (Fin n) ℝ)
    (A' : Ω → Matrix (Fin m) (Fin n) ℝ) (hA : IsHadamardNoise P ε C Z A A')
    (c : Fin m → ℝ) (Zb : Ω → Fin m → ℝ) (b' : Ω → Fin m → ℝ)
    (hb : IsHadamardNoiseVec P ε c Zb b b') {x : ℝ} (hx : 0 ≤ x) :
    P {ω | x ≤ (Matrix.toEuclideanLin (augment (A' ω) (b' ω))).singularValues n} ≤
      ENNReal.ofReal ((m + n) * Real.exp (-(x ^ 2) / (8 * ε ^ 2 * noiseScale C)) +
        (m + 1) * Real.exp (-(x ^ 2) / (8 * ε ^ 2 * ∑ j, c j ^ 2)))

end WantedExt.Biology.Dynamics.ModelRejectionDifferentialInvariantsWanted
