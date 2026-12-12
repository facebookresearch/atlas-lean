/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import MathlibExt.Analysis.Distribution.GaussianSchwartz

/-!
# Spherical Gaussian-type orbitals with an even radial power are Schwartz

The main result,
`MathlibExt.Chemistry.ContractedGaussianBasisFunctionWanted.sphericalGaussian_schwartz`,
for `0 < ζ`, realizes the orbital
`r ↦ N * ‖r - A‖ ^ (2 * j) * P (r - A) * exp (-ζ * ‖r - A‖ ^ 2)`
as a real-valued Schwartz function on `EuclideanSpace ℝ (Fin 3)`. The proof scales and
translates the unit Gaussian
(`MathlibExt.Analysis.Distribution.GaussianSchwartzWanted.gaussian_mem_schwartz`) to the
envelope `Real.exp (-ζ * ‖r - A‖ ^ 2)` (private helper
`MathlibExt.Chemistry.ContractedGaussianBasisFunctionWanted.gaussian_shifted`), shows the
radial prefactor `N * (‖r - A‖ ^ 2) ^ j` (private helper
`MathlibExt.Chemistry.ContractedGaussianBasisFunctionWanted.radial_shift_temperate`) and the
polynomial factor `MvPolynomial.eval (fun i ↦ (r - A) i) P` (private helper
`MathlibExt.Chemistry.ContractedGaussianBasisFunctionWanted.eval_shift_temperate`) have
temperate growth, so their product does too, and multiplies the envelope by that product
(radial prefactor times polynomial factor) with `SchwartzMap.smulLeftCLM`. The homogeneity
hypothesis `hP` and the vanishing-Laplacian hypothesis `hharm` are part of the stated
interface; given `0 < ζ`, the Schwartz conclusion holds for every real polynomial in three
variables.

## References

Source for the orbital's form, `N r^(n-1) exp (-ζ r²) Y_{ℓm}` with `n - 1 - ℓ = 2 j`:
Cao et al., *Quantum Chemistry in the Age of Quantum Computing*, Chem. Rev. 119 (2019),
Appendix A, Eq. (88) of https://arxiv.org/abs/1812.09976v2,
https://doi.org/10.1021/acs.chemrev.8b00803. The Schwartz property is not taken from
the source.
-/

@[expose] public section

namespace MathlibExt.Chemistry.ContractedGaussianBasisFunctionWanted

private lemma gaussian_shifted {ζ : ℝ} (hζ : 0 < ζ) (A : EuclideanSpace ℝ (Fin 3)) :
    ∃ G : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℝ,
      ∀ r, G r = Real.exp (-ζ * ‖r - A‖ ^ 2) := by
  obtain ⟨g, hg⟩ :=
    MathlibExt.Analysis.Distribution.GaussianSchwartzWanted.gaussian_mem_schwartz
      (E := EuclideanSpace ℝ (Fin 3))
  let e := (LinearEquiv.smulOfUnit (M := EuclideanSpace ℝ (Fin 3))
    (Units.mk0 (Real.sqrt ζ) (Real.sqrt_pos.2 hζ).ne')).toContinuousLinearEquiv
  refine ⟨(SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e g).compSubConstCLM ℝ A,
    fun r ↦ ?_⟩
  change g (Real.sqrt ζ • (r - A)) = _
  rw [hg, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt hζ.le]
  ring_nf

private lemma eval_shift_temperate (P : MvPolynomial (Fin 3) ℝ)
    (A : EuclideanSpace ℝ (Fin 3)) :
    (fun r : EuclideanSpace ℝ (Fin 3) ↦
      MvPolynomial.eval (fun i ↦ (r - A) i) P).HasTemperateGrowth := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simpa only [MvPolynomial.eval_C] using
      (show (fun _ : EuclideanSpace ℝ (Fin 3) ↦ c).HasTemperateGrowth by fun_prop)
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (((EuclideanSpace.proj i :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasTemperateGrowth).comp
      (show (fun r : EuclideanSpace ℝ (Fin 3) ↦ r - A).HasTemperateGrowth by fun_prop))

private lemma radial_shift_temperate (N : ℝ) (j : ℕ) (A : EuclideanSpace ℝ (Fin 3)) :
    (fun r : EuclideanSpace ℝ (Fin 3) ↦
      N * (‖r - A‖ ^ 2) ^ j).HasTemperateGrowth := by
  exact (show (fun _ : EuclideanSpace ℝ (Fin 3) ↦ N).HasTemperateGrowth by fun_prop).mul
    (((Function.hasTemperateGrowth_norm_sq (EuclideanSpace ℝ (Fin 3))).comp
      (show (fun r : EuclideanSpace ℝ (Fin 3) ↦ r - A).HasTemperateGrowth by
        fun_prop)).pow j)

/-- **Spherical Gaussian-type orbitals with an even radial power are Schwartz.** Let `A` be a
centre in `ℝ³`, `ζ > 0`, `N` real, `j : ℕ`, and let `P` be a real polynomial in three variables
that is homogeneous of degree `ℓ` with vanishing polynomial Laplacian
`∑ i, pderiv i (pderiv i P) = 0`, so that `P (r - A)` is a solid harmonic. Then the orbital
`r ↦ N * ‖r - A‖^(2*j) * P (r - A) * exp (-ζ * ‖r - A‖²)` is a Schwartz function on `ℝ³`.

The equality holds at every point, including the arbitrary centre `A`.

Source for the orbital's form, `N r^(n-1) exp (-ζ r²) Y_{ℓm}` with `n - 1 - ℓ = 2 j`: Cao et al.,
*Quantum Chemistry in the Age of Quantum Computing*, Chem. Rev. 119 (2019), Appendix A,
Eq. (88) of https://arxiv.org/abs/1812.09976v2, https://doi.org/10.1021/acs.chemrev.8b00803.
The Schwartz property is not taken from the source. -/
public theorem sphericalGaussian_schwartz (A : EuclideanSpace ℝ (Fin 3)) (ζ : ℝ)
    (hζ : 0 < ζ) (N : ℝ) (j ℓ : ℕ) (P : MvPolynomial (Fin 3) ℝ) (hP : P.IsHomogeneous ℓ)
    (hharm : (∑ i : Fin 3, MvPolynomial.pderiv i (MvPolynomial.pderiv i P)) = 0) :
    ∃ f : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℝ,
      (f : EuclideanSpace ℝ (Fin 3) → ℝ) = fun r =>
        N * ‖r - A‖ ^ (2 * j) * MvPolynomial.eval (fun i => (r - A) i) P *
          Real.exp (-ζ * ‖r - A‖ ^ 2)
    := by
  have _ := hP
  have _ := hharm
  obtain ⟨G, hG⟩ := gaussian_shifted hζ A
  have hmul : (fun r : EuclideanSpace ℝ (Fin 3) ↦
      N * (‖r - A‖ ^ 2) ^ j * MvPolynomial.eval (fun i ↦ (r - A) i) P).HasTemperateGrowth :=
    (radial_shift_temperate N j A).mul (eval_shift_temperate P A)
  refine ⟨SchwartzMap.smulLeftCLM ℝ (fun r ↦
    N * (‖r - A‖ ^ 2) ^ j * MvPolynomial.eval (fun i ↦ (r - A) i) P) G,
    funext fun r ↦ ?_⟩
  rw [SchwartzMap.smulLeftCLM_apply_apply hmul, hG, smul_eq_mul, ← pow_mul]

end MathlibExt.Chemistry.ContractedGaussianBasisFunctionWanted
