/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import MathlibExt.Probability.SampleEmpiricalMeasure
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Empirical transport without self-interaction

Testing the empirical measure against a spatial function turns its time derivative into a
finite chain rule. The diagonal correction remains present for a general interaction kernel;
neither oddness of the kernel nor distinct particle positions are required.
-/

@[expose] public section

open MeasureTheory Finset
open MathlibExt.Probability.SampleEmpiricalMeasure

namespace EmpiricalTransport

private theorem integral_sample {X Y : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (z : ℕ → X) {n : ℕ} (hn : 0 < n) (f : X → Y) :
    (∫ x, f x ∂(sampleEmpiricalMeasure z n : Measure X)) =
      (n : ℝ)⁻¹ • ∑ i ∈ range n, f (z i) := by
  rw [toMeasure_sampleEmpiricalMeasure z hn.ne', integral_smul_measure,
    integral_finsetSum_measure (fun i _ => integrable_dirac (by simp))]
  simp

/-- **Empirical transport with a diagonal correction.** Let `n > 0` particles move in `ℝᵐ`.
At the time `t`, suppose particle `i < n` has velocity `n⁻¹∑_{j<n, j≠i} K(Zᵢ,Zⱼ) + A(Zᵢ)`.
For every spatial test `φ` differentiable at the occupied positions, the derivative of
`∫ φ dμₙ` is `∫ Dφ(z)[∫ K(z,z′) dμₙ(z′) − n⁻¹ K(z,z) + A(z)] dμₙ(z)`, where
`μₙ = n⁻¹ ∑ δ_{Zᵢ}`. The kernel and external field are evaluated at `t`; continuity away from
the trajectories is unnecessary for this pointwise tested form of the continuity equation.

Sources: A. Zhigun and M. L. Rajendran, *Modelling non-local cell-cell adhesion: a multiscale
approach*, arXiv:2308.05676v2, Appendix A, Lemma A.1, (A.1)–(A.5). -/
theorem hasDerivAt_empiricalTransport {m n : ℕ} (hn : 0 < n) (t : ℝ)
    (Z : ℕ → ℝ → EuclideanSpace ℝ (Fin m))
    (K : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (hZ : ∀ i ∈ range n, HasDerivAt (Z i) ((n : ℝ)⁻¹ •
      (∑ j ∈ (range n).erase i, K (Z i t) (Z j t)) + A (Z i t)) t)
    (hφ : ∀ i ∈ range n, DifferentiableAt ℝ φ (Z i t)) :
    let μ := fun s => (sampleEmpiricalMeasure (fun i => Z i s) n : Measure _)
    HasDerivAt (fun s => ∫ x, φ x ∂μ s)
      (∫ x, fderiv ℝ φ x ((∫ y, K x y ∂μ t) - (n : ℝ)⁻¹ • K x x + A x) ∂μ t) t := by
  intro μ
  have hv (i : ℕ) (hi : i ∈ range n) : (∫ y, K (Z i t) y ∂μ t) -
      (n : ℝ)⁻¹ • K (Z i t) (Z i t) = (n : ℝ)⁻¹ • ∑ j ∈ (range n).erase i, K (Z i t) (Z j t) := by
    rw [integral_sample _ hn, ← sum_erase_add (range n) (fun j => K (Z i t) (Z j t)) hi,
      smul_add, add_sub_cancel_right]
  have hsum := HasDerivAt.fun_sum (u := range n) (fun i hi =>
    ((hφ i hi).hasFDerivAt.comp_hasDerivAt t (hZ i hi)))
  change HasDerivAt (fun s => ∫ x, φ x ∂(sampleEmpiricalMeasure (fun i => Z i s) n : Measure _))
    (∫ x, _ ∂(sampleEmpiricalMeasure (fun i => Z i t) n : Measure _)) t
  simp_rw [integral_sample _ hn φ]
  rw [integral_sample _ hn]
  convert (hsum.const_mul (n : ℝ)⁻¹) using 1
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [← hv i hi]

end EmpiricalTransport
