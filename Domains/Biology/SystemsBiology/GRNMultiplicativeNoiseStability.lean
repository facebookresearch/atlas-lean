/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Diffusion.RankOneLyapunov
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A quadratic stability certificate for the intrinsic-noise regulatory network

The interaction matrix `N` and fluctuation matrix `M` act on equilibrium-centered concentrations.
One scalar noise drives all components, so the Itô correction is `Mᵀ P M`. The mathematical model
here specifies the diffusion in law by its stopped martingale problem, not by pathwise uniqueness
or by selecting a particular realization of the driving Brownian motion.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal Matrix

namespace RegulatoryNetwork

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def pairing (P : Matrix ι ι ℝ) :
    (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (Matrix.toBilin' P))

private lemma pairing_apply (P : Matrix ι ι ℝ) (x y : ι → ℝ) :
    pairing P x y = x ⬝ᵥ P *ᵥ y := Matrix.toBilin'_apply' ..

private lemma fderiv_energy (B : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ) (x : ι → ℝ) :
    fderiv ℝ (fun z => B z z) x = (B + B.flip) x := by
  ext y
  have h := congrArg (fun (L : (ι → ℝ) →L[ℝ] ℝ) => L y)
    (B.hasFDerivAt_of_bilinear (hasFDerivAt_id x) (hasFDerivAt_id x)).fderiv
  simpa using h

private lemma generator_energy (P : Matrix ι ι ℝ) (b σ : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) :
    rankOneDiffusionGenerator b σ (fun z => pairing P z z) x =
      pairing P x (b x) + pairing P (b x) x + pairing P (σ x) (σ x) := by
  have hfun : fderiv ℝ (fun z => pairing P z z) = ⇑(pairing P + (pairing P).flip) :=
    funext (fderiv_energy _)
  rw [rankOneDiffusionGenerator, hfun, ContinuousLinearMap.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.flip_apply]
  ring

private lemma matrix_energy (N M P : Matrix ι ι ℝ) (x : ι → ℝ) :
    pairing P x (N *ᵥ x) + pairing P (N *ᵥ x) x + pairing P (M *ᵥ x) (M *ᵥ x) =
      x ⬝ᵥ (P * N + Nᵀ * P + Mᵀ * P * M) *ᵥ x := by
  simp only [pairing_apply, add_mulVec, dotProduct_add, ← mulVec_mulVec]
  congr 1
  · rw [dotProduct_mulVec x Nᵀ, vecMul_transpose]
  · rw [dotProduct_mulVec x Mᵀ, vecMul_transpose]

/-- Suppose the real interaction matrix `N` and fluctuation matrix `M` act on concentrations
indexed by a finite set, with drift `Nx` and one scalar-noise vector `Mx`. Let `μ` be a
probability measure and `F` a filtration. If a positive definite (hence symmetric) real matrix
`P` has `−(PN + NᵀP + MᵀPM)` positive semidefinite, the equilibrium at zero is stable in
probability for every solution in the stopped martingale-problem sense: for all `r, ε > 0`,
sufficiently small deterministic initial states have probability at most `ε` of reaching radius
`r` at any time. The finite-coordinate norm here is the maximum norm.

Sources: B.-S. Chen and Y.-C. Wang, “On the attenuation and amplification of molecular noise in
genetic regulatory networks”, *BMC Bioinformatics* 7 (2006), 52, Theorem 1, Eqs. (2), (7)
and (A1), <https://doi.org/10.1186/1471-2105-7-52>. -/
theorem linear_stableInProbabilityAtZero {Ω : Type*} {m : MeasurableSpace Ω}
    (F : Filtration ℝ≥0 m) (μ : Measure Ω) [IsProbabilityMeasure μ] (N M P : Matrix ι ι ℝ)
    (hP : P.PosDef) (hL : (-(P * N + Nᵀ * P + Mᵀ * P * M)).PosSemidef) :
    StableInProbabilityAtZero μ (SolvesRankOneMartingaleProblem (N *ᵥ ·) (M *ᵥ ·) F μ) := by
  apply stableInProbabilityAtZero_of_generator_nonpos (V := fun z => pairing P z z) F μ
  · exact (pairing P).contDiff.clm_apply contDiff_id
  · simp
  · intro x hx
    simpa [pairing_apply] using hP.dotProduct_mulVec_pos hx
  · intro x
    rw [generator_energy, matrix_energy]
    simpa [neg_mulVec, dotProduct_neg] using hL.dotProduct_mulVec_nonneg x

end RegulatoryNetwork
