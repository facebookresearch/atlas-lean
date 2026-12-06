/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Neutral drift of population genetic values -/

@[expose] public section

namespace WantedExt.Biology.NeutralDriftWanted

open MeasureTheory ProbabilityTheory

/-- Estimated additive genetic values, with effects measured per allele copy. -/
noncomputable def geneticValues {L n : ℕ} (α : Fin L → ℝ)
    (p : Fin L → EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (fun m ↦ 2 * ∑ l, α l * p l m)

/-- Mean genetic value in the ancestral population. -/
noncomputable def ancestralMean {L : ℕ} (α ε : Fin L → ℝ) : ℝ :=
  2 * ∑ l, α l * ε l

/-- Additive genetic variance contributed by the loci in the ancestral population. -/
noncomputable def additiveVariance {L : ℕ} (α ε : Fin L → ℝ) : ℝ :=
  2 * ∑ l, α l ^ 2 * ε l * (1 - ε l)

/-- Subtract the across-population mean and retain all but the last population. -/
noncomputable def centeredValues {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ z i.castSucc - (∑ j, z j) / (n + 1 : ℝ))

/-- Matrix of mean-centering followed by dropping the last coordinate. -/
noncomputable def centeringMatrix (n : ℕ) : Matrix (Fin n) (Fin (n + 1)) ℝ :=
  fun i j ↦ (if i.castSucc = j then 1 else 0) - 1 / (n + 1 : ℝ)

/-- Population drift covariance after centering and dropping the last coordinate. -/
noncomputable def centeredCovariance {n : ℕ} (F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  centeringMatrix n * F * (centeringMatrix n).transpose

/-- Centered genetic values transformed by a lower covariance factor and genetic variance. -/
noncomputable def standardizedValues {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (V_A : ℝ)
    (z : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ (C⁻¹.mulVec (centeredValues z)) i / Real.sqrt (2 * V_A))

/-- Under the Gaussian neutral-drift approximation, jointly independent loci with fixed
per-copy effects produce multivariate Gaussian population genetic values with ancestral
mean `μ = 2 ∑ l, α l * ε l` and covariance `2 V_A • F`, where
`V_A = 2 ∑ l, α l ^ 2 * ε l * (1 - ε l)`.

There are `n + 1` populations and finitely many loci. Ancestral frequencies
lie in `[0, 1]`; the Gaussian frequency approximation is not restricted to that interval.
Centering by the observed population mean and dropping the last coordinate gives covariance
`2 V_A • (A * F * A.transpose)`. For positive `V_A`, an invertible factor satisfying
`F' = C * C.transpose` gives standardized law `N(0, I)`, in particular for the lower
Cholesky factor. Covariance inputs and effect estimates are fixed; no extra sampling error
or random control-SNP covariance estimate is modeled.

Source: J. J. Berg and G. Coop, "A Population Genetic Signal of Polygenic Adaptation",
PLoS Genetics 10 (2014), e1004412, Equations (1)–(9),
https://doi.org/10.1371/journal.pgen.1004412. -/
public theorem_wanted geneticValues_neutralDrift {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (L n : ℕ)
    (α ε : Fin L → ℝ) (hε : ∀ l, ε l ∈ Set.Icc (0 : ℝ) 1)
    (F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hF : F.PosDef)
    (p : Fin L → Ω → EuclideanSpace ℝ (Fin (n + 1)))
    (hindep : iIndepFun p P)
    (hlocus : ∀ l, HasLaw (p l)
      (multivariateGaussian (WithLp.toLp 2 (fun _ ↦ ε l)) ((ε l * (1 - ε l)) • F)) P) :
    HasLaw (fun ω ↦ geneticValues α (fun l ↦ p l ω))
      (multivariateGaussian (WithLp.toLp 2 (fun _ ↦ ancestralMean α ε))
        ((2 * additiveVariance α ε) • F)) P ∧
    HasLaw (fun ω ↦ centeredValues (geneticValues α (fun l ↦ p l ω)))
      (multivariateGaussian 0 ((2 * additiveVariance α ε) • centeredCovariance F)) P ∧
    (0 < additiveVariance α ε →
      ∀ C : Matrix (Fin n) (Fin n) ℝ, IsUnit C →
        centeredCovariance F = C * C.transpose →
        HasLaw (fun ω ↦ standardizedValues C (additiveVariance α ε)
          (geneticValues α (fun l ↦ p l ω))) (multivariateGaussian 0 1) P)

end WantedExt.Biology.NeutralDriftWanted
