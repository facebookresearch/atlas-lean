/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.TruncatedGaussianCopula
public import MathlibExt.Probability.Statistics.KendallTau
public import MathlibExt.Probability.Statistics.GraphicalLasso

/-!
# Fitting the pairwise truncated Gaussian bridge

G. Yoon, I. Gaynanova and C. L. Müller, *Microbial Networks in SPRING*, Frontiers in Genetics
10:516 (2019), §§2.1–2.2, doi:10.3389/fgene.2019.00516. The fit below specifies a minimizer,
not a numerical solver. A finite normal threshold requires an interior empirical zero fraction.
The elementwise fits need not be positive semidefinite. Projection in squared Frobenius distance
is specified separately from the paper's subsequent shrinkage toward the identity.
-/

@[expose] public section

namespace ProbabilityTheory.TruncatedGaussianCopula

open MeasureTheory Set Matrix
open MathlibExt.Probability.Statistics.GraphicalLasso

noncomputable section

/-- A correlation fitted to one pair of observed samples: plug in finite threshold estimates
and minimize squared error against the observed sample tau on the closed correlation interval.
This definition does not presume that the observed tau is in the image of the bridge. -/
def IsPairFit {n : ℕ} (x y : Fin n → ℝ) (r : ℝ) : Prop :=
  2 ≤ n ∧ r ∈ Icc (-1 : ℝ) 1 ∧ ∃ a b : ℝ,
    thresholdEstimate x = some a ∧ thresholdEstimate y = some b ∧
    let t := uStatistic kendallTauKernel (fun i => (x i, y i))
    ∀ s ∈ Icc (-1 : ℝ) 1, (bridge a b r - t) ^ 2 ≤ (bridge a b s - t) ^ 2

/-- All off-diagonal entries are pairwise bridge fits, with a unit diagonal. Symmetry is
explicit; positive semidefiniteness is deliberately not a requirement at this stage. -/
def IsElementwiseFit {n p : ℕ} (x : Fin n → Fin p → ℝ) (R : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  R.IsSymm ∧ (∀ j, R j j = 1) ∧ ∀ j k, j ≠ k → IsPairFit (fun i => x i j) (fun i => x i k) (R j k)

/-- A nearest PSD correlation matrix in squared Frobenius distance. This describes the
unit-diagonal projection, not a claim that entrywise inversion already produced a correlation. -/
def IsNearestCorrelation {p : ℕ} (R C : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  C.PosSemidef ∧ (∀ i, C i i = 1) ∧ ∀ B : Matrix (Fin p) (Fin p) ℝ,
    B.PosSemidef → (∀ i, B i i = 1) →
    (∑ i, ∑ j, (C i j - R i j) ^ 2) ≤ ∑ i, ∑ j, (B i j - R i j) ^ 2

/-- The paper's numerical stabilization of a projected matrix uses `s = 0.01`. -/
def shrink {p : ℕ} (s : ℝ) (C : Matrix (Fin p) (Fin p) ℝ) := (1 - s) • C + s • (1 : Matrix _ _ ℝ)

/-- Positive shrinkage of a PSD matrix toward the identity gives a positive definite matrix. -/
theorem shrink_posDef {p : ℕ} {C : Matrix (Fin p) (Fin p) ℝ} (hC : C.PosSemidef)
    {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) : (shrink s C).PosDef :=
  Matrix.PosDef.posSemidef_add (hC.smul (sub_nonneg.mpr hs')) (Matrix.PosDef.one.smul hs)

/-- The two downstream options in §2.2: one neighborhood regression per column (with the
self-coefficient constrained to zero), or a graphical-lasso precision fit penalizing the
off-diagonal entries. In the first case row `j` contains the coefficients for response `j`. -/
def UsesSparseFit {p : ℕ} (C : Matrix (Fin p) (Fin p) ℝ)
    (penalty : ℝ) (fit : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  let loss (j : Fin p) (v : Fin p → ℝ) :=
    dotProduct v (C.mulVec v) - 2 * (∑ i, v i * C i j) + penalty * ∑ i, |v i|
  0 < penalty ∧ ((∀ j, fit j j = 0 ∧ ∀ v : Fin p → ℝ, v j = 0 → loss j (fit j) ≤ loss j v) ∨
    IsGraphicalLassoEstimate (Matrix.of fun i j => if i = j then 0 else penalty) C fit)

end

end ProbabilityTheory.TruncatedGaussianCopula
