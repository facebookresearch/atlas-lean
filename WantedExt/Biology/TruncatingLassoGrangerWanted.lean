/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.HighDimensional.LassoBasicInequality
public import Mathlib.Analysis.Convex.Function

/-! # Truncating lasso for graphical Granger models -/

@[expose] public noncomputable section

namespace WantedExt.Biology.TruncatingLassoGrangerWanted

open Matrix MathlibExt.Probability.Statistics.HighDimensional

/-- The number of nonzero directed coefficients in the adjacency matrix at one lag. -/
def edgeCount {d p : ℕ} (A : Fin d → Matrix (Fin p) (Fin p) ℝ) (t : Fin d) : ℕ :=
  ((Finset.univ : Finset (Fin p × Fin p)).filter fun ij => A t ij.1 ij.2 ≠ 0).card

/-- The fitted value for target gene `i`, summed over the supplied lagged design matrices. The
coefficient `A t i j` is the effect of predictor gene `j` on target gene `i` at lag `t + 1`. -/
def prediction {n p d : ℕ} (lagged : Fin d → Matrix (Fin n) (Fin p) ℝ)
    (A : Fin d → Matrix (Fin p) (Fin p) ℝ) (i : Fin p) : Fin n → ℝ :=
  fun k => ∑ t, (lagged t).mulVec (fun j => A t i j) k

/-- The truncation factor at lag `t + 1`. It is one at the first lag. At every later lag it is
`M` exactly when the preceding estimated adjacency matrix has fewer than
`p² * beta / (T - (t + 1))` nonzero entries, and is one otherwise. -/
def truncationFactor {p d : ℕ} (T : ℕ) (beta M : ℝ)
    (A : Fin d → Matrix (Fin p) (Fin p) ℝ) (t : Fin d) : ℝ :=
  if t.val = 0 then 1
  else
    let previous : Fin d := ⟨t.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
    if (edgeCount A previous : ℝ) <
        (p : ℝ) ^ 2 * beta / ((T - (t.val + 1) : ℕ) : ℝ) then M else 1

/-- The weighted truncating-lasso objective for one target gene when the lag factors are fixed:
`n⁻¹ ‖y - ∑ₜ Xₜ Aₜᵢ‖₂² + lam * ∑ₜ factorₜ ∑ⱼ |Aₜᵢⱼ| weightₜᵢⱼ`. -/
def objectiveWithFactors {n p d : ℕ} (current : Matrix (Fin n) (Fin p) ℝ)
    (lagged : Fin d → Matrix (Fin n) (Fin p) ℝ)
    (weight : Fin d → Matrix (Fin p) (Fin p) ℝ) (lam : ℝ) (factor : Fin d → ℝ)
    (A : Fin d → Matrix (Fin p) (Fin p) ℝ) (i : Fin p) : ℝ :=
  (1 / (n : ℝ)) * sqL2norm (current.col i - prediction lagged A i) +
    lam * ∑ t, factor t * ∑ j, |A t i j| * weight t i j

/-- Equation (7), the truncating-lasso objective for one target gene. Its factors are computed
from the candidate coefficient array itself. -/
def truncatingLassoObjective {n p d : ℕ} (T : ℕ)
    (current : Matrix (Fin n) (Fin p) ℝ)
    (lagged : Fin d → Matrix (Fin n) (Fin p) ℝ)
    (weight : Fin d → Matrix (Fin p) (Fin p) ℝ) (lam beta M : ℝ)
    (A : Fin d → Matrix (Fin p) (Fin p) ℝ) (i : Fin p) : ℝ :=
  objectiveWithFactors current lagged weight lam (truncationFactor T beta M A) A i

/-- Replace the coefficient vector for target `i` at lag `t`, leaving every other block fixed. -/
def replaceBlock {p d : ℕ} (A : Fin d → Matrix (Fin p) (Fin p) ℝ)
    (t : Fin d) (i : Fin p) (theta : Fin p → ℝ) :
    Fin d → Matrix (Fin p) (Fin p) ℝ :=
  fun s r j => if s = t ∧ r = i then theta j else A s r j

/-- A stationary truncating-lasso estimate in the block-relaxation sense of Algorithm 1: after
computing all truncation factors from `A`, every target-by-lag coefficient block minimizes its
weighted-lasso subproblem while the other blocks and those factors are fixed. This does not assert
that `A` is a global minimizer of the nonconvex self-weighted objective. -/
def IsTruncatingLassoEstimate {n p d : ℕ} (T : ℕ)
    (current : Matrix (Fin n) (Fin p) ℝ)
    (lagged : Fin d → Matrix (Fin n) (Fin p) ℝ)
    (weight : Fin d → Matrix (Fin p) (Fin p) ℝ) (lam beta M : ℝ)
    (A : Fin d → Matrix (Fin p) (Fin p) ℝ) : Prop :=
  ∀ t i, IsMinOn
    (fun theta => objectiveWithFactors current lagged weight lam
      (truncationFactor T beta M A) (replaceBlock A t i theta) i)
    Set.univ (A t i)

/-- The observed current-time design follows a graphical Granger model when it is the sum of the
lagged linear prediction and a noise matrix. A nonzero `A t i j` makes gene `j` a Granger cause of
gene `i` at lag `t + 1`. -/
def IsGraphicalGrangerModel {n p d : ℕ} (current : Matrix (Fin n) (Fin p) ℝ)
    (lagged : Fin d → Matrix (Fin n) (Fin p) ℝ)
    (A : Fin d → Matrix (Fin p) (Fin p) ℝ) (noise : Matrix (Fin n) (Fin p) ℝ) : Prop :=
  current = fun k i => prediction lagged A i k + noise k i

/-- **Truncating-lasso estimator of a graphical Granger model.** Given `n > 0` independent
replicates of `p > 0` genes, `d > 0` lagged design matrices with `d < T`, a positive tuning
parameter `lam`, an allowed false-negative rate `0 ≤ beta < 1`, a truncation multiplier `M > 1`,
and nonnegative coefficient weights, select the full array of lagged adjacency matrices at a
stationary point of the block-relaxation procedure.

For target gene `i`, the criterion is

`n⁻¹ ‖currentᵢ - ∑ₜ laggedₜ Aₜᵢ‖₂² + lam * ∑ₜ Ψₜ ∑ⱼ |Aₜᵢⱼ| weightₜᵢⱼ`,

where `Ψ₁ = 1` and, for `t ≥ 2`, `Ψₜ = M` exactly when the preceding lag has fewer than
`p² * beta / (T - t)` nonzero edges. Holding these factors fixed turns each block update into a
weighted lasso. The selected array is a fixed point of all such updates; it is not asserted to be
a global minimizer of the nonconvex objective.

Source: A. Shojaie and G. Michailidis, "Discovering graphical Granger causality using the
truncating lasso penalty", Bioinformatics 26 (2010), i517–i523, Sections 2.2–2.3, equations
(6)–(8), and Section 2.5, Algorithm 1 and Lemma 2.1,
https://doi.org/10.1093/bioinformatics/btq377. -/
public def_wanted truncatingLassoEstimator {n p d : ℕ} (T : ℕ)
    (hn : 0 < n) (hp : 0 < p) (hd : 0 < d) (hdT : d < T)
    (current : Matrix (Fin n) (Fin p) ℝ)
    (lagged : Fin d → Matrix (Fin n) (Fin p) ℝ)
    (weight : Fin d → Matrix (Fin p) (Fin p) ℝ)
    (lam beta M : ℝ) (hlam : 0 < lam) (hbeta : beta ∈ Set.Ico 0 1) (hM : 1 < M)
    (hweight : ∀ t i j, 0 ≤ weight t i j) :
    {A : Fin d → Matrix (Fin p) (Fin p) ℝ //
      IsTruncatingLassoEstimate T current lagged weight lam beta M A}

end WantedExt.Biology.TruncatingLassoGrangerWanted
