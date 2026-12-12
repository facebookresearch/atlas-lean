/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.WeightedLassoPenalty
public import CSLibExt.MachineLearning.Regression.LeastSquares
import Mathlib.Data.Finset.Max

/-!
# Truncating lasso estimation in a graphical Granger model

Lag index `t : Fin d` denotes lag `t.val + 1`. In the coefficient matrix `A t`, the row is
**target**, the column **regulator**: `A t i j ≠ 0` denotes a selected edge from the earlier
observation of gene `j` to the terminal observation of gene `i`. The weight of a lag counts
edges across the whole preceding matrix, not just the row being fitted.

`IsEstimate` describes limits of the ordered sweeps of Algorithm 1, not global minimizers of
(7). `convexOn_blockObjective` concerns the frozen subproblem only. A finite multiplier is a
penalty, not a constraint setting a coefficient to zero. The data are realized observations:
no distributional or independence assumption is needed to evaluate the estimate.

Source: A. Shojaie and G. Michailidis, “Discovering graphical Granger causality using the
truncating lasso penalty”, Bioinformatics 26 (2010), i517–i523, doi:10.1093/bioinformatics/btq377.
-/

@[expose] public section

namespace TruncatingGranger

open Cslib.MachineLearning.LeastSquares

/-- A panel of `n > 0` replicates and `p` genes observed at `T = d + extra + 1` times,
with `d` modeled lags. Time indices in the data start at zero. No probability law is included.

Sources: Shojaie and Michailidis, doi:10.1093/bioinformatics/btq377, §§2.2–2.3. -/
structure Panel (n p d : ℕ) where
  /-- There is at least one replicate, so division by sample size is defined.

Sources: Shojaie and Michailidis, doi:10.1093/bioinformatics/btq377, (7). -/
  sample_pos : 0 < n
  /-- Number of times before the `d` predictors and the terminal response; it may be zero.

Sources: Shojaie and Michailidis, doi:10.1093/bioinformatics/btq377, §2.3 (`d ≤ T − 1`). -/
  extra : ℕ
  /-- For each of the `d + extra + 1` times, the real matrix of replicates by genes.

Sources: Shojaie and Michailidis, doi:10.1093/bioinformatics/btq377, §2.3. -/
  data : Fin (d + extra + 1) → Matrix (Fin n) (Fin p) ℝ

variable {n p d : ℕ}

/-- The response for target `i` is its column in the last observation matrix of the panel.

Sources: Shojaie and Michailidis, doi:10.1093/bioinformatics/btq377, (7). -/
def Panel.response (D : Panel n p d) (i : Fin p) (k : Fin n) : ℝ :=
  D.data (Fin.last (d + D.extra)) k i

/-- The design for index `t : Fin d` is the replicate-by-gene matrix `t + 1` times before the
terminal observation. Thus index zero is the most recent lag, not the terminal response.

Sources: Shojaie and Michailidis, doi:10.1093/bioinformatics/btq377, (6)–(8). -/
def Panel.design (D : Panel n p d) (t : Fin d) : Matrix (Fin n) (Fin p) ℝ :=
  D.data ⟨d + D.extra - (t.val + 1), Nat.lt_succ_of_le (Nat.sub_le _ _)⟩

/-- For a panel, a family of real lag matrices `A` and replicate-by-gene innovations `ε`,
the terminal VAR equations require every terminal response to equal the sum of the lagged
matrix-vector predictions in its target row plus its innovation, for every replicate.

Sources: Shojaie and Michailidis, doi:10.1093/bioinformatics/btq377, §2.2, (6). -/
def FitsVAR (D : Panel n p d) (A : Fin d → Matrix (Fin p) (Fin p) ℝ)
    (ε : Matrix (Fin n) (Fin p) ℝ) : Prop :=
  ∀ i k, D.response i k = (∑ t, (D.design t |>.mulVec (A t i)) k) + ε k i

/-- For a real square gene matrix, the number of ordered target-regulator pairs with nonzero
coefficient, including self-regulation across different observation times.

Sources: Shojaie and Michailidis, doi:10.1093/bioinformatics/btq377, §2.3, (7). -/
noncomputable def edgeCount (B : Matrix (Fin p) (Fin p) ℝ) : ℕ :=
  (Finset.univ.filter fun ij : Fin p × Fin p => B ij.1 ij.2 ≠ 0).card

/-- Index `t` has a sparse predecessor when the physical lag `s = t.val + 1` exceeds one
and the whole preceding matrix has strictly fewer than `p² β/(T−s)` nonzero entries, with
`T = d + extra + 1`. Equality at the threshold is not sparse.

Sources: Shojaie and Michailidis, doi:10.1093/bioinformatics/btq377, §2.3, (7). -/
def SparsePredecessor (extra : ℕ) (β : ℝ) (A : Fin d → Matrix (Fin p) (Fin p) ℝ)
    (t : Fin d) : Prop :=
  0 < t.val ∧ (edgeCount (A ⟨t.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩) : ℝ) <
    (p : ℝ) ^ 2 * β / ((d + extra - t.val : ℕ) : ℝ)

open scoped Classical in
/-- With `T = d + extra + 1`, lag `s = t.val + 1` has factor one for `s = 1`. Otherwise
its factor is `M` on the strict branch `#edges(A at lag s−1) < p² β/(T−s)`, and one on
the other branch. The denominator is positive. The formula allows any real `β, M`.

Sources: Shojaie and Michailidis, doi:10.1093/bioinformatics/btq377, §2.3, (7). -/
noncomputable def lagFactor (extra : ℕ) (β M : ℝ) (A : Fin d → Matrix (Fin p) (Fin p) ℝ)
    (t : Fin d) : ℝ := if SparsePredecessor extra β A t then M else 1

open scoped Classical in
/-- The first lag with a sparse predecessor, minus one, or the maximum modeled order `d` if
no lag triggers. This cutoff of the weight rule need not be the last nonzero fitted lag for
finite multipliers and arbitrary data.

Sources: Shojaie and Michailidis, doi:10.1093/bioinformatics/btq377, §2.3 and Appendix A. -/
noncomputable def truncationOrder (extra : ℕ) (β : ℝ) (A : Fin d → Matrix (Fin p) (Fin p) ℝ) : ℕ :=
  let hits := (Finset.univ.filter (SparsePredecessor extra β A)).image Fin.val
  (insert d hits).min' (Finset.insert_nonempty _ _)

/-- A row-independent lag multiplier is always either one or `M`, and for `M ≠ 1` it equals
`M` if and only if the physical lag exceeds one and its preceding matrix falls strictly below
the edge-count threshold. No restriction on the rate `β` is needed for the equivalence.

Sources: derived here from Shojaie and Michailidis, doi:10.1093/bioinformatics/btq377, (7). -/
theorem lagFactor_eq_multiplier_iff (extra : ℕ) (β : ℝ) {M : ℝ} (hM : M ≠ 1)
    (A : Fin d → Matrix (Fin p) (Fin p) ℝ) (t : Fin d) :
    lagFactor extra β M A t = M ↔ SparsePredecessor extra β A t := by
  by_cases h : SparsePredecessor extra β A t <;> simp [lagFactor, h, Ne.symm hM]

/-- At false-negative rate zero, every lag factor is one for any lag matrices and any real `M`.

Sources: Shojaie and Michailidis, doi:10.1093/bioinformatics/btq377, §2.3 and Appendix A. -/
@[simp] theorem lagFactor_zero (extra : ℕ) (M : ℝ) (A : Fin d → Matrix (Fin p) (Fin p) ℝ)
    (t : Fin d) : lagFactor extra 0 M A t = 1 := by
  simp [lagFactor, SparsePredecessor, Nat.cast_nonneg]

/-- For any lag matrices and any real `β`, a nonnegative multiplier yields nonnegative factors
at every lag.

Sources: derived here from Shojaie and Michailidis, doi:10.1093/bioinformatics/btq377, (7). -/
theorem lagFactor_nonneg (extra : ℕ) (β : ℝ) {M : ℝ} (hM : 0 ≤ M)
    (A : Fin d → Matrix (Fin p) (Fin p) ℝ) (t : Fin d) : 0 ≤ lagFactor extra β M A t := by
  unfold lagFactor
  split
  · exact hM
  · exact zero_le_one

/-- For arbitrary real coefficient weights `w`, lag multipliers `ψ`, and tuning parameter `lam`,
the frozen row criterion is the mean squared terminal residual plus
`lam * ∑ t, ψ t * ∑ j, w t j * |θ t j|`, with the `d` lag designs aligned to this target.

Sources: Shojaie and Michailidis, doi:10.1093/bioinformatics/btq377, (7)–(8). -/
noncomputable def rowCriterion (D : Panel n p d) (i : Fin p) (lam : ℝ) (ψ : Fin d → ℝ)
    (w θ : Fin d → Fin p → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k, (D.response i k - ∑ t, ((D.design t).mulVec (θ t)) k) ^ 2 +
    lam * ∑ t, ψ t * WeightedLasso.penalty (w t) (θ t)

/-- At a candidate family `A`, target `i` has the normalized residual loss and weighted
absolute-value penalty of its row with factors computed from the preceding matrices of `A`
across all targets. Coefficient weights `w`, tuning `lam`, rate `β` and multiplier `M` are real.

Sources: Shojaie and Michailidis, doi:10.1093/bioinformatics/btq377, §2.3, (7). -/
noncomputable def objective (D : Panel n p d) (i : Fin p) (lam β M : ℝ)
    (w : Fin d → Fin p → ℝ) (A : Fin d → Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  rowCriterion D i lam (lagFactor D.extra β M A) w (fun t => A t i)

/-- At false-negative rate zero the target's objective equals the untruncated weighted lasso
criterion, with exactly the same design, weights and candidate. No sign assumptions are needed.

Sources: Shojaie and Michailidis, doi:10.1093/bioinformatics/btq377, (7)–(8) and Appendix A. -/
theorem objective_zero_rate (D : Panel n p d) (i : Fin p) (lam M : ℝ)
    (w : Fin d → Fin p → ℝ) (A : Fin d → Matrix (Fin p) (Fin p) ℝ) :
    objective D i lam 0 M w A = rowCriterion D i lam (fun _ => 1) w (fun t => A t i) := by
  simp [objective, rowCriterion]

/-- The target's coupled objective is nonnegative for nonnegative `lam`, `M` and all coordinate
weights, for any `β` and any candidate family of matrices.

Sources: derived here from Shojaie and Michailidis, doi:10.1093/bioinformatics/btq377, (7). -/
theorem objective_nonneg (D : Panel n p d) (i : Fin p) {lam M : ℝ} (β : ℝ)
    (hlam : 0 ≤ lam) (hM : 0 ≤ M) {w : Fin d → Fin p → ℝ} (hw : ∀ t j, 0 ≤ w t j)
    (A : Fin d → Matrix (Fin p) (Fin p) ℝ) : 0 ≤ objective D i lam β M w A := by
  apply add_nonneg
  · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · exact mul_nonneg hlam (Finset.sum_nonneg fun t _ => mul_nonneg (lagFactor_nonneg _ β hM A t)
      (WeightedLasso.penalty_nonneg (hw t) _))

/-- For a given state `A`, lag `t` and target `i`, freeze the multiplier at `A` and subtract
all other lags' current predictions from the response. The block loss at `v` is the residual
sum of squares divided by `n`, plus `lam * Ψ * ∑ j, w j * |v j|`, for real weights and tuning.

Sources: Shojaie and Michailidis, doi:10.1093/bioinformatics/btq377, §2.5, Algorithm 1. -/
noncomputable def blockObjective (D : Panel n p d) (i : Fin p) (lam β M : ℝ)
    (w : Fin p → ℝ) (A : Fin d → Matrix (Fin p) (Fin p) ℝ) (t : Fin d) (v : Fin p → ℝ) : ℝ :=
  let r := D.response i - ∑ s ∈ Finset.univ.erase t, (D.design s).mulVec (A s i)
  (n : ℝ)⁻¹ * rss (D.design t) r v + (lam * lagFactor D.extra β M A t) * WeightedLasso.penalty w v

/-- At a fixed state and lag the target's block objective is convex on the entire coefficient
space provided `lam`, `M` and all coordinate weights are nonnegative. This is not convexity of
the coupled criterion with a recomputed multiplier.

Sources: Shojaie and Michailidis, doi:10.1093/bioinformatics/btq377, §2.5, Lemma 2.1, proof. -/
theorem convexOn_blockObjective (D : Panel n p d) (i : Fin p) {lam M : ℝ} (β : ℝ)
    (hlam : 0 ≤ lam) (hM : 0 ≤ M) {w : Fin p → ℝ} (hw : ∀ j, 0 ≤ w j)
    (A : Fin d → Matrix (Fin p) (Fin p) ℝ) (t : Fin d) :
    ConvexOn ℝ Set.univ (blockObjective D i lam β M w A t) :=
  (ConvexOn.smul (inv_nonneg.mpr (Nat.cast_nonneg n)) (convexOn_rss (D.design t) _)).add
    (ConvexOn.smul (mul_nonneg hlam (lagFactor_nonneg _ β hM A t))
      (WeightedLasso.convexOn_penalty hw))

/-- With a fixed pilot row `a`, the finite adaptive weight is `max(1, 1/|a j|)` on its support.
At a zero entry this real formula evaluates to one by totalized inversion; the adaptive fit
*excludes* such coordinates from its feasible set rather than using that value to admit them.

Sources: Shojaie and Michailidis, doi:10.1093/bioinformatics/btq377, §2.1, following (3). -/
noncomputable def adaptiveWeight (a : ℝ) : ℝ := max 1 |a|⁻¹

/-- An ordered sweep from `A` to `B` updates all `d` lags from most recent to oldest. For every
lag `t` and target `i`, the new row belongs to its allowed set and minimizes the frozen block
objective there. Earlier blocks use the new coefficients `B`, later ones the old `A`. The set
and finite real weights are supplied per lag and target. No uniqueness is required.

Sources: Shojaie and Michailidis, doi:10.1093/bioinformatics/btq377, §2.5, Algorithm 1. -/
def IsSweep (D : Panel n p d) (lam β M : ℝ) (w : Fin d → Fin p → Fin p → ℝ)
    (allowed : Fin d → Fin p → Set (Fin p → ℝ)) (A B : Fin d → Matrix (Fin p) (Fin p) ℝ) : Prop :=
  ∀ t i, B t i ∈ allowed t i ∧ IsMinOn (blockObjective D i lam β M (w t i)
    (fun s => if s < t then B s else A s) t) (allowed t i) (B t i)

/-- An admissible weighted fit is a coefficientwise limit of ordered sweeps beginning at `start`.
The tuning is positive, `0 ≤ β < 1`, `M > 1`, and the finite coordinate weights are nonnegative.
Every updated row must minimize its frozen subproblem over `allowed`. This relation does not
assert convergence of every run or uniqueness of the limit.

Sources: Shojaie and Michailidis, doi:10.1093/bioinformatics/btq377, (7) and Algorithm 1;
the feasible sets allow infinite adaptive weights to be represented by coordinate exclusions. -/
def IsAdmissibleLimit (D : Panel n p d) (lam β M : ℝ) (w : Fin d → Fin p → Fin p → ℝ)
    (allowed : Fin d → Fin p → Set (Fin p → ℝ)) (start fit : Fin d → Matrix (Fin p) (Fin p) ℝ) :
    Prop :=
  0 < lam ∧ β ∈ Set.Ico 0 1 ∧ 1 < M ∧ (∀ t i j, 0 ≤ w t i j) ∧
    ∃ run : ℕ → Fin d → Matrix (Fin p) (Fin p) ℝ, run 0 = start ∧
      (∀ k, IsSweep D lam β M w allowed (run k) (run (k + 1))) ∧
      ∀ t i j, Filter.Tendsto (fun k => run k t i j) Filter.atTop (nhds (fit t i j))

/-- The truncating lasso estimator from `start` with finite nonnegative weights is any
coefficientwise limit of repeated complete ordered lag sweeps from that initial family. Each
sweep fits each target's row on the whole coefficient space by normalized least squares with
penalty `lam * Ψ * ∑ j, w j * |v j|`, recalculating `Ψ` from the preceding matrix of all targets.
Here `lam > 0`, `0 ≤ β < 1` and `M > 1`; all-one coordinate weights give the plain version.
It is not defined as a joint global minimizer.

Sources: Shojaie and Michailidis, doi:10.1093/bioinformatics/btq377, §2.3 (7), §2.5 Algorithm 1. -/
def IsEstimate (D : Panel n p d) (lam β M : ℝ) (w : Fin d → Fin p → Fin p → ℝ)
    (start fit : Fin d → Matrix (Fin p) (Fin p) ℝ) : Prop :=
  IsAdmissibleLimit D lam β M w (fun _ _ => Set.univ) start fit

/-- The adaptive truncating estimate uses a pilot minimizing the untruncated, unit-weight
criterion for every target at a positive pilot tuning. It is a sweep limit from `start` at
positive final tuning, `0 ≤ β < 1` and `M > 1`, with finite weights `max(1,1/|pilot|)` on
nonzero pilot coordinates and those with zero pilot constrained to stay zero.

Sources: Shojaie and Michailidis, doi:10.1093/bioinformatics/btq377, §§2.1–2.3 and Algorithm 1;
zero pilot coordinates implement the infinite reciprocal weight as a support constraint. -/
def IsAdaptiveEstimate (D : Panel n p d) (pilotLam lam β M : ℝ)
    (pilot start fit : Fin d → Matrix (Fin p) (Fin p) ℝ) : Prop :=
  0 < pilotLam ∧ (∀ i, IsMinOn (rowCriterion D i pilotLam (fun _ => 1) (fun _ _ => 1))
    Set.univ (fun t => pilot t i)) ∧
    IsAdmissibleLimit D lam β M (fun t i j => adaptiveWeight (pilot t i j))
      (fun t i => {v | ∀ j, pilot t i j = 0 → v j = 0}) start fit

/-- At zero false-negative rate, replacing one multiplier greater than one by any other gives
the very same adaptive estimate relation, for the same panel, pilot tuning, final tuning,
pilot, starting state and candidate limit. All sweeps use ordinary adaptive weights alone.

Sources: derived here from Shojaie and Michailidis, doi:10.1093/bioinformatics/btq377, (7)–(8)
and Algorithm 1, using the zero-rate specialization discussed in Appendix A. -/
theorem isAdaptiveEstimate_zero_rate_iff (D : Panel n p d) (pilotLam lam : ℝ) {M M' : ℝ}
    (hM : 1 < M) (hM' : 1 < M') (pilot start fit : Fin d → Matrix (Fin p) (Fin p) ℝ) :
    IsAdaptiveEstimate D pilotLam lam 0 M pilot start fit ↔
      IsAdaptiveEstimate D pilotLam lam 0 M' pilot start fit := by
  have block (i : Fin p) (w : Fin p → ℝ) (A : Fin d → Matrix (Fin p) (Fin p) ℝ) (t : Fin d) :
      blockObjective D i lam 0 M w A t = blockObjective D i lam 0 M' w A t := by
    funext v
    simp only [blockObjective, lagFactor_zero]
  simp only [IsAdaptiveEstimate, IsAdmissibleLimit, IsSweep, block, hM, hM']

/-- Every coordinate that vanishes in the initial ordinary lasso pilot vanishes in any adaptive
truncating estimate reached by the sweeps, even if its starting iterate had a nonzero entry.
The hypotheses are the adaptive fit conditions (positive pilot and final tuning, a unit-weight
pilot minimizer per target, `0 ≤ β < 1`, `M > 1`, and a convergent run of admissible sweeps).

Sources: derived here from Shojaie and Michailidis, doi:10.1093/bioinformatics/btq377, §2.1
and Algorithm 1, using the infinite-weight convention at a zero pilot coordinate. -/
theorem IsAdaptiveEstimate.zero_of_pilot_zero {D : Panel n p d} {pilotLam lam β M : ℝ}
    {pilot start fit : Fin d → Matrix (Fin p) (Fin p) ℝ}
    (hfit : IsAdaptiveEstimate D pilotLam lam β M pilot start fit) (t : Fin d) (i j : Fin p)
    (hzero : pilot t i j = 0) : fit t i j = 0 := by
  obtain ⟨_, _, _, _, _, _, run, _, hs, hlim⟩ := hfit
  apply tendsto_nhds_unique_of_forall ((hlim t i j).comp (Filter.tendsto_add_atTop_nat 1))
    (tendsto_const_nhds (x := (0 : ℝ)))
  exact fun k => (hs k t i).1 j hzero

end TruncatingGranger
