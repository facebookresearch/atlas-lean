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

`IsAdmissibleLimit` describes limits of ordered sweeps of Algorithm 1. `IsEstimate` additionally
requires a fixed point of the frozen-multiplier sweep at the limit. This is not stationarity of
the coupled objective (7): perturbing an earlier lag can lower it by changing a later penalty,
even at a sweep fixed point. Conversely, convergence alone need not give a sweep fixed point.
`convexOn_blockObjective` concerns the frozen subproblem only. `IsSweep.lag_eq_zero_of_score_lt`
forces an entire updated lag to vanish; a finite multiplier alone does not. The data are realized
observations, with no distributional assumption needed for these deterministic statements.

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

open scoped Classical in
/-- The fitted order is the largest physical lag (`t.val + 1`) with a nonzero fitted matrix.
It is zero if all matrices vanish or there are no modeled lags; it measures support, not a
threshold crossing.

Sources: Shojaie and Michailidis, doi:10.1093/bioinformatics/btq377, §2.3 and Appendix A
(order of the fitted VAR). -/
noncomputable def fittedOrder (A : Fin d → Matrix (Fin p) (Fin p) ℝ) : ℕ :=
  Finset.univ.sup fun t => if A t = 0 then 0 else t.val + 1

/-- For any family of fitted lag matrices and any natural cutoff `k`, its fitted order is at
most `k` exactly when every matrix at a physical lag greater than `k` vanishes.

Sources: derived here from Shojaie and Michailidis, doi:10.1093/bioinformatics/btq377, §2.3. -/
theorem fittedOrder_le_iff (A : Fin d → Matrix (Fin p) (Fin p) ℝ) (k : ℕ) :
    fittedOrder A ≤ k ↔ ∀ t : Fin d, k < t.val + 1 → A t = 0 := by
  classical
  simp only [fittedOrder, Finset.sup_le_iff, Finset.mem_univ, true_implies]
  constructor
  · intro h t ht
    by_contra hn
    exact ht.not_ge (by simpa [hn] using h t)
  · intro h t
    by_cases hz : A t = 0
    · simp [hz]
    · simpa [hz] using le_of_not_gt (fun ht => hz (h t ht))

/-- For `M ≠ 1`, the lag multiplier equals `M` if and only if the physical lag exceeds one and
its preceding matrix falls strictly below the edge-count threshold. No sign or range assumption
on the rate `β` is needed for the equivalence.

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

/-- At lag `t` the partial response is the terminal response of `i` minus the predictions of
all modeled lags other than `t`, using their current coefficients in `A`.

Sources: Shojaie and Michailidis, doi:10.1093/bioinformatics/btq377, Algorithm 1, step 1.2. -/
noncomputable def partialResponse (D : Panel n p d) (i : Fin p)
    (A : Fin d → Matrix (Fin p) (Fin p) ℝ) (t : Fin d) : Fin n → ℝ :=
  D.response i - ∑ s ∈ Finset.univ.erase t, (D.design s).mulVec (A s i)

/-- For a given state `A`, lag `t` and target `i`, freeze the multiplier at `A` and subtract
all other lags' current predictions from the response. The block loss at `v` is the residual
sum of squares divided by `n`, plus `lam * Ψ * ∑ j, w j * |v j|`, for real weights and tuning.

Sources: Shojaie and Michailidis, doi:10.1093/bioinformatics/btq377, §2.5, Algorithm 1. -/
noncomputable def blockObjective (D : Panel n p d) (i : Fin p) (lam β M : ℝ)
    (w : Fin p → ℝ) (A : Fin d → Matrix (Fin p) (Fin p) ℝ) (t : Fin d) (v : Fin p → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * rss (D.design t) (partialResponse D i A t) v +
    (lam * lagFactor D.extra β M A t) * WeightedLasso.penalty w v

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

open Matrix in
/-- At a lag with a sparse predecessor, let `r` be the partial response for target `i` and
`X` its lag design. If `|(2/n)(Xᵀr)ⱼ| < lam * M * wⱼ` for every coordinate, then the zero row
has strictly smaller frozen block objective than every nonzero row. No rank condition is needed.

Sources: derived here from Shojaie and Michailidis, doi:10.1093/bioinformatics/btq377,
Algorithm 1 and the weighted lasso score comparison in Appendix A. -/
theorem blockObjective_zero_lt_of_score_lt (D : Panel n p d) (i : Fin p) (lam β M : ℝ)
    (w : Fin p → ℝ) (A : Fin d → Matrix (Fin p) (Fin p) ℝ) (t : Fin d)
    (htr : SparsePredecessor D.extra β A t)
    (hscore : ∀ j, |2 * (n : ℝ)⁻¹ * ((D.design t).transpose.mulVec (partialResponse D i A t)) j| <
      lam * M * w j) {v : Fin p → ℝ} (hv : v ≠ 0) :
    blockObjective D i lam β M w A t 0 < blockObjective D i lam β M w A t v := by
  let X := D.design t
  let r := partialResponse D i A t
  let c := (n : ℝ)⁻¹
  let g := X.transpose.mulVec r
  have hpair := WeightedLasso.sum_mul_lt_scaled_penalty (g := fun j => 2 * c * g j) hscore hv
  have hsum : (∑ j, v j * (2 * c * g j)) = (2 * c) * dotProduct v g := by
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum] at hpair
  have hquad : 0 ≤ c * dotProduct (X.mulVec v) (X.mulVec v) :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  have expand := rss_add X r 0 v
  simp only [zero_add, mulVec_zero, sub_zero] at expand
  have hf : lagFactor D.extra β M A t = M := by simp [lagFactor, htr]
  have hzero : WeightedLasso.penalty w 0 = 0 := by simp [WeightedLasso.penalty]
  change c * rss X r 0 + (lam * _) * _ < c * rss X r v + (lam * _) * _
  rw [hf, hzero, mul_zero, add_zero, expand]
  change c * rss X r 0 < c * (rss X r 0 - 2 * dotProduct v g + _) + _
  linarith only [hpair, hquad]

/-- For a real pilot coefficient `a ≠ 0`, its finite adaptive weight is `max(1, 1/|a|)`.
At `a = 0` this real formula evaluates to one by totalized inversion; the adaptive fit
*excludes* such coordinates from its feasible set; the finite value there is not a penalty for
nonzero coefficients.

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

/-- A lag update in an ordered sweep is identically zero if zero is feasible for each target,
the updated predecessor triggers truncation, and every normalized absolute column score against
its current partial response is strictly below `lam * M * w`. Scores and the trigger are
evaluated at the mixed state: new earlier lags and old later lags. Thus this is a finite,
data-dependent sufficient bound on the multiplier, not a universal claim about large `M`.

Sources: derived here from Shojaie and Michailidis, doi:10.1093/bioinformatics/btq377,
Algorithm 1 and Appendix A. -/
theorem IsSweep.lag_eq_zero_of_score_lt {D : Panel n p d} {lam β M : ℝ}
    {w : Fin d → Fin p → Fin p → ℝ} {allowed : Fin d → Fin p → Set (Fin p → ℝ)}
    {A B : Fin d → Matrix (Fin p) (Fin p) ℝ} (hs : IsSweep D lam β M w allowed A B)
    (t : Fin d) (hzero : ∀ i, 0 ∈ allowed t i) :
    let C := fun s => if s < t then B s else A s
    SparsePredecessor D.extra β C t →
      (∀ i j, |2 * (n : ℝ)⁻¹ * ((D.design t).transpose.mulVec (partialResponse D i C t)) j| <
        lam * M * w t i j) → B t = 0 := by
  intro C htr hscore
  funext i j
  have hz : B t i = 0 := by
    by_contra hv
    exact ((hs t i).2 (hzero i)).not_gt
      (blockObjective_zero_lt_of_score_lt D i lam β M (w t i) C t htr (hscore i) hv)
  exact congrFun hz j

/-- An ordered sweep can leave `fit` unchanged if every target row is feasible and minimizes
its own weighted lasso block with the multiplier held fixed at the value computed from `fit`.
This is a fixed point of the update relation, not a first-order stationarity condition for
the discontinuous coupled objective (7), where changing a row can change another lag's penalty.

Sources: derived from the block updates of Shojaie and Michailidis,
doi:10.1093/bioinformatics/btq377, Algorithm 1. -/
def IsSweepFixedPoint (D : Panel n p d) (lam β M : ℝ) (w : Fin d → Fin p → Fin p → ℝ)
    (allowed : Fin d → Fin p → Set (Fin p → ℝ)) (fit : Fin d → Matrix (Fin p) (Fin p) ℝ) : Prop :=
  IsSweep D lam β M w allowed fit fit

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
coefficientwise limit of repeated complete ordered lag sweeps from that initial family that is
also fixed by a sweep evaluated at the limit. Each sweep fits each target's row by least squares
on the whole coefficient space with
penalty `lam * Ψ * ∑ j, w j * |v j|`, recalculating `Ψ` from the preceding matrix of all targets.
Here `lam > 0`, `0 ≤ β < 1` and `M > 1`; all-one coordinate weights give the plain version.
This algorithmic condition does not require first-order stationarity or joint global optimality.

Sources: Shojaie and Michailidis, doi:10.1093/bioinformatics/btq377, §2.3 (7), §2.5 Algorithm 1. -/
def IsEstimate (D : Panel n p d) (lam β M : ℝ) (w : Fin d → Fin p → Fin p → ℝ)
    (start fit : Fin d → Matrix (Fin p) (Fin p) ℝ) : Prop :=
  IsAdmissibleLimit D lam β M w (fun _ _ => Set.univ) start fit ∧
    IsSweepFixedPoint D lam β M w (fun _ _ => Set.univ) fit

/-- The adaptive truncating estimate uses a pilot minimizing the untruncated, unit-weight
criterion for every target at a positive pilot tuning. It is a sweep limit from `start` at
positive final tuning, `0 ≤ β < 1` and `M > 1`, fixed by a sweep on the pilot support.
The finite weights are `max(1,1/|pilot|)` on nonzero pilot coordinates and coordinates with
zero pilot are constrained to stay zero.

Sources: Shojaie and Michailidis, doi:10.1093/bioinformatics/btq377, §§2.1–2.3 and Algorithm 1;
zero pilot coordinates implement the infinite reciprocal weight as a support constraint. -/
def IsAdaptiveEstimate (D : Panel n p d) (pilotLam lam β M : ℝ)
    (pilot start fit : Fin d → Matrix (Fin p) (Fin p) ℝ) : Prop :=
  let w := fun t i j => adaptiveWeight (pilot t i j)
  let support := fun t i => {v : Fin p → ℝ | ∀ j, pilot t i j = 0 → v j = 0}
  0 < pilotLam ∧ (∀ i, IsMinOn (rowCriterion D i pilotLam (fun _ => 1) (fun _ _ => 1))
    Set.univ (fun t => pilot t i)) ∧
    IsAdmissibleLimit D lam β M w support start fit ∧ IsSweepFixedPoint D lam β M w support fit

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
  simp only [IsAdaptiveEstimate, IsAdmissibleLimit, IsSweepFixedPoint, IsSweep, block, hM, hM']

/-- Every coordinate that vanishes in the initial ordinary lasso pilot vanishes in any adaptive
truncating estimate, even if its starting iterate had a nonzero entry. The adaptive fit uses
positive pilot and final tuning, a unit-weight pilot minimizer per target, `0 ≤ β < 1`, `M > 1`,
and a convergent sequence of admissible sweeps whose limit is itself fixed by a sweep.

Sources: derived here from Shojaie and Michailidis, doi:10.1093/bioinformatics/btq377, §2.1
and Algorithm 1, using the infinite-weight convention at a zero pilot coordinate. -/
theorem IsAdaptiveEstimate.zero_of_pilot_zero {D : Panel n p d} {pilotLam lam β M : ℝ}
    {pilot start fit : Fin d → Matrix (Fin p) (Fin p) ℝ}
    (hfit : IsAdaptiveEstimate D pilotLam lam β M pilot start fit) (t : Fin d) (i j : Fin p)
    (hzero : pilot t i j = 0) : fit t i j = 0 :=
  (hfit.2.2.2 t i).1 j hzero

end TruncatingGranger
