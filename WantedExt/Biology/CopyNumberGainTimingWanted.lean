/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Order.Compact

/-! # Linear-programming bounds on the timing of copy-number gains -/

@[expose] public section

namespace WantedExt.Biology.CopyNumberGainTimingWanted

open Convexity

/-- Copy counts by final mutation allele state and stage, regarded as real coefficients. -/
def historyMatrix {n K : ℕ} (A : Matrix (Fin n) (Fin (K + 1)) ℕ) :
    Matrix (Fin n) (Fin (K + 1)) ℝ := fun j k => A j k

/-- The column sums are the copy numbers present in the successive stages. -/
noncomputable def stageCopies {n K : ℕ} (A : Matrix (Fin n) (Fin (K + 1)) ℕ)
    (k : Fin (K + 1)) : ℝ := ∑ j, historyMatrix A j k

/-- Expected allele-state probabilities under a constant point-mutation rate per copy. -/
noncomputable def alleleStateProb {n K : ℕ} (A : Matrix (Fin n) (Fin (K + 1)) ℕ)
    (t : StdSimplex ℝ (Fin (K + 1))) (j : Fin n) : ℝ :=
  (historyMatrix A).mulVec t.weights j / dotProduct (stageCopies A) t.weights

/-- Normalized nonnegative durations satisfying the homogeneous timing constraints. -/
noncomputable def feasibleTimes {n K : ℕ} (A : Matrix (Fin n) (Fin (K + 1)) ℕ)
    (q : StdSimplex ℝ (Fin n)) : Set (StdSimplex ℝ (Fin (K + 1))) :=
  {t | Matrix.mulVec (fun j k => historyMatrix A j k - q.weights j * stageCopies A k)
    t.weights = 0}

/-- Timing bounds for a clonal somatic copy-number gain region under a constant mutation
rate per copy. For observed total/minor copy numbers `(N, N_b)`, instantiate the finite type
`H` with all compatible gain histories (deletions ignored), `K h` with their numbers of gains,
and `A h j k` with the number of stage-`k` copies whose mutations end in state `j`.
The embedding `multiplicity` lists the distinct possible multiplicities, with allele fraction
`((multiplicity j).val + 1) / N` for state `j`. The initial stage is diploid and the
last stage has total copy number `N`; stage durations are simplex weights. Their zeroth and
last coordinates are initiation and lead time, respectively.

The constant-rate spectrum satisfies `q = A t / (sᵀ t)` exactly when the homogeneous
constraints hold. Positive stage copy numbers ensure a positive denominator. When a history
matrix is square and invertible, reindexing its rows gives `t = c A⁻¹ q`, with `c = sᵀ t`
uniquely fixed by normalization. Each nonempty feasible history has an attained maximum for
every stage coordinate, in particular initiation and lead time. Maximizing across the finite
family gives an attained upper bound over compatible histories. Feasibility is required only
for histories contributing a maximum; at least one must be feasible. These bounds also apply
to singular matrices and ambiguous histories, without requiring timing identification.
A singular square matrix makes the spectrum map noninjective on the duration simplex.
Singularity or history ambiguity alone need not force multiple timings for every spectrum.

Estimation context: for mutant reads `m_i` at depth `d_i`, the detection-conditioned
log-likelihood is `∑ i, log ((∑ j, Pr(m_i | f_i = a_j) q_j) /
(1 - ∑ j, (1 - a_j)^d_i q_j))`, with purity-adjusted allele frequencies and binomial read
sampling. The source estimates `q` by EM, introduces equality-constraint slack for noise,
and bootstraps mutations for confidence intervals. These procedures do not assert global
EM convergence or exact confidence-interval coverage here.

Source: Z. Wang et al., "Evolving copy number gains promote tumor expansion and bolster
mutational diversification", Nature Communications (2024), Methods, "Allele state
distribution of SSNVs in an SCNA", Eq. (3), and "Estimating the upper bounds of SCNA timing",
Eqs. (4)–(9) and the linear program. https://doi.org/10.1038/s41467-024-46414-5;
PMCID PMC10918155. -/
public theorem_wanted copyNumberGainTiming_bounds (N n : ℕ)
    (multiplicity : Fin n ↪ Fin N) (H : Type*) [Fintype H]
    (K : H → ℕ) (A : (h : H) → Matrix (Fin n) (Fin (K h + 1)) ℕ)
    (q : StdSimplex ℝ (Fin n))
    (hcopies : ∀ h k, 0 < stageCopies (A h) k)
    (hdiploid : ∀ h, stageCopies (A h) 0 = 2)
    (hfinal : ∀ h, stageCopies (A h) (Fin.last (K h)) = N)
    (hfeasible : ∃ h, (feasibleTimes (A h) q).Nonempty) :
    (∀ (h : H) (t : StdSimplex ℝ (Fin (K h + 1))),
      0 < dotProduct (stageCopies (A h)) t.weights ∧
      ((q.weights : Fin n → ℝ) = alleleStateProb (A h) t ↔
        t ∈ feasibleTimes (A h) q)) ∧
    (∀ (h : H) (t : StdSimplex ℝ (Fin (K h + 1))),
      t ∈ feasibleTimes (A h) q → ∀ e : Fin n ≃ Fin (K h + 1),
      let B : Matrix (Fin (K h + 1)) (Fin (K h + 1)) ℝ :=
        fun j k => historyMatrix (A h) (e.symm j) k
      let v := B⁻¹.mulVec (fun j => q.weights (e.symm j))
      let c := dotProduct (stageCopies (A h)) t.weights
      IsUnit B.det →
        (t.weights : Fin (K h + 1) → ℝ) = c • v ∧
        c = (∑ k, v k)⁻¹ ∧
        ∀ u ∈ feasibleTimes (A h) q, u = t) ∧
    (∀ (h : H) (e : Fin n ≃ Fin (K h + 1)),
      let B : Matrix (Fin (K h + 1)) (Fin (K h + 1)) ℝ :=
        fun j k => historyMatrix (A h) (e.symm j) k
      B.det = 0 → ¬Function.Injective (alleleStateProb (A h))) ∧
    (∀ (h : H), (feasibleTimes (A h) q).Nonempty → ∀ k : Fin (K h + 1),
      ∃ t ∈ feasibleTimes (A h) q,
        IsGreatest ((fun u => u.weights k) '' feasibleTimes (A h) q) (t.weights k)) ∧
    (∀ endpoint : (h : H) → Fin (K h + 1),
      ∃ (h : H) (t : StdSimplex ℝ (Fin (K h + 1))),
        t ∈ feasibleTimes (A h) q ∧
        IsGreatest {x : ℝ | ∃ (h' : H) (u : StdSimplex ℝ (Fin (K h' + 1))),
          u ∈ feasibleTimes (A h') q ∧ x = u.weights (endpoint h')}
          (t.weights (endpoint h)))

end WantedExt.Biology.CopyNumberGainTimingWanted
