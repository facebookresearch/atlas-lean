/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.EntryDeletionNeumannSeries
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Edge deletion in the discrete-time networked SIR model

The discrete-time mean-field networked SIR (D-SIR) model of Yi, Shan, Paré and Johansson evolves
the infection and removal probabilities `x(t), r(t) ∈ [0, 1]ⁿ` of the nodes by

  `x(t + 1) = x(t) + (I - X(t) - R(t)) B x(t) - D x(t)`,  `r(t + 1) = r(t) + D x(t)`,

where `B i j` is the infection rate of the edge `(j, i)` from node `j` to node `i`, `D` is the
diagonal matrix of healing rates and `X(t)`, `R(t)` are the diagonal matrices of `x(t)`, `r(t)`.
Deleting a set `P` of edges replaces `B` by `B₋ₚ`, which has `B i j = 0` for `(j, i) ∈ P`. With
`M₋ₚ = I - D + (I - X(0) - R(0)) B₋ₚ`, `m = x + r` and `m*ᵢ = supₜ mᵢ(t)`, the number of new
infections is `σ(P) = ‖m* - m(0)‖₁` and its bound is
`σ̂(P) = 𝟙ᵀ (M₋ₚ + D - I) (I - M₋ₚ)⁻¹ x(0)`.

Except `step_eq_self_iff`, the results assume feasible parameters (`IsFeasible`): nonnegative
infection rates with every row sum `∑ j, B i j ≤ 1`, healing rates in `[0, 1]`, and nonnegative
initial probabilities with `x(0) + r(0) ≤ 1`. Matrix norms are the `L∞` operator norm (largest
absolute row sum), and vector norms are the sup norm.

## Main results

* `isFeasible_trajectory`, `monotone_cumulative`: the states stay feasible and `m` does not
  decrease.
* `infected_le_pow_mulVec`: `x(t) ≤ M ^ t x(0)` entrywise for `M = M₋∅`.
* `newInfections_le_infectionBound`: `σ ≤ σ̂` when `‖M‖ < 1`.
* `infectionBound_deleteEdges`: `P ↦ σ̂(P)` is non-increasing and supermodular when
  `‖M₋∅‖ < 1`.
* `norm_transitionMatrix_le`, `norm_infected_le`: for a nonempty node set, if
  `(1 - xᵢ(0) - rᵢ(0)) ∑ⱼ Bᵢⱼ ≤ Dᵢ - ε` for every node, then `‖M‖ ≤ 1 - ε` and
  `‖x(t)‖ ≤ (1 - ε) ^ t ‖x(0)‖`.
* `step_eq_self_iff`: if every healing rate is positive, the fixed points of the step map are
  exactly the states with no infection.
* `supermodular_upper_bound`: for a nonempty node set and a candidate set `Q` of deletable edges,
  the bound, its monotonicity and supermodularity when `‖M₋ₚ‖ < 1` for every `P ⊆ Q`, and, for
  `ε > 0`, the three consequences of the row-sum condition alone for every set of deleted edges.

## References

* Y. Yi, L. Shan, P. E. Paré and K. H. Johansson, *Edge Deletion Algorithms for Minimizing
  Spread in SIR Epidemic Models*, arXiv:2011.11087v1 (2020), Sections 3–5 and Appendix A;
  SIAM J. Control Optim. 60 (2022), S246–S273.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.DiscreteNetworkSIREdgeDeletion

open Matrix MetaMathlibExt.SetFunction Filter Topology
open scoped Matrix.Norms.Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Edge-deleted infection-rate matrix.** For a set `P` of directed edges, where the pair
`(j, i)` is the edge from node `j` to node `i` with rate `B i j`, `deleteEdges B P` is the
matrix `B₋ₚ` whose `(i, j)` entry is `0` if `(j, i) ∈ P` and `B i j` otherwise.

Source: Y. Yi, L. Shan, P. E. Paré and K. H. Johansson, *Edge Deletion Algorithms for
Minimizing Spread in SIR Epidemic Models*, arXiv:2011.11087v1 (2020), Section 5, definition of
`B₋ₚ` before Theorem 5.1. -/
noncomputable def deleteEdges (B : Matrix n n ℝ) (P : Set (n × n)) : Matrix n n ℝ :=
  B.deleteEntries (fun i j => (j, i)) P

/-- **One step of the D-SIR model.** For infection rates `B` and healing rates `D`, the state
`(x, r)` of infection and removal probabilities is sent to `(x', r')` with
`x' i = x i + (1 - x i - r i) * (B *ᵥ x) i - D i * x i` and `r' i = r i + D i * x i`.

Source: Y. Yi, L. Shan, P. E. Paré and K. H. Johansson, *Edge Deletion Algorithms for
Minimizing Spread in SIR Epidemic Models*, arXiv:2011.11087v1 (2020), Section 3, equations (3)
and (4). -/
def step (B : Matrix n n ℝ) (D : n → ℝ) (s : (n → ℝ) × (n → ℝ)) : (n → ℝ) × (n → ℝ) :=
  (fun i => s.1 i + (1 - s.1 i - s.2 i) * (B *ᵥ s.1) i - D i * s.1 i,
    fun i => s.2 i + D i * s.1 i)

/-- **D-SIR trajectory.** `trajectory B D x₀ r₀ t` is the state `(x(t), r(t))` obtained from
the initial state `(x₀, r₀)` by `t` applications of `step B D`.

Source: Y. Yi, L. Shan, P. E. Paré and K. H. Johansson, *Edge Deletion Algorithms for
Minimizing Spread in SIR Epidemic Models*, arXiv:2011.11087v1 (2020), Section 3, equations (3)
and (4). -/
def trajectory (B : Matrix n n ℝ) (D x₀ r₀ : n → ℝ) (t : ℕ) : (n → ℝ) × (n → ℝ) :=
  (step B D)^[t] (x₀, r₀)

/-- **Transition matrix of the linearized infection step.** For infection rates `B`, healing
rates `D` and an initial state `(x₀, r₀)`, `transitionMatrix B D x₀ r₀` is
`1 - diagonal D + diagonal (fun i ↦ 1 - x₀ i - r₀ i) * B`, the matrix `M₋ₚ` when `B = B₋ₚ`.

Source: Y. Yi, L. Shan, P. E. Paré and K. H. Johansson, *Edge Deletion Algorithms for
Minimizing Spread in SIR Epidemic Models*, arXiv:2011.11087v1 (2020), Section 5, definition of
`M₋ₚ` before Theorem 5.1. -/
def transitionMatrix (B : Matrix n n ℝ) (D x₀ r₀ : n → ℝ) : Matrix n n ℝ :=
  1 - diagonal D + diagonal (fun i => 1 - x₀ i - r₀ i) * B

/-- **Number of new infections.** With `m i t = x i(t) + r i(t)` along
`trajectory B D x₀ r₀`, `newInfections B D x₀ r₀ = ∑ i, |(⨆ t, m i t) - (x₀ i + r₀ i)|`, the
`ℓ¹` norm of `m* - m(0)`. Here `⨆` is the real supremum, which Mathlib sets to `0` for a set
with no upper bound.

Source: Y. Yi, L. Shan, P. E. Paré and K. H. Johansson, *Edge Deletion Algorithms for
Minimizing Spread in SIR Epidemic Models*, arXiv:2011.11087v1 (2020), Section 3 (definition of
`m` and `m*`) and Section 4, Problem 1, equation (7) (`σ(P) = ‖m* - m(0)‖₁`). -/
noncomputable def newInfections (B : Matrix n n ℝ) (D x₀ r₀ : n → ℝ) : ℝ :=
  ∑ i, |(⨆ t, ((trajectory B D x₀ r₀ t).1 i + (trajectory B D x₀ r₀ t).2 i)) - (x₀ i + r₀ i)|

/-- **Infection bound.** With `M = transitionMatrix B D x₀ r₀`,
`infectionBound B D x₀ r₀ = ∑ i, (((M + diagonal D - 1) * (1 - M)⁻¹) *ᵥ x₀) i`, that is
`𝟙ᵀ (M + D - I) (I - M)⁻¹ x(0)`; `⁻¹` is Mathlib's matrix inverse, which is `0` for a singular
matrix.

Source: Y. Yi, L. Shan, P. E. Paré and K. H. Johansson, *Edge Deletion Algorithms for
Minimizing Spread in SIR Epidemic Models*, arXiv:2011.11087v1 (2020), Section 5, Theorem 5.1,
equation (9). -/
noncomputable def infectionBound (B : Matrix n n ℝ) (D x₀ r₀ : n → ℝ) : ℝ :=
  ∑ i, (((transitionMatrix B D x₀ r₀ + diagonal D - 1) *
    (1 - transitionMatrix B D x₀ r₀)⁻¹) *ᵥ x₀) i

/-- **Feasible D-SIR parameters.** `IsFeasible B D x₀ r₀` states that every `B i j ≥ 0`, every
row sum `∑ j, B i j ≤ 1`, every `0 ≤ D i ≤ 1`, every `x₀ i ≥ 0` and `r₀ i ≥ 0`, and every
`x₀ i + r₀ i ≤ 1`.

Source: Y. Yi, L. Shan, P. E. Paré and K. H. Johansson, *Edge Deletion Algorithms for
Minimizing Spread in SIR Epidemic Models*, arXiv:2011.11087v1 (2020), Section 3 (conditions on
the healing rates `Dᵢ` and the row sums `∑ⱼ Bᵢⱼ`) and Section 4, Problem 1 (initial states in
`[0, 1]ⁿ` with `x(0) + r(0) ∈ [0, 1]ⁿ`). -/
structure IsFeasible (B : Matrix n n ℝ) (D x₀ r₀ : n → ℝ) : Prop where
  rate_nonneg : ∀ i j, 0 ≤ B i j
  rate_sum_le : ∀ i, ∑ j, B i j ≤ 1
  heal_nonneg : ∀ i, 0 ≤ D i
  heal_le : ∀ i, D i ≤ 1
  infected_nonneg : ∀ i, 0 ≤ x₀ i
  removed_nonneg : ∀ i, 0 ≤ r₀ i
  total_le : ∀ i, x₀ i + r₀ i ≤ 1

variable {B : Matrix n n ℝ} {D x₀ r₀ : n → ℝ}

omit [DecidableEq n] in
private theorem mulVec_apply_eq (K : Matrix n n ℝ) (v : n → ℝ) (i : n) :
    (K *ᵥ v) i = ∑ j, K i j * v j := rfl

omit [DecidableEq n] in
private theorem mulVec_mono {K : Matrix n n ℝ} (hK : ∀ i j, 0 ≤ K i j) {u v : n → ℝ}
    (huv : ∀ i, u i ≤ v i) (i : n) : (K *ᵥ u) i ≤ (K *ᵥ v) i := by
  rw [mulVec_apply_eq, mulVec_apply_eq]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (huv j) (hK i j)

private theorem pow_apply_nonneg {K : Matrix n n ℝ} (hK : ∀ i j, 0 ≤ K i j) (k : ℕ) :
    ∀ i j, 0 ≤ (K ^ k) i j := by
  induction k with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (hK l j)

omit [DecidableEq n] in
/-- **Edge deletion keeps the parameters feasible.** If `IsFeasible B D x₀ r₀` (nonnegative
rates with row sums at most `1`, healing rates in `[0, 1]`, nonnegative initial probabilities
with `x₀ + r₀ ≤ 1`), then `IsFeasible (deleteEdges B P) D x₀ r₀` for every set `P` of edges.

Source: Y. Yi, L. Shan, P. E. Paré and K. H. Johansson, arXiv:2011.11087v1 (2020), Section 4,
Problem 1 and Section 5, definition of `B₋ₚ` (deleting edges sets rates to `0`). -/
theorem IsFeasible.deleteEdges (h : IsFeasible B D x₀ r₀) (P : Set (n × n)) :
    IsFeasible (deleteEdges B P) D x₀ r₀ := by
  have hle : ∀ i j, (DiscreteNetworkSIREdgeDeletion.deleteEdges B P) i j ≤ B i j := fun i j => by
    by_cases hP : (j, i) ∈ P
    · simp [DiscreteNetworkSIREdgeDeletion.deleteEdges, deleteEntries, hP, h.rate_nonneg i j]
    · simp [DiscreteNetworkSIREdgeDeletion.deleteEdges, deleteEntries, hP]
  have h0 : ∀ i j, 0 ≤ (DiscreteNetworkSIREdgeDeletion.deleteEdges B P) i j := fun i j => by
    by_cases hP : (j, i) ∈ P
    · simp [DiscreteNetworkSIREdgeDeletion.deleteEdges, deleteEntries, hP]
    · simp [DiscreteNetworkSIREdgeDeletion.deleteEdges, deleteEntries, hP, h.rate_nonneg i j]
  exact ⟨h0, fun i => (Finset.sum_le_sum fun j _ => hle i j).trans (h.rate_sum_le i),
    h.heal_nonneg, h.heal_le, h.infected_nonneg, h.removed_nonneg, h.total_le⟩

omit [DecidableEq n] in
private theorem step_feasible {x r : n → ℝ} (h : IsFeasible B D x r) :
    IsFeasible B D (step B D (x, r)).1 (step B D (x, r)).2 ∧
      ∀ i, x i + r i ≤ (step B D (x, r)).1 i + (step B D (x, r)).2 i := by
  have hx1 : ∀ j, x j ≤ 1 := fun j => by linarith [h.total_le j, h.removed_nonneg j]
  have hBx0 : ∀ i, 0 ≤ (B *ᵥ x) i := fun i => by
    rw [mulVec_apply_eq]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (h.rate_nonneg i j) (h.infected_nonneg j)
  have hBx1 : ∀ i, (B *ᵥ x) i ≤ 1 := fun i => by
    rw [mulVec_apply_eq]
    exact (Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (h.rate_nonneg i j) (hx1 j)).trans
      (h.rate_sum_le i)
  have hs : ∀ i, 0 ≤ 1 - x i - r i := fun i => by linarith [h.total_le i]
  refine ⟨⟨h.rate_nonneg, h.rate_sum_le, h.heal_nonneg, h.heal_le, fun i => ?_, fun i => ?_,
    fun i => ?_⟩, fun i => ?_⟩
  · simp only [step]
    nlinarith [mul_nonneg (hs i) (hBx0 i), h.heal_le i, h.infected_nonneg i,
      mul_nonneg (sub_nonneg.2 (h.heal_le i)) (h.infected_nonneg i)]
  · simp only [step]
    nlinarith [mul_nonneg (h.heal_nonneg i) (h.infected_nonneg i), h.removed_nonneg i]
  · simp only [step]
    nlinarith [mul_le_mul_of_nonneg_left (hBx1 i) (hs i)]
  · simp only [step]
    nlinarith [mul_nonneg (hs i) (hBx0 i)]

omit [DecidableEq n] in
private theorem trajectory_succ (t : ℕ) :
    trajectory B D x₀ r₀ (t + 1) = step B D (trajectory B D x₀ r₀ t) :=
  Function.iterate_succ_apply' _ _ _

omit [DecidableEq n] in
/-- **Feasible states stay feasible.** If `IsFeasible B D x₀ r₀` (nonnegative rates with row
sums at most `1`, healing rates in `[0, 1]`, nonnegative initial probabilities with
`x₀ + r₀ ≤ 1`), then for every time `t` the state `(x(t), r(t)) = trajectory B D x₀ r₀ t`
satisfies `IsFeasible B D (x(t)) (r(t))`; in particular `x(t), r(t) ≥ 0` and
`x(t) + r(t) ≤ 1` entrywise.

Source: Y. Yi, L. Shan, P. E. Paré and K. H. Johansson, arXiv:2011.11087v1 (2020), Section 3,
the statement that `m(t)` stays in `[0, 1]ⁿ` under `Dᵢ < 1` and `∑ⱼ Bᵢⱼ < 1`. -/
theorem isFeasible_trajectory (h : IsFeasible B D x₀ r₀) (t : ℕ) :
    IsFeasible B D (trajectory B D x₀ r₀ t).1 (trajectory B D x₀ r₀ t).2 := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [trajectory_succ]
    exact (step_feasible ih).1

omit [DecidableEq n] in
/-- **Cumulative infections do not decrease.** If `IsFeasible B D x₀ r₀` (nonnegative rates
with row sums at most `1`, healing rates in `[0, 1]`, nonnegative initial probabilities with
`x₀ + r₀ ≤ 1`), then for every node `i` the map `t ↦ x i(t) + r i(t)` along
`trajectory B D x₀ r₀` is monotone.

Source: Y. Yi, L. Shan, P. E. Paré and K. H. Johansson, arXiv:2011.11087v1 (2020), Section 5,
proof of Theorem 5.1 (the entries of `X + R` are non-decreasing in time). -/
theorem monotone_cumulative (h : IsFeasible B D x₀ r₀) (i : n) :
    Monotone fun t => (trajectory B D x₀ r₀ t).1 i + (trajectory B D x₀ r₀ t).2 i := by
  refine monotone_nat_of_le_succ fun t => ?_
  have := (step_feasible (isFeasible_trajectory h t)).2 i
  rw [trajectory_succ]
  exact this

private theorem transitionMatrix_mulVec (v : n → ℝ) (i : n) :
    (transitionMatrix B D x₀ r₀ *ᵥ v) i = v i - D i * v i + (1 - x₀ i - r₀ i) * (B *ᵥ v) i := by
  simp only [transitionMatrix, add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec,
    Pi.add_apply, Pi.sub_apply, mulVec_diagonal]

private theorem transitionMatrix_apply (i j : n) :
    transitionMatrix B D x₀ r₀ i j =
      (if i = j then 1 - D i else 0) + (1 - x₀ i - r₀ i) * B i j := by
  simp only [transitionMatrix, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
    diagonal_apply, diagonal_mul]
  split_ifs <;> ring

private theorem transitionMatrix_nonneg (h : IsFeasible B D x₀ r₀) (i j : n) :
    0 ≤ transitionMatrix B D x₀ r₀ i j := by
  rw [transitionMatrix_apply]
  have hk : 0 ≤ 1 - x₀ i - r₀ i := by linarith [h.total_le i]
  have := mul_nonneg hk (h.rate_nonneg i j)
  split_ifs <;> linarith [h.heal_le i]

/-- **Infections are dominated by the linearized iteration.** If `IsFeasible B D x₀ r₀`
(nonnegative rates with row sums at most `1`, healing rates in `[0, 1]`, nonnegative initial
probabilities with `x₀ + r₀ ≤ 1`) and `M = transitionMatrix B D x₀ r₀`, then
`x i(t) ≤ (M ^ t *ᵥ x₀) i` for every time `t` and node `i`.

Source: Y. Yi, L. Shan, P. E. Paré and K. H. Johansson, arXiv:2011.11087v1 (2020), Section 5,
proof of Theorem 5.1, inequality (10). -/
theorem infected_le_pow_mulVec (h : IsFeasible B D x₀ r₀) (t : ℕ) (i : n) :
    (trajectory B D x₀ r₀ t).1 i ≤ (transitionMatrix B D x₀ r₀ ^ t *ᵥ x₀) i := by
  induction t generalizing i with
  | zero => simp [trajectory]
  | succ t ih =>
    have hf := isFeasible_trajectory h t
    have hm : x₀ i + r₀ i ≤ (trajectory B D x₀ r₀ t).1 i + (trajectory B D x₀ r₀ t).2 i :=
      monotone_cumulative h i (Nat.zero_le t)
    have hBx : 0 ≤ (B *ᵥ (trajectory B D x₀ r₀ t).1) i := by
      rw [mulVec_apply_eq]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (h.rate_nonneg i j) (hf.infected_nonneg j)
    rw [trajectory_succ, pow_succ', ← mulVec_mulVec]
    calc (step B D (trajectory B D x₀ r₀ t)).1 i
        ≤ (transitionMatrix B D x₀ r₀ *ᵥ (trajectory B D x₀ r₀ t).1) i := by
          rw [transitionMatrix_mulVec]
          simp only [step]
          nlinarith [mul_le_mul_of_nonneg_right (show 1 - (trajectory B D x₀ r₀ t).1 i -
            (trajectory B D x₀ r₀ t).2 i ≤ 1 - x₀ i - r₀ i by linarith) hBx]
      _ ≤ _ := mulVec_mono (transitionMatrix_nonneg h) ih i

private theorem transitionMatrix_add_diagonal_sub_one :
    transitionMatrix B D x₀ r₀ + diagonal D - 1 = diagonal (fun i => 1 - x₀ i - r₀ i) * B := by
  simp only [transitionMatrix]
  abel

private theorem hasSum_pow_of_norm_lt_one {K : Matrix n n ℝ} (hK : ‖K‖ < 1) :
    HasSum (fun k : ℕ => K ^ k) (1 - K)⁻¹ := by
  have hs := summable_geometric_of_norm_lt_one hK
  rw [inv_eq_left_inv hs.tsum_pow_mul_one_sub]
  exact hs.hasSum

/-- **The infection bound dominates the number of new infections.** If
`IsFeasible B D x₀ r₀` (nonnegative rates with row sums at most `1`, healing rates in `[0, 1]`,
nonnegative initial probabilities with `x₀ + r₀ ≤ 1`) and the `L∞` operator norm of
`transitionMatrix B D x₀ r₀` is less than `1`, then
`newInfections B D x₀ r₀ ≤ infectionBound B D x₀ r₀`.

Source: Y. Yi, L. Shan, P. E. Paré and K. H. Johansson, *Edge Deletion Algorithms for
Minimizing Spread in SIR Epidemic Models*, arXiv:2011.11087v1 (2020), Section 5, Theorem 5.1,
equation (9), and its proof. -/
theorem newInfections_le_infectionBound (h : IsFeasible B D x₀ r₀)
    (hM : ‖transitionMatrix B D x₀ r₀‖ < 1) :
    newInfections B D x₀ r₀ ≤ infectionBound B D x₀ r₀ := by
  set M := transitionMatrix B D x₀ r₀ with hMdef
  obtain ⟨Cm, hCdef⟩ : ∃ Cm : Matrix n n ℝ, Cm = diagonal (fun i => 1 - x₀ i - r₀ i) * B :=
    ⟨_, rfl⟩
  set m : ℕ → n → ℝ := fun t i => (trajectory B D x₀ r₀ t).1 i + (trajectory B D x₀ r₀ t).2 i
    with hmdef
  have hC0 : ∀ i j, 0 ≤ Cm i j := fun i j => by
    rw [hCdef, diagonal_mul]
    exact mul_nonneg (by linarith [h.total_le i]) (h.rate_nonneg i j)
  have hM0 := transitionMatrix_nonneg h
  have hH := hasSum_pow_of_norm_lt_one hM
  -- partial Neumann sums are dominated by the inverse
  have hpart : ∀ t l j, (∑ s ∈ Finset.range t, M ^ s) l j ≤ (1 - M)⁻¹ l j := by
    intro t l j
    rw [Matrix.sum_apply]
    exact sum_le_hasSum _ (fun s _ => pow_apply_nonneg hM0 s l j)
      (Pi.hasSum.1 (Pi.hasSum.1 hH l) j)
  -- increments of the cumulative infections
  have hinc : ∀ t i, m (t + 1) i - m t i ≤ (Cm *ᵥ (M ^ t *ᵥ x₀)) i := by
    intro t i
    have hf := isFeasible_trajectory h t
    have hm0 : x₀ i + r₀ i ≤ m t i := monotone_cumulative h i (Nat.zero_le t)
    have hBx : 0 ≤ (B *ᵥ (trajectory B D x₀ r₀ t).1) i := by
      rw [mulVec_apply_eq]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (h.rate_nonneg i j) (hf.infected_nonneg j)
    have hdom : ∀ j, (trajectory B D x₀ r₀ t).1 j ≤ (M ^ t *ᵥ x₀) j :=
      infected_le_pow_mulVec h t
    calc m (t + 1) i - m t i
        = (1 - m t i) * (B *ᵥ (trajectory B D x₀ r₀ t).1) i := by
          simp only [hmdef, trajectory_succ, step]
          ring
      _ ≤ (1 - x₀ i - r₀ i) * (B *ᵥ (trajectory B D x₀ r₀ t).1) i :=
          mul_le_mul_of_nonneg_right (by linarith) hBx
      _ = (Cm *ᵥ (trajectory B D x₀ r₀ t).1) i := by
          rw [hCdef, ← mulVec_mulVec, mulVec_diagonal]
      _ ≤ (Cm *ᵥ (M ^ t *ᵥ x₀)) i := mulVec_mono hC0 hdom i
  -- the bound after `t` steps
  have hstep : ∀ t, ∑ i, (m t i - (x₀ i + r₀ i)) ≤ infectionBound B D x₀ r₀ := by
    intro t
    have h1 : ∀ i, m t i - (x₀ i + r₀ i) ≤ ((Cm * ∑ s ∈ Finset.range t, M ^ s) *ᵥ x₀) i := by
      intro i
      have htel : m t i - (x₀ i + r₀ i) = ∑ s ∈ Finset.range t, (m (s + 1) i - m s i) := by
        rw [Finset.sum_range_sub (fun s => m s i)]
        rfl
      rw [htel, Matrix.mul_sum, Matrix.sum_mulVec, Finset.sum_apply]
      exact Finset.sum_le_sum fun s _ => by
        rw [← mulVec_mulVec]
        exact hinc s i
    have h2 : ∀ i, ((Cm * ∑ s ∈ Finset.range t, M ^ s) *ᵥ x₀) i ≤ ((Cm * (1 - M)⁻¹) *ᵥ x₀) i := by
      intro i
      rw [← mulVec_mulVec, ← mulVec_mulVec]
      refine mulVec_mono hC0 (fun l => ?_) i
      rw [mulVec_apply_eq, mulVec_apply_eq]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hpart t l j)
        (h.infected_nonneg j)
    calc ∑ i, (m t i - (x₀ i + r₀ i)) ≤ ∑ i, ((Cm * (1 - M)⁻¹) *ᵥ x₀) i :=
          Finset.sum_le_sum fun i _ => (h1 i).trans (h2 i)
      _ = infectionBound B D x₀ r₀ := by
          rw [infectionBound, ← hMdef, transitionMatrix_add_diagonal_sub_one, ← hCdef]
  -- pass to the supremum
  have hbdd : ∀ i, BddAbove (Set.range fun t => m t i) := fun i =>
    ⟨1, fun _ ⟨t, ht⟩ => ht ▸ (isFeasible_trajectory h t).total_le i⟩
  have hmono : ∀ i, Monotone fun t => m t i := fun i => monotone_cumulative h i
  have hlim : Tendsto (fun t => ∑ i, (m t i - (x₀ i + r₀ i))) atTop
      (𝓝 (∑ i, ((⨆ t, m t i) - (x₀ i + r₀ i)))) :=
    tendsto_finsetSum _ fun i _ => (tendsto_atTop_ciSup (hmono i) (hbdd i)).sub_const _
  have habs : newInfections B D x₀ r₀ = ∑ i, ((⨆ t, m t i) - (x₀ i + r₀ i)) := by
    refine Finset.sum_congr rfl fun i _ => abs_of_nonneg (sub_nonneg.2 ?_)
    exact le_ciSup (f := fun t => m t i) (hbdd i) 0
  rw [habs]
  exact le_of_tendsto' hlim hstep

/-- **The infection bound is non-increasing and supermodular in the deleted edges.** If
`IsFeasible B D x₀ r₀` (nonnegative rates with row sums at most `1`, healing rates in `[0, 1]`,
nonnegative initial probabilities with `x₀ + r₀ ≤ 1`) and the `L∞` operator norm of
`transitionMatrix B D x₀ r₀` is less than `1`, then the map
`P ↦ infectionBound (deleteEdges B P) D x₀ r₀` is antitone in `P` and supermodular on the
subsets of every set `Q` of edges.

Source: Y. Yi, L. Shan, P. E. Paré and K. H. Johansson, *Edge Deletion Algorithms for
Minimizing Spread in SIR Epidemic Models*, arXiv:2011.11087v1 (2020), Section 5, Lemma 5.2, and
Appendix A, proof of Lemma 5.2. -/
theorem infectionBound_deleteEdges (h : IsFeasible B D x₀ r₀)
    (hM : ‖transitionMatrix B D x₀ r₀‖ < 1) (Q : Set (n × n)) :
    Antitone (fun P => infectionBound (deleteEdges B P) D x₀ r₀) ∧
      IsSupermodularOn (fun P => infectionBound (deleteEdges B P) D x₀ r₀) Q := by
  set A0 : Matrix n n ℝ := 1 - diagonal D with hA0
  set C0 : Matrix n n ℝ := diagonal (fun i => 1 - x₀ i - r₀ i) * B with hC0
  set ℓ : n → n → n × n := fun i j => (j, i) with hℓ
  have hA0n : ∀ i j, 0 ≤ A0 i j := fun i j => by
    rw [hA0, Matrix.sub_apply, Matrix.one_apply, diagonal_apply]
    split_ifs <;> linarith [h.heal_le i]
  have hC0n : ∀ i j, 0 ≤ C0 i j := fun i j => by
    rw [hC0, diagonal_mul]
    exact mul_nonneg (by linarith [h.total_le i]) (h.rate_nonneg i j)
  have hTM : ∀ P, transitionMatrix (deleteEdges B P) D x₀ r₀ = A0 + C0.deleteEntries ℓ P := by
    intro P
    rw [transitionMatrix, DiscreteNetworkSIREdgeDeletion.deleteEdges, diagonal_mul_deleteEntries]
  have hCP : ∀ P, transitionMatrix (deleteEdges B P) D x₀ r₀ + diagonal D - 1 =
      C0.deleteEntries ℓ P := by
    intro P
    rw [transitionMatrix_add_diagonal_sub_one, DiscreteNetworkSIREdgeDeletion.deleteEdges,
      diagonal_mul_deleteEntries]
  have hs : Summable fun k : ℕ => (A0 + C0) ^ k := by
    have h0 : A0 + C0 = transitionMatrix B D x₀ r₀ := rfl
    rw [h0]
    exact summable_geometric_of_norm_lt_one hM
  have hH := fun l j => inv_one_sub_add_deleteEntries hA0n hC0n ℓ hs l j Q
  have hform : (fun P => infectionBound (deleteEdges B P) D x₀ r₀) = fun P =>
      ∑ i, ∑ j, x₀ j *
        ∑ l, (C0.deleteEntries ℓ P) i l * (1 - (A0 + C0.deleteEntries ℓ P))⁻¹ l j := by
    funext P
    rw [infectionBound, hCP, hTM]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_apply_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_apply, mul_comm]
  -- entries of the deleted part
  have hEn : ∀ i l P, 0 ≤ (C0.deleteEntries ℓ P) i l := fun i l P =>
    Set.indicator_nonneg (fun _ _ => hC0n i l) _
  have hEa : ∀ i l, Antitone fun P => (C0.deleteEntries ℓ P) i l := fun i l =>
    antitone_indicator_compl (ℓ i l) (hC0n i l)
  have hEs : ∀ i l, IsSupermodularOn (fun P => (C0.deleteEntries ℓ P) i l) Q := fun i l =>
    isSupermodularOn_indicator_compl (ℓ i l) (C0 i l)
  rw [hform]
  refine ⟨fun P₁ P₂ hP => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ =>
      mul_le_mul (hEa i l hP) ((hH l j).2.2.1 hP) ((hH l j).2.1 _) (hEn i l _))
      (h.infected_nonneg j), ?_⟩
  refine isSupermodularOn_sum _ fun i _ => isSupermodularOn_sum _ fun j _ =>
    IsSupermodularOn.const_mul (isSupermodularOn_sum _ fun l _ => ?_) (h.infected_nonneg j)
  exact (hEs i l).mul (hH l j).2.2.2 (fun P _ => hEn i l P) (fun P _ => (hH l j).2.1 P)
    ((hEa i l).antitoneOn _) ((hH l j).2.2.1.antitoneOn _)

/-- **Row-sum condition bounds the transition matrix.** Assume `IsFeasible B D x₀ r₀`
(nonnegative rates with row sums at most `1`, healing rates in `[0, 1]`, nonnegative initial
probabilities with `x₀ + r₀ ≤ 1`), that the node set is nonempty, and that
`(1 - x₀ i - r₀ i) * ∑ j, B i j ≤ D i - ε` for every node `i`. Then the `L∞` operator norm of
`transitionMatrix B D x₀ r₀` is at most `1 - ε`.

Source: Y. Yi, L. Shan, P. E. Paré and K. H. Johansson, *Edge Deletion Algorithms for
Minimizing Spread in SIR Epidemic Models*, arXiv:2011.11087v1 (2020), Section 5, Theorem 5.3
(first claim, for the maximum absolute row sum). -/
theorem norm_transitionMatrix_le [Nonempty n] (h : IsFeasible B D x₀ r₀) {ε : ℝ}
    (hc : ∀ i, (1 - x₀ i - r₀ i) * ∑ j, B i j ≤ D i - ε) :
    ‖transitionMatrix B D x₀ r₀‖ ≤ 1 - ε := by
  have hrow : ∀ i, ∑ j, transitionMatrix B D x₀ r₀ i j =
      (1 - D i) + (1 - x₀ i - r₀ i) * ∑ j, B i j := by
    intro i
    simp only [transitionMatrix_apply, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.mul_sum]
  have hk : ∀ i, 0 ≤ (1 - x₀ i - r₀ i) * ∑ j, B i j := fun i =>
    mul_nonneg (by linarith [h.total_le i]) (Finset.sum_nonneg fun j _ => h.rate_nonneg i j)
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hε : 0 ≤ 1 - ε := by linarith [hc i₀, hk i₀, h.heal_le i₀]
  rw [linfty_opNorm_le_iff_of_nonneg (transitionMatrix_nonneg h) hε]
  intro i
  rw [hrow]
  linarith [hc i]

omit [Fintype n] [DecidableEq n] in
/-- **The equilibria are the infection-free states.** If every healing rate `D i` is positive,
then a state `s` satisfies `step B D s = s` exactly when `s.1 = 0`.

Source: Y. Yi, L. Shan, P. E. Paré and K. H. Johansson, *Edge Deletion Algorithms for
Minimizing Spread in SIR Epidemic Models*, arXiv:2011.11087v1 (2020), Section 5, Theorem 5.3
(`x̂ = 0` is the unique equilibrium). -/
theorem step_eq_self_iff [Fintype n] (hD : ∀ i, 0 < D i) (s : (n → ℝ) × (n → ℝ)) :
    step B D s = s ↔ s.1 = 0 := by
  constructor
  · intro hs
    funext i
    have h2 := congrFun (congrArg Prod.snd hs) i
    simp only [step] at h2
    have : D i * s.1 i = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (hD i).ne'
  · intro h0
    obtain ⟨x, r⟩ := s
    simp only at h0
    subst h0
    ext i <;> simp [step]

omit [DecidableEq n] in
/-- **Exponential decay of infections.** Assume `IsFeasible B D x₀ r₀` (nonnegative rates with
row sums at most `1`, healing rates in `[0, 1]`, nonnegative initial probabilities with
`x₀ + r₀ ≤ 1`), that the node set is nonempty, and that
`(1 - x₀ i - r₀ i) * ∑ j, B i j ≤ D i - ε` for every node `i`. Then the sup norm of the
infection vector satisfies `‖x(t)‖ ≤ (1 - ε) ^ t * ‖x₀‖` for every time `t` along
`trajectory B D x₀ r₀`.

Source: Y. Yi, L. Shan, P. E. Paré and K. H. Johansson, *Edge Deletion Algorithms for
Minimizing Spread in SIR Epidemic Models*, arXiv:2011.11087v1 (2020), Section 5, Theorem 5.3
(exponential stability) and its proof. -/
theorem norm_infected_le [Nonempty n] (h : IsFeasible B D x₀ r₀) {ε : ℝ}
    (hc : ∀ i, (1 - x₀ i - r₀ i) * ∑ j, B i j ≤ D i - ε) (t : ℕ) :
    ‖(trajectory B D x₀ r₀ t).1‖ ≤ (1 - ε) ^ t * ‖x₀‖ := by
  classical
  set M := transitionMatrix B D x₀ r₀
  have hM := norm_transitionMatrix_le h hc
  have hf := isFeasible_trajectory h t
  calc ‖(trajectory B D x₀ r₀ t).1‖ ≤ ‖M ^ t *ᵥ x₀‖ := by
        refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
        rw [Real.norm_of_nonneg (hf.infected_nonneg i)]
        exact (infected_le_pow_mulVec h t i).trans ((le_abs_self _).trans
          ((Real.norm_eq_abs _).ge.trans (norm_le_pi_norm (M ^ t *ᵥ x₀) i)))
    _ ≤ ‖M ^ t‖ * ‖x₀‖ := linfty_opNorm_mulVec _ _
    _ ≤ ‖M‖ ^ t * ‖x₀‖ := mul_le_mul_of_nonneg_right (norm_pow_le _ _) (norm_nonneg _)
    _ ≤ (1 - ε) ^ t * ‖x₀‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hM t) (norm_nonneg _)

omit [DecidableEq n] in
private theorem deleteEdges_apply_le (h : IsFeasible B D x₀ r₀) (P : Set (n × n)) (i j : n) :
    deleteEdges B P i j ≤ B i j := by
  by_cases hP : (j, i) ∈ P
  · simp [DiscreteNetworkSIREdgeDeletion.deleteEdges, deleteEntries, hP, h.rate_nonneg i j]
  · simp [DiscreteNetworkSIREdgeDeletion.deleteEdges, deleteEntries, hP]

omit [Fintype n] [DecidableEq n] in
private theorem deleteEdges_empty : deleteEdges B ∅ = B :=
  deleteEntries_empty B _

/-- **Supermodular upper bound on infections under edge deletion.** Let `Q` be a set of edges.
Assume `IsFeasible B D x₀ r₀` (nonnegative rates with row sums at most `1`, healing rates in
`[0, 1]`, nonnegative initial probabilities with `x₀ + r₀ ≤ 1`) and that the node set is
nonempty. Then:

* if the `L∞` operator norm of `transitionMatrix (deleteEdges B P) D x₀ r₀` is less than `1` for
  every `P ⊆ Q`, then
  `newInfections (deleteEdges B P) D x₀ r₀ ≤ infectionBound (deleteEdges B P) D x₀ r₀` for every
  `P ⊆ Q`, and `P ↦ infectionBound (deleteEdges B P) D x₀ r₀` is non-increasing and
  supermodular on the subsets of `Q`;
* if `0 < ε` and `(1 - x₀ i - r₀ i) * ∑ j, B i j ≤ D i - ε` for every node `i`, then for every
  set `P` of edges the `L∞` operator norm of `transitionMatrix (deleteEdges B P) D x₀ r₀` is at
  most `1 - ε`, so the norm condition of the first item holds for every `Q`; a state `s`
  satisfies `step (deleteEdges B P) D s = s` exactly when `s.1 = 0`; and
  `‖x(t)‖ ≤ (1 - ε) ^ t * ‖x₀‖` for every time `t` along
  `trajectory (deleteEdges B P) D x₀ r₀`, with the sup norm.

Source: Y. Yi, L. Shan, P. E. Paré and K. H. Johansson, *Edge Deletion Algorithms for
Minimizing Spread in SIR Epidemic Models*, arXiv:2011.11087v1 (2020), Section 5, Theorem 5.1
with equation (9), Lemma 5.2 (proof in Appendix A), and Theorem 5.3. -/
theorem supermodular_upper_bound [Nonempty n] (h : IsFeasible B D x₀ r₀) (Q : Set (n × n)) :
    ((∀ P ⊆ Q, ‖transitionMatrix (deleteEdges B P) D x₀ r₀‖ < 1) →
      (∀ P ⊆ Q, newInfections (deleteEdges B P) D x₀ r₀ ≤
          infectionBound (deleteEdges B P) D x₀ r₀) ∧
        AntitoneOn (fun P => infectionBound (deleteEdges B P) D x₀ r₀) (Set.Iic Q) ∧
        IsSupermodularOn (fun P => infectionBound (deleteEdges B P) D x₀ r₀) Q) ∧
      ∀ ε, 0 < ε → (∀ i, (1 - x₀ i - r₀ i) * ∑ j, B i j ≤ D i - ε) →
        (∀ P, ‖transitionMatrix (deleteEdges B P) D x₀ r₀‖ ≤ 1 - ε) ∧
        (∀ P (s : (n → ℝ) × (n → ℝ)), step (deleteEdges B P) D s = s ↔ s.1 = 0) ∧
        ∀ P t, ‖(trajectory (deleteEdges B P) D x₀ r₀ t).1‖ ≤ (1 - ε) ^ t * ‖x₀‖ := by
  refine ⟨fun hQ => ?_, fun ε hε hc => ?_⟩
  · have hM0 : ‖transitionMatrix B D x₀ r₀‖ < 1 := by
      simpa [deleteEdges_empty] using hQ ∅ (Set.empty_subset Q)
    obtain ⟨ha, hs⟩ := infectionBound_deleteEdges h hM0 Q
    exact ⟨fun P hP => newInfections_le_infectionBound (h.deleteEdges P) (hQ P hP),
      ha.antitoneOn _, hs⟩
  have hk : ∀ i, 0 ≤ 1 - x₀ i - r₀ i := fun i => by linarith [h.total_le i]
  have hcP : ∀ P i, (1 - x₀ i - r₀ i) * ∑ j, deleteEdges B P i j ≤ D i - ε := fun P i =>
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => deleteEdges_apply_le h P i j)
      (hk i)).trans (hc i)
  have hD : ∀ i, 0 < D i := fun i => by
    have := mul_nonneg (hk i) (Finset.sum_nonneg (s := Finset.univ) fun j _ => h.rate_nonneg i j)
    linarith [hc i]
  exact ⟨fun P => norm_transitionMatrix_le (h.deleteEdges P) (hcP P),
    fun P s => step_eq_self_iff hD s, fun P t => norm_infected_le (h.deleteEdges P) (hcP P) t⟩

end Domains.Biology.Epidemiology.DiscreteNetworkSIREdgeDeletion
