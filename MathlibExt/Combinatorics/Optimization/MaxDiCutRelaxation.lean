/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.NNReal.Basic
public import MathlibExt.Combinatorics.Optimization.MaxCutRelaxation

/-!
# The Goemans–Williamson relaxation of MAX-DICUT

The objectives below formalize program (P″) of Goemans and Williamson, *J. ACM* 42(6)
(1995), §7.3, pp. 1138–1140. Weights are nonnegative and indexed by ordered pairs; a zero
weight represents an absent arc. `none : Option V` is the common reference index, not a
vertex of the input digraph. The feasible matrices are exactly the unit-diagonal positive
semidefinite matrices already used for MAX CUT, now indexed by `Option V`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Optimization.GoemansWilliamson.MaxDiCut

open Finset
open scoped NNReal

/-- Unweighted contribution of one arc in (P″), given the reference–tail, reference–head
and tail–head inner products, respectively. This is not a probability for arbitrary
feasible vectors. -/
noncomputable def arcScore (refTail refHead tailHead : ℝ) : ℝ :=
  (1 + refTail - refHead - tailHead) / 4

variable {V : Type*} [Fintype V]

/-- The weight of arcs directed from `S` to its complement. Both directions of a pair
have independent weights, and a loop never crosses the cut. -/
noncomputable def cutWeight (w : V → V → ℝ≥0) (S : Finset V) : ℝ := by
  classical
  exact ∑ i, ∑ j, if i ∈ S ∧ j ∉ S then (w i j : ℝ) else 0

/-- Objective to maximize over `GoemansWilliamson.SDPFeasible` matrices on `Option V`.
The single row indexed by `none` supplies the reference terms for every arc. -/
noncomputable def sdpObjective (w : V → V → ℝ≥0) (Y : Matrix (Option V) (Option V) ℝ) : ℝ :=
  ∑ i, ∑ j, (w i j : ℝ) * arcScore (Y none (some i)) (Y none (some j)) (Y (some i) (some j))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Vector form of (P″): maximize the objective with each vector, including `v none`,
of norm one. The objective itself is defined on all vector families. -/
noncomputable def vectorObjective (w : V → V → ℝ≥0) (v : Option V → E) : ℝ :=
  sdpObjective w (Matrix.gram ℝ v)

/-- The vector objective is the ordered arc sum of the three-inner-product expression. -/
theorem vectorObjective_eq_sum (w : V → V → ℝ≥0) (v : Option V → E) :
    vectorObjective w v = ∑ i, ∑ j, (w i j : ℝ) *
      arcScore (inner ℝ (v none) (v (some i))) (inner ℝ (v none) (v (some j)))
        (inner ℝ (v (some i)) (v (some j))) := by
  simp only [vectorObjective, sdpObjective, Matrix.gram_apply]

/-- Every unit vector family for (P″) supplies a feasible matrix with the same objective. -/
theorem sdpFeasible_gram (w : V → V → ℝ≥0) {v : Option V → E} (hv : ∀ i, ‖v i‖ = 1) :
    GoemansWilliamson.SDPFeasible (Matrix.gram ℝ v) ∧
      sdpObjective w (Matrix.gram ℝ v) = vectorObjective w v := by
  refine ⟨⟨Matrix.posSemidef_gram ℝ v, fun i => ?_⟩, rfl⟩
  rw [Matrix.gram_apply, real_inner_self_eq_norm_sq, hv i, one_pow]

/-- Conversely, each feasible matrix is realized by unit vectors in a real Euclidean space,
with no change to the objective. -/
theorem exists_unit_vectors_of_sdpFeasible (w : V → V → ℝ≥0)
    {Y : Matrix (Option V) (Option V) ℝ} (hY : GoemansWilliamson.SDPFeasible Y) :
    ∃ m : ℕ, ∃ v : Option V → EuclideanSpace ℝ (Fin m),
      (∀ i, ‖v i‖ = 1) ∧ Matrix.gram ℝ v = Y ∧ vectorObjective w v = sdpObjective w Y := by
  obtain ⟨m, v, hunit, hgram⟩ := GoemansWilliamson.exists_gram_eq_of_sdpFeasible hY
  exact ⟨m, v, hunit, hgram, by rw [vectorObjective, hgram]⟩

/-- For signs in `{−1, 1}`, the quadratic objective counts exactly those arcs whose tail
agrees with the reference sign and whose head disagrees. This works for either reference sign. -/
theorem sdpObjective_sign_eq_cutWeight (w : V → V → ℝ≥0) (y : Option V → ℝ)
    (S : Finset V) (hy : ∀ k, y k = 1 ∨ y k = -1)
    (hS : ∀ i, i ∈ S ↔ y (some i) = y none) :
    sdpObjective w (fun i j => y i * y j) = cutWeight w S := by
  classical
  unfold sdpObjective cutWeight
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rcases hy none with hr | hr <;> rcases hy (some i) with hi | hi <;>
    rcases hy (some j) with hj | hj <;> simp [arcScore, hS, hr, hi, hj] <;> norm_num

/-- The half-open angle interval used to define the MAX-DICUT constant β. The upper endpoint
is excluded because it makes the denominator of `betaRatio` zero. -/
noncomputable def betaDomain : Set ℝ := Set.Ico 0 (Real.arccos (-(1 / 3 : ℝ)))

/-- The function minimized in the definition of β in §7.3 of Goemans–Williamson. -/
noncomputable def betaRatio (θ : ℝ) : ℝ :=
  (2 / Real.pi) * (2 * Real.pi - 3 * θ) / (1 + 3 * Real.cos θ)

/-- The infimum of `betaRatio` on `betaDomain`. Its attainment and strict numerical lower bound
are separate mathematical claims. -/
noncomputable def beta : ℝ := sInf (betaRatio '' betaDomain)

end MathlibExt.Combinatorics.Optimization.GoemansWilliamson.MaxDiCut
