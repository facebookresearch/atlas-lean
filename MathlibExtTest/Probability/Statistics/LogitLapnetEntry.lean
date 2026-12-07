/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Statistics.LogitLapnetEntry
import Mathlib.Tactic.NormNum.RealSqrt

/-! # Boundary examples for the graph-regularized logistic entry condition -/

open Matrix Set MathlibExt.Probability.Statistics
open LogitLapnet

namespace MathlibExtTest.Probability.Statistics.LogitLapnet

/-- The edges 0—1 and 1—2 have weights 9 and 16. Vertex 3 is isolated. -/
private def path : Network 4 2 := ⟨![0, 1], ![1, 2], ![9, 16]⟩

private theorem degrees : EndpointMapMultigraph.weightedDegree path.tail path.head
    (fun e => (path.weight e : ℝ)) = ![9, 25, 16, 0] := by
  funext v
  fin_cases v <;> norm_num [EndpointMapMultigraph.weightedDegree, path, Fin.sum_univ_two]

/-- Unequal degrees have unequal square roots. The isolate can take any coefficient. -/
private theorem normalized_null (s : ℝ) : path.normalizedEnergy ![3, 5, 4, s] = 0 := by
  simp only [Network.normalizedEnergy, degrees]
  norm_num [path, Fin.sum_univ_two]

private theorem nonzero_contrast (s : ℝ) : path.normalizedEnergy ![3, 0, 0, s] = 9 := by
  simp only [Network.normalizedEnergy, degrees]
  norm_num [path, Fin.sum_univ_two]

/-- Away from zero both penalties contribute to the actual objective. The isolated coordinate
pays L1 cost but no edge cost. -/
private theorem mixed_objective :
    objective path (0 : Matrix (Fin 0) (Fin 4) ℝ) 0 2 3 ![3, 0, 0, 1] = 35 := by
  rw [objective, nonzero_contrast]
  norm_num [LogisticRegression.logisticNLL, Fin.sum_univ_four]

/-- Constant coefficients do not generally have zero normalized energy on irregular graphs.
The same constant vector has zero unnormalized edge differences. -/
private theorem constant_on_path : path.normalizedEnergy ![1, 1, 1, 1] = 1 / 5 := by
  simp only [Network.normalizedEnergy, degrees]
  norm_num [path, Fin.sum_univ_two]

/-- A loop of weight three contributes six to its degree; a zero-weight incident edge
contributes nothing at either endpoint. Neither edge charges energy. -/
private theorem loop_and_zero_edge (x : Fin 2 → ℝ) :
    let G : Network 2 2 := ⟨![0, 0], ![0, 1], ![3, 0]⟩
    EndpointMapMultigraph.weightedDegree G.tail G.head (fun e => (G.weight e : ℝ)) = ![6, 0] ∧
      G.normalizedEnergy x = 0 := by
  constructor
  · ext v
    fin_cases v <;> norm_num [EndpointMapMultigraph.weightedDegree, Fin.sum_univ_two]
  · simp [Network.normalizedEnergy, Fin.sum_univ_two]

private def design : Matrix (Fin 2) (Fin 4) ℝ := of ![![-1, 1, 0, 0], ![1, -1, 0, 0]]
private def labels : Fin 2 → ℝ := ![0, 1]

private theorem scores : nullScore design labels = ![1, -1, 0, 0] := by
  funext j
  fin_cases j <;> norm_num [nullScore, design, labels, mulVec, dotProduct, Fin.sum_univ_two]

/-- Both signs of score attain the threshold, even in the presence of a nonzero graph term. -/
private theorem at_entry : IsMinOn (objective path design labels 1 3) univ 0 := by
  apply (isMinOn_zero_iff _ _ _ (by norm_num)).mpr
  intro j
  rw [scores]
  fin_cases j <;> norm_num

private theorem above_entry : IsMinOn (objective path design labels 2 3) univ 0 := by
  apply (isMinOn_zero_iff _ _ _ (by norm_num)).mpr
  intro j
  rw [scores]
  fin_cases j <;> norm_num

private theorem below_entry {a : ℝ} (ha : a < 1) {b : ℝ} (hb : 0 ≤ b) :
    ¬ IsMinOn (objective path design labels a b) univ 0 := by
  intro h
  have h0 := (isMinOn_zero_iff _ _ _ hb).mp h 0
  rw [scores] at h0
  exact ha.not_ge (by simpa using h0)

private theorem pure_graph_nonzero_score : ¬ IsMinOn (objective path design labels 0 100) univ 0 :=
  below_entry (by norm_num) (by norm_num)

private theorem pure_graph_balanced : IsMinOn (objective path design ![1, 1] 0 100) univ 0 := by
  apply (isMinOn_zero_iff _ _ _ (by norm_num)).mpr
  intro j
  fin_cases j <;> norm_num [nullScore, design, mulVec, dotProduct, Fin.sum_univ_two]

private def edgeless (p : ℕ) : Network p 0 := ⟨Fin.elim0, Fin.elim0, Fin.elim0⟩

/-- With no observations the score vanishes, including with no coefficients. -/
private theorem empty_sample {p k : ℕ} (G : Network p k) (X : Matrix (Fin 0) (Fin p) ℝ)
    (y : Fin 0 → ℝ) : IsMinOn (objective G X y 0 0) univ 0 := by
  rw [isMinOn_zero_iff _ _ _ le_rfl]
  simp [nullScore, mulVec, dotProduct]

/-- Positive graph weight with zero L1 weight need not produce a finite minimizer, even
on a nonempty sample. With one isolated coordinate the separating direction is unpenalized. -/
private theorem separable_no_fit (b : ℝ) :
    ¬ ∃ β, IsMinOn (objective (edgeless 1) (of ![![1]]) ![1] 0 b) univ β := by
  let X : Matrix (Fin 1) (Fin 1) ℝ := of ![![1]]
  have h : ¬ ∃ β, IsMinOn (LogisticRegression.logisticNLL X ![1]) univ β := by
    apply LogisticRegression.not_exists_isMinOn_of_separable X ![1] _ (βsep := ![1])
    · intro i
      fin_cases i
      norm_num [X, mulVec, dotProduct]
    · intro i
      fin_cases i
      simp
  have hf : objective (edgeless 1) X ![1] 0 b = LogisticRegression.logisticNLL X ![1] := by
    funext β
    simp [objective, Network.normalizedEnergy]
  change ¬ ∃ β, IsMinOn (objective (edgeless 1) X ![1] 0 b) univ β
  rwa [hf]

/-- In a model with an unpenalized intercept and one penalized zero feature, the penalized
slope score is zero. For labels `(1,1,0)`, a free intercept of `log 2` beats zero for every
slope penalty: the likelihood ratio calculation is `27 < 32`. -/
private theorem free_intercept_beats_zero (a : ℝ) :
    let X : Matrix (Fin 3) (Fin 2) ℝ := of ![![1, 0], ![1, 0], ![1, 0]]
    let f := fun β : Fin 2 → ℝ => LogisticRegression.logisticNLL X ![1, 1, 0] β + a * |β 1|
    f ![Real.log 2, 0] < f 0 := by
  have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 3 ^ 3) (by norm_num : (3 : ℝ) ^ 3 < 2 ^ 5)
  rw [Real.log_pow, Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  norm_num [LogisticRegression.logisticNLL, Fin.sum_univ_three, Fin.sum_univ_two,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  linarith only [h]

end MathlibExtTest.Probability.Statistics.LogitLapnet
