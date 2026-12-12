/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.ComplexLinearInvariants
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A boundary test for the proposed concentration bound

Source: Karp et al., “Complex-linear invariants of biochemical networks”, arXiv:1207.3453v1,
Figure 4 and Supplement §5.3, p. 29. The linear invariant in Corollary 2 is not in dispute.
This tests the additional F6P bound stated in the paragraph after it.
-/

namespace DomainsTest.Biology.SystemsBiology.ComplexLinearInvariants

-- The exact specialization of the paper's 8-by-14 matrix M = Y L, in its row and column order.
-- Rate k₁₈ is 2 and the other eighteen rates, including k₁₉, are 1.
private def rateMatrix : Matrix (Fin 8) (Fin 14) ℝ := Matrix.of ![
  ![0, 0, 0, 1, -1, 1, 0, 1, -1, -1, 3, 0, 0, 0],
  ![0, 0, -1, 1, 0, 1, 0, 1, 0, 0, 2, -1, 0, 0],
  ![0, 0, 1, -2, 0, 0, 0, 0, 0, -1, 2, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -5, 1, 0, 0],
  ![-1, 1, 0, 1, -1, 2, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 1, -3, 0, 1, 0, 0, 2, 0, 0, 0],
  ![1, -1, -1, 1, 0, 0, 0, 2, -1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 1, 0, -3, 1, 0, 1, -1, 0, 0]]

-- Complexes C₁ through C₁₄ of Figure 4B, on the eight species in the supplement's order.
private noncomputable def monomials (x : Fin 8 → ℝ) : Fin 14 → ℝ :=
  ![x 4, x 6, x 6 * x 1, x 2, x 4 * x 0, x 5, x 4 * x 1, x 7,
    x 6 * x 0, x 2 * x 0, x 3, x 7 * x 1, x 5 * x 0, x 2 * x 1]

private noncomputable def state (s p : ℝ) : Fin 8 → ℝ :=
  ![p, s, 2 * s * (p + 5), s * p * (p + 4), (4 * p + 10) * s + 6 * p + 20,
    p * ((2 * p + 6) * s + 3 * p + 10), 6 * p + 20, p * (3 * p + 10)]

private noncomputable def residual (s p : ℝ) : ℝ := (10 - p ^ 2) * s - 2 * p * (3 * p + 10)

-- Compute every species balance, not only the invariant under test.
private theorem balances (s p : ℝ) :
    rateMatrix.mulVec (monomials (state s p)) =
      ![residual s p, -residual s p, 0, 0, 0, 0, 0, 0] := by
  funext i
  fin_cases i <;>
    norm_num [rateMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, monomials, state,
      residual] <;> ring

-- Independently evaluate the invariant of Corollary 2 with k₁₈ - k₁₉ = 1.
example (x : Fin 8 → ℝ) (hx : rateMatrix.mulVec (monomials x) = 0) :
    x 2 - x 5 - x 7 + x 3 = 0 := by
  have h₂ := congrFun hx (1 : Fin 8)
  have h₃ := congrFun hx (2 : Fin 8)
  have h₄ := congrFun hx (3 : Fin 8)
  norm_num [rateMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, monomials] at h₂ h₃ h₄
  linear_combination -h₂ - h₃ - h₄

/-- At the fixed positive rates `k₁₈ = 2`, `kᵢ = 1` for `i ≠ 18` in the PFK-2 network,
for every real `s ≥ 3` there is a strictly positive steady state whose F6P coordinate is `s`.

Sources: the model is from Karp et al., arXiv:1207.3453v1, Figure 4 and Supplement §5.3;
the unbounded family is derived here. -/
private theorem prescribed_f6p {s : ℝ} (hs : 3 ≤ s) :
    ∃ x : Fin 8 → ℝ, (∀ i, 0 < x i) ∧ x 1 = s ∧ rateMatrix.mulVec (monomials x) = 0 := by
  have h₁ : 0 ≤ residual s 1 := by unfold residual; linarith
  have h₄ : residual s 4 ≤ 0 := by unfold residual; linarith
  have hc : Continuous (residual s) := by unfold residual; fun_prop
  obtain ⟨p, hp, he⟩ := intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 4) hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (residual s 4) (residual s 1) from ⟨h₄, h₁⟩)
  have hp' : 0 < p := lt_of_lt_of_le zero_lt_one hp.1
  have hs' : 0 < s := by linarith
  refine ⟨state s p, ?_, rfl, ?_⟩
  · intro i
    fin_cases i <;> dsimp [state] <;> positivity
  · rw [balances, he, neg_zero]
    funext i
    fin_cases i <;> rfl

#print axioms prescribed_f6p

end DomainsTest.Biology.SystemsBiology.ComplexLinearInvariants
