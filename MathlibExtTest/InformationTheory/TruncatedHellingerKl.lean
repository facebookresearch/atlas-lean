/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.TruncatedHellingerKl
import Mathlib.Tactic

open InformationTheory Real Finset

-- With likelihood ratios bounded by four, the entire high-likelihood contribution vanishes.
example {X : Type*} [Fintype X] (p q : X → ℝ) (pp : ∀ i, 0 < p i) (qp : ∀ i, 0 < q i)
    (pn : ∑ i, p i = 1) (qn : ∑ i, q i = 1) (h : ∀ i, p i ≤ 4 * q i) :
    (∑ i, p i * log (p i / q i)) ≤ 4 * log 4 * ∑ i, (√(p i) - √(q i)) ^ 2 := by
  have z := truncated_hellinger_kl p q (fun i => (pp i).le) (fun i => (qp i).le)
    (fun i h => absurd h (qp i).ne') pn qn 4 (by norm_num)
  have r : √(4:ℝ)=2 := by
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 4), sqrt_nonneg (4:ℝ)]
  norm_num [r,not_lt_of_ge (h _)] at z
  exact z


namespace TruncatedHellingerKlTest

-- A nonempty upper tail at `b = 4`: `p = (1/2, 1/2)` and `q = (2⁻¹⁶, 1 - 2⁻¹⁶)`.
private noncomputable def pT : Fin 2 → ℝ := ![1 / 2, 1 / 2]
private noncomputable def qT : Fin 2 → ℝ := ![2⁻¹ ^ 16, 1 - 2⁻¹ ^ 16]

-- Only the first atom has likelihood ratio above four (it is `2¹⁵`); it contributes exactly
-- `(1/2) log (2¹⁵)`, and the second atom contributes nothing.
private theorem tail :
    (∑ i, if 4 * qT i < pT i then pT i * log (pT i / qT i) else 0) = 1 / 2 * log (2 ^ 15) := by
  simp only [Fin.sum_univ_two, pT, qT, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

example : (∑ i, pT i * log (pT i / qT i)) ≤
    4 * log 4 / (√4 - 1) ^ 2 * ∑ i, (√(pT i) - √(qT i)) ^ 2 + 1 / 2 * log (2 ^ 15) := by
  have z := truncated_hellinger_kl pT qT
    (by intro i; fin_cases i <;> norm_num [pT]) (by intro i; fin_cases i <;> norm_num [qT])
    (by intro i; fin_cases i <;> norm_num [qT]) (by norm_num [Fin.sum_univ_two, pT])
    (by norm_num [Fin.sum_univ_two, qT]) 4 (by norm_num)
  rwa [tail] at z

-- A zero mass of `p` is admitted under support inclusion.
private noncomputable def pZ : Fin 2 → ℝ := ![0, 1]

example : (∑ i, pZ i * log (pZ i / pT i)) ≤
    2 * log 2 / (√2 - 1) ^ 2 * ∑ i, (√(pZ i) - √(pT i)) ^ 2 +
      ∑ i, if 2 * pT i < pZ i then pZ i * log (pZ i / pT i) else 0 :=
  truncated_hellinger_kl pZ pT (by intro i; fin_cases i <;> norm_num [pZ])
    (by intro i; fin_cases i <;> norm_num [pT]) (by intro i; fin_cases i <;> norm_num [pT])
    (by norm_num [Fin.sum_univ_two, pZ]) (by norm_num [Fin.sum_univ_two, pT]) 2 (by norm_num)

end TruncatedHellingerKlTest
