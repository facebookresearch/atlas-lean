/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PrefixEnergyDecomposition
import Mathlib.Tactic

/-! # Matching and cancelling prefix details on two bits

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §7.3.2, Proposition 7.16, pp. 227–228, uses a uniform tail. The
following energy and signed-cancellation examples are supplied here, not examples in the text.
-/

open PrefixEnergyDecomposition Finset

-- Uniform on 00 and 11. Both single bits are fair; all nonconstant energy is at depth one.
private noncomputable def corr (x : Fin 2 → Bool) : ℝ := if x 0 = x 1 then 1 / 2 else 0
-- A test mass: uniform mass 1/4 times the indicator that the last bit is true.
private noncomputable def lastBit (x : Fin 2 → Bool) : ℝ := if x 1 then 1 / 4 else 0
private theorem sumOne (F : (Fin 1 → Bool) → ℝ) :
    (∑ x, F x) = F (fun _ => true) + F (fun _ => false) := by
  let E := Equiv.funUnique (Fin 1) Bool
  rw [← E.symm.sum_comp F, Fintype.sum_bool]; rfl

private theorem dc (x : Fin 1 → Bool) : detail corr x = if x 0 then 1 / 2 else -(1 / 2) := by
  cases h : x 0 <;> norm_num [detail, corr, Fin.snoc, h]

private theorem dt (x : Fin 1 → Bool) : detail lastBit x = 1 / 4 := by
  norm_num [detail, lastBit, Fin.snoc]

example (x : Fin 1 → Bool) : parent corr x = 1 / 2 := by
  cases h : x 0 <;> norm_num [parent, corr, Fin.snoc, h]

-- Nonzero tail energies but zero last-bit bias: the two matching products cancel, not vanish.
example : tail 1 1 corr corr = 1 ∧ tail 1 1 lastBit lastBit = 1 / 4 ∧
    tail 1 1 corr lastBit = 0 := by
  simp only [tail, pair, zero_add, dc, dt]
  change (2 : ℝ) ^ 1 * (∑ x : Fin 1 → Bool, _) = 1 ∧
    2 ^ 1 * (∑ x : Fin 1 → Bool, _) = 1 / 4 ∧ 2 ^ 1 * (∑ x : Fin 1 → Bool, _) = 0
  simp only [sumOne]; norm_num

-- A point mass has chi-square 3, with energy 1 from the first bit and 2 from the second.
private noncomputable def atom (x : Fin 2 → Bool) : ℝ := if x 0 || x 1 then 0 else 1
example : tail 1 1 atom atom = 2 ∧ tail 0 1 (parent atom) (parent atom) = 1 := by
  simp only [tail, pair, zero_add]
  change (2 : ℝ) ^ 1 * (∑ x : Fin 1 → Bool, _) = 2 ∧ _
  simp only [sumOne]
  norm_num [detail, parent, atom, Fin.snoc]

-- The point mass at the word 01 (first bit false, last bit true).
private noncomputable def at01 (x : Fin 2 → Bool) : ℝ := if !x 0 && x 1 then 1 else 0
-- The last-bit indicator statistic.
private noncomputable def lastInd (x : Fin 2 → Bool) : ℝ := if x 1 then 1 else 0

private theorem sumTwo (F : (Fin 2 → Bool) → ℝ) :
    (∑ x, F x) = F ![false, false] + F ![false, true] + F ![true, false] + F ![true, true] := by
  rw [← (finTwoArrowEquiv Bool).symm.sum_comp F, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, finTwoArrowEquiv_symm_apply]; ring

-- The prefix marginal of the retained first bit, read off through `marginal_eq`.
example : marginal 1 1 at01 (fun _ => false) = 1 ∧ marginal 1 1 at01 (fun _ => true) = 0 := by
  rw [marginal_eq, marginal_eq, sumTwo, sumTwo]
  refine ⟨?_, ?_⟩ <;>
  simp [at01, funext_iff, Fin.forall_fin_one]

-- The depth-one hybrid keeps the first bit and spreads the mass uniformly over the last bit:
-- mass 1/2 on each of 00 and 01, and zero elsewhere.
private theorem hyb01 (x : Fin 2 → Bool) : hybrid 1 1 at01 x = if x 0 then 0 else 1 / 2 := by
  cases h : x 0 <;>
  simp [hybrid, marginal, parent, at01, Fin.snoc, h]

example : hybrid 1 1 at01 ![false, false] = 1 / 2 ∧ hybrid 1 1 at01 ![false, true] = 1 / 2 ∧
    hybrid 1 1 at01 ![true, false] = 0 ∧ hybrid 1 1 at01 ![true, true] = 0 := by
  simp [hyb01]

-- Original minus hybrid expectation of the last-bit indicator is `+1/2`, and `test_tail`
-- identifies it with the matching detail sum.
example : (∑ x, at01 x * lastInd x) - ∑ x, hybrid 1 1 at01 x * lastInd x = 1 / 2 ∧
    tail 1 1 at01 (fun x => lastInd x / (2 : ℝ) ^ (1 + 1)) = 1 / 2 := by
  have hb : (∑ x, at01 x * lastInd x) - ∑ x, hybrid 1 1 at01 x * lastInd x = 1 / 2 := by
    rw [sumTwo, sumTwo]; simp [hyb01, at01, lastInd]; norm_num
  exact ⟨hb, ((test_tail (k := 1) (t := 1) at01 lastInd).1).symm.trans hb⟩
