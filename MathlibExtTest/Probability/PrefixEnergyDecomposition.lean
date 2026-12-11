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
