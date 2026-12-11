/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.TwoStateParityTests
import Mathlib.Tactic

/-! # Full parity versus a genuine state reset

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §7.1.1, p. 214 and §8.2.1, pp. 291–292. The finite examples and
separation of permutation and unrestricted width-two advantages below are supplied here.
-/

open TwoStateParityTests Finset

-- Keeping/flipping the state on false/true reads the full parity, not just one coordinate.
example : ∀ x : Fin 3 → Bool, run 3 (fun _ b s => xor b s) false x =
    xor (xor (x 0) (x 1)) (x 2) := by decide +kernel

private def andProg (_ : Fin 2) (b s : Bool) := b && s
private def atom (x : Fin 2 → Bool) : ℝ := if x = (fun _ => true) then 1 else 0
private theorem sumTwo (F : (Fin 2 → Bool) → ℝ) :
    (∑ x, F x) = ∑ a : Bool, ∑ b : Bool, F ![a, b] := by
  let e := piFinTwoEquiv (fun _ => Bool)
  rw [← e.symm.sum_comp F, Fintype.sum_prod_type]; rfl

-- On actual input false, AND resets both states; on true, the previous state survives.
-- A point mass on 11 is accepted surely by AND but uniform is accepted only 1/4 of the time.
example : reset (andProg 1 false) = 1 ∧ slope (andProg 1 false) = 0 ∧
    slope (andProg 1 true) = 1 ∧ advantage atom andProg true = 3 / 4 := by
  have h (x : Fin 2 → Bool) : run 2 andProg true x = (x 0 && x 1) := by revert x; decide
  norm_num [reset, slope, stateSign, andProg, advantage, gap, sumTwo, h, atom, funext_iff,
    Fin.forall_fin_two, Fintype.sum_bool]

-- For the same point mass the maximum over permutation programs is only 1/2. This is less
-- than the 3/4 witnessed above by an unrestricted width-two program on the same two bits.
example : IsGreatest {v | ∃ (T : Fin 2 → Bool → Bool → Bool) (s : Bool),
    (∀ j b, Function.Bijective (T j b)) ∧ advantage atom T s = v} (1 / 2) := by
  have norm : ∑ x, atom x = 1 := by simp [atom]
  obtain ⟨M, _, _, h⟩ := maximum atom (fun x => by simp [atom]; split_ifs <;> norm_num) norm
    (by decide)
  have one : |gap atom (chi M)| = 1 := by
    have ev : gap atom (chi M) = chi M (fun _ => true) := by
      simp only [gap, atom, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    rw [ev, chi, Finset.abs_prod]; simp [apply_ite abs]
  rwa [one] at h

-- At length zero even a point mass cannot produce an advantage: both measures coincide.
example (T : Fin 0 → Bool → Bool → Bool) (s : Bool) : advantage (fun _ => 1) T s = 0 := by
  simp [advantage, gap]
