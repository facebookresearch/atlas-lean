/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GibonacciCompositionSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.NatFib

/-! # Tests of the Gibonacci half-subsequence composition sum -/

namespace MetaMathlibExt

open scoped BigOperators

-- At m = 2 the positive root is excluded for Fibonacci seeds. Check n = 1 with the negative root.
private theorem fibonacci_m2_n1_neg_root : (gibonacciNumber 0 1 (2 * 1 + 2) : ℂ) = 3 ∧
    (1 / ((3 : ℂ) ^ (-1 : ℤ) * (-2))) *
      (∑ c : Composition 1, (-4 / 5 : ℂ) ^ (1 - c.length) *
        ∏ i : Fin c.length, (-(c.blocksFun i : ℂ) - 1)) = 3 := by
  constructor
  · norm_num [gibonacci_zero_one_eq_fib]
  · let c : Composition 1 := ⟨[1], by decide, by decide⟩
    have hu : (Finset.univ : Finset (Composition 1)) = {c} := by
      symm
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      simp [composition_card]
    rw [hu, Finset.sum_singleton]
    have hp : (∏ i : Fin c.length, (-(c.blocksFun i : ℂ) - 1)) =
        (c.blocks.map fun j : ℕ => -(j : ℂ) - 1).prod := by
      simpa only [Composition.blocksFun, List.get_eq_getElem, Composition.length] using
        Fin.prod_univ_fun_getElem c.blocks (fun j : ℕ => -(j : ℂ) - 1)
    norm_num [hp, c, Composition.length]

-- At m = 4, n = 3 and the positive root, the size-three part has weight zero.
-- Enumerate all four compositions; the two length-two terms are both -2/5.
private theorem fibonacci_m4_n3_pos_root : (gibonacciNumber 0 1 (2 * 3 + 4) : ℂ) = 55 ∧
    (20 ^ 2 / ((8 : ℂ) * (-2) ^ 3)) *
      (∑ c : Composition 3, (-1 / 5 : ℂ) ^ (3 - c.length) *
        ∏ i : Fin c.length, ((c.blocksFun i : ℂ) - 3)) = 55 := by
  constructor
  · norm_num [gibonacci_zero_one_eq_fib]
  · let a : Composition 3 := ⟨[3], by decide, by decide⟩
    let b : Composition 3 := ⟨[1, 2], by decide, by decide⟩
    let c : Composition 3 := ⟨[2, 1], by decide, by decide⟩
    let d : Composition 3 := ⟨[1, 1, 1], by decide, by decide⟩
    let e : Fin 4 → Composition 3 := ![a, b, c, d]
    have hi : Function.Injective e := by
      intro i j h
      have hblocks := congrArg Composition.blocks h
      fin_cases i <;> fin_cases j <;> first | rfl | simp [e, a, b, c, d] at hblocks
    let f : Fin 4 ≃ Composition 3 :=
      Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).mpr ⟨hi, by
        simp [composition_card]⟩)
    let w (x : Composition 3) : ℂ := (-1 / 5) ^ (3 - x.length) *
      ∏ i : Fin x.length, ((x.blocksFun i : ℂ) - 3)
    change _ * (∑ x : Composition 3, w x) = 55
    rw [← f.sum_comp, Fin.sum_univ_four]
    change _ * (w a + w b + w c + w d) = 55
    have hp (x : Composition 3) :
        (∏ i : Fin x.length, ((x.blocksFun i : ℂ) - 3)) =
          (x.blocks.map fun j : ℕ => (j : ℂ) - 3).prod := by
      simpa only [Composition.blocksFun, List.get_eq_getElem, Composition.length] using
        Fin.prod_univ_fun_getElem x.blocks (fun j : ℕ => (j : ℂ) - 3)
    norm_num [w, hp, a, b, c, d, Composition.length]

example : (gibonacciNumber 0 1 (2 * 1 + 2) : ℂ) =
    (1 / ((3 : ℂ) ^ (-1 : ℤ) * (-2))) *
      (∑ c : Composition 1, (-4 / 5 : ℂ) ^ (1 - c.length) *
        ∏ i : Fin c.length, (-(c.blocksFun i : ℂ) - 1)) := by
  have h := gibonacci_two_mul_add_eq_composition_sum 0 1 (by decide) (by decide)
    (Or.inr (by decide)) 2 (-1) (by norm_num)
    (Or.inr (by norm_num [gibonacci_zero_one_eq_fib])) 1 (by decide)
  norm_num [gibonacci_zero_one_eq_fib, neg_one_mul] at h ⊢
  exact h

end MetaMathlibExt
