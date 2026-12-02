/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DucciSequence
import Mathlib.Tactic.FinCases

open MathlibExt.NumberTheory.DucciWanted

-- The range starts at zero even for the smallest exponent.
example : (Nat.choose 4 0 : ZMod 5) = 1 :=
  (choose_prime_pow_sub_one_mod 5 1 0 (by decide) (by decide) (by decide)).trans (pow_zero _)

-- An odd interior index can itself be divisible by the modulus.
example : (Nat.choose 8 3 : ZMod 3) = -1 :=
  (choose_prime_pow_sub_one_mod 3 2 3 (by decide) (by decide) (by decide)).trans (by decide)

-- At the upper endpoint for p = 2 the odd power of -1 has residue one.
example : (Nat.choose 7 7 : ZMod 2) = 1 :=
  (choose_prime_pow_sub_one_mod 2 3 7 (by decide) (by decide) (by decide)).trans (by decide)

-- The endpoints of the first admissible row both have residue one.
example : (Nat.choose 6 0 : ZMod 3) = 1 :=
  (choose_prime_pow_sub_mod 3 2 0 (by decide) (by decide) (by decide) (by decide)).trans (by decide)

example : (Nat.choose 6 6 : ZMod 3) = 1 :=
  (choose_prime_pow_sub_mod 3 2 6 (by decide) (by decide) (by decide) (by decide)).trans (by decide)

-- With k = 3, divisibility by p alone does not give a nonzero residue.
example : (Nat.choose 18 3 : ZMod 3) = 0 :=
  (choose_prime_pow_sub_mod 3 3 3 (by decide) (by decide) (by decide) (by decide)).trans (by decide)

example : (Nat.choose 18 9 : ZMod 3) = -1 :=
  (choose_prime_pow_sub_mod 3 3 9 (by decide) (by decide) (by decide) (by decide)).trans (by decide)

-- Three different indices contribute to the same cyclic coefficient.
example : ducciCoeff 2 4 1 = 1 + 6 + 1 := by
  rw [ducciCoeff_eq_sum]
  decide

-- The alternating sum 4 - 0 + 2 - 0 vanishes modulo six.
example : ∃ y : Fin 4 → ZMod 6, ducciMap 6 4 y = ![4, 0, 2, 0] := by
  obtain ⟨y, hy⟩ := (ducci_pred_iff 6 4 (by decide) ![4, 0, 2, 0]).2 (by decide)
  exact ⟨y, funext fun i => (ducciMap_apply 6 4 y i).trans (hy i)⟩

-- At modulus zero the alternating sum is an integer, even at the smallest admissible length.
example : ¬ ∃ y : Fin 2 → ZMod 0, ducciMap 0 2 y = ![1, -1] := by
  rintro ⟨y, hy⟩
  have h := (ducci_pred_iff 0 2 (by decide) ![1, -1]).1
    ⟨y, fun i => (ducciMap_apply 0 2 y i).symm.trans (congrFun hy i)⟩
  exact (by decide : ¬ ∑ i : Fin 2, (-1 : ZMod 0) ^ i.val * ![1, -1] i = 0) h

private theorem ducciMap_six_two_vec (a b : ZMod 6) :
    ducciMap 6 2 ![a, b] = ![a + b, a + b] := by
  funext i
  fin_cases i
  · rw [ducciMap_apply]
    rfl
  · rw [ducciMap_apply]
    exact add_comm b a

-- The orbit starts with (0,1), (1,1), then alternates between (2,2) and (4,4).
example : ducciMaxLength 6 2 = 2 := by
  let f := ducciMap 6 2
  let u := ducciBasic 6 2
  have h₀ : u = ![0, 1] := by
    funext i
    fin_cases i <;> rw [show u _ = ducciBasic 6 2 _ from rfl, ducciBasic_apply] <;> decide
  have h₁ : f^[1] u = ![1, 1] := by
    rw [Function.iterate_one, h₀]
    exact (ducciMap_six_two_vec 0 1).trans (by decide)
  have hadd (r : ℕ) (a b : ZMod 6) (hr : f^[r] u = ![a, b]) :
      f^[r + 1] u = ![a + b, a + b] := by
    rw [Function.iterate_succ_apply', hr]
    exact ducciMap_six_two_vec a b
  have h₂ : f^[2] u = ![2, 2] := (hadd 1 1 1 h₁).trans (by decide)
  have h₃ : f^[3] u = ![4, 4] := (hadd 2 2 2 h₂).trans (by decide)
  have h₄ : f^[4] u = ![2, 2] := (hadd 3 4 4 h₃).trans (by decide)
  have htail (t : ℕ) : f^[t + 2] u = ![2, 2] ∨ f^[t + 2] u = ![4, 4] := by
    induction t with
    | zero => exact Or.inl h₂
    | succ t ih =>
      rw [show t + 1 + 2 = (t + 2) + 1 by omega]
      rcases ih with h | h
      · exact Or.inr ((hadd (t + 2) 2 2 h).trans (by decide))
      · exact Or.inl ((hadd (t + 2) 4 4 h).trans (by decide))
  refine ducciMaxLength_eq_of_first_return (β := 2) (by decide) (h₄.trans h₂.symm) ?_
  intro r s hs hrs
  change f^[r + s] u = f^[r] u at hrs
  by_contra! hsmall
  have hr : r = 0 ∨ r = 1 := by omega
  by_cases htotal : 2 ≤ r + s
  · have h := htail (r + s - 2)
    rw [Nat.sub_add_cancel htotal, hrs] at h
    rcases hr with rfl | rfl
    · rw [Function.iterate_zero_apply, h₀] at h
      exact (by decide : ¬(![0, (1 : ZMod 6)] = ![2, 2] ∨ ![0, (1 : ZMod 6)] = ![4, 4])) h
    · rw [h₁] at h
      exact (by decide : ¬(![1, (1 : ZMod 6)] = ![2, 2] ∨ ![1, (1 : ZMod 6)] = ![4, 4])) h
  · have hr₀ : r = 0 := by omega
    have hsum : r + s = 1 := by omega
    rw [hsum, hr₀, Function.iterate_zero_apply, h₁, h₀] at hrs
    exact (by decide : ![1, 1] ≠ (![0, 1] : Fin 2 → ZMod 6)) hrs

example : ducciMaxLength 6 2 = 2 := by
  exact ducciMaxLength_eq_prime_pow 6 2 2 1 1 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

-- An odd prime with trivial second Chinese remainder coordinate.
example : ducciMaxLength 3 6 = 3 := by
  exact ducciMaxLength_eq_prime_pow 3 6 3 1 2 1 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
