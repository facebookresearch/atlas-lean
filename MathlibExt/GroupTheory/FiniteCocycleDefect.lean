/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# A sharp averaging estimate for approximate real cocycles

Average over the first group variable. Right translation permutes the summands, while
normalization removes the identity summand from the error. The estimate works for a family
of maps even without the action laws. Cyclic groups acting on one point give sharpness.
-/

public section

open Finset

namespace MathlibExt.GroupTheory

/-- Let `G` be a finite group written additively, of order `N`, and `T` a `G`-indexed
family of self-maps of `X`. Suppose `c 0 x = 0` and, for fixed `h, x`, the absolute defect
of `c (g + h) x = c g (T h x) + c h x` is at most `ε h x` for every `g`. Then one real
transfer function `u` approximates every `c h x` by `u x - u (T h x)` with error at most
`(N - 1) / N` times `ε h x`. No commutativity or action laws are required. -/
theorem exists_transfer_of_finite_cocycle_defect {G X : Type*} [AddGroup G] [Fintype G]
    (T : G → X → X) (c ε : G → X → ℝ) (hzero : ∀ x, c 0 x = 0)
    (hdef : ∀ g h x, |c (g + h) x - c g (T h x) - c h x| ≤ ε h x) :
    ∃ u : X → ℝ, ∀ h x, |u x - u (T h x) - c h x| ≤
      ((Fintype.card G : ℝ) - 1) / Fintype.card G * ε h x := by
  classical
  let N : ℝ := Fintype.card G
  have hN : 0 < N := by
    unfold N
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)
  let s (x : X) := ∑ g, c g x
  refine ⟨fun x => s x / N, ?_⟩
  intro h x
  let D (g : G) := c (g + h) x - c g (T h x) - c h x
  have shift : (∑ g, c (g + h) x) = s x :=
    Equiv.sum_comp (Equiv.addRight h) (fun g => c g x)
  have total : (∑ g ∈ univ.erase (0 : G), D g) = s x - s (T h x) - N * c h x := by
    rw [sum_erase_eq_sub (mem_univ (0 : G)), show D 0 = 0 by simp [D, hzero], sub_zero]
    unfold D
    rw [sum_sub_distrib, sum_sub_distrib, shift, sum_const, card_univ, nsmul_eq_mul]
  have bound : |s x - s (T h x) - N * c h x| ≤ (N - 1) * ε h x := by
    rw [← total]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _g ∈ univ.erase (0 : G), ε h x := sum_le_sum fun g _ => hdef g h x
      _ = _ := by
        rw [sum_const, card_erase_of_mem (mem_univ (0 : G)), card_univ, nsmul_eq_mul,
          Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  change |s x / N - s (T h x) / N - c h x| ≤ (N - 1) / N * ε h x
  have eq : s x / N - s (T h x) / N - c h x = (s x - s (T h x) - N * c h x) / N := by
    rw [sub_div, sub_div, mul_div_cancel_left₀ _ hN.ne']
  rw [eq, abs_div, abs_of_pos hN, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right bound hN.le

/-- For each positive `n`, the cyclic group of order `n` has a normalized real function
with additive defect at most one for which every transfer on the one-point space incurs
error at least `(n - 1) / n` at some group element. -/
theorem cyclic_cocycle_defect_sharp (n : ℕ) [NeZero n] :
    ∃ c : ZMod n → ℝ, c 0 = 0 ∧ (∀ g h, |c (g + h) - c g - c h| ≤ 1) ∧
      ∀ u : Unit → ℝ, ∃ h, ((n : ℝ) - 1) / n ≤ |u () - u () - c h| := by
  have hn : 0 < n := NeZero.pos n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let c (g : ZMod n) : ℝ := g.val / (n : ℝ)
  refine ⟨c, by simp [c], ?_, ?_⟩
  · intro g h
    unfold c
    rw [← sub_div, ← sub_div, abs_div, abs_of_pos hn', div_le_iff₀ hn', one_mul]
    by_cases hlt : g.val + h.val < n
    · rw [ZMod.val_add_of_lt hlt, Nat.cast_add]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have hle := le_of_not_gt hlt
      rw [ZMod.val_add_of_le hle, Nat.cast_sub hle, Nat.cast_add]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro u
    refine ⟨((n - 1 : ℕ) : ZMod n), ?_⟩
    rw [sub_self, zero_sub, abs_neg]
    unfold c
    rw [ZMod.val_natCast_of_lt (by omega : n - 1 < n), Nat.cast_sub hn, Nat.cast_one]
    exact le_abs_self _

end MathlibExt.GroupTheory
