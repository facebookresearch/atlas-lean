/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Nowhere-vanishing members of a pencil of polynomials over a prime field

If polynomials `f`, `g` over `ZMod p` have no common zero in `ZMod p`, then some linear combination
`a • f + b • g` vanishes nowhere on `ZMod p`. Each `x` rules out only the `p - 1` nonzero pairs
`(a, b)` on one line through the origin, while there are `p ^ 2 - 1` nonzero pairs in total and only
`p` points `x`.

## Main results

* `Polynomial.exists_eval_add_ne_zero_of_no_common_root`
-/

@[expose] public section

open Polynomial Finset

namespace Polynomial

/-- If `f` and `g` have no common root in `ZMod p`, there are `a`, `b` with
`eval x (C a * f + C b * g) ≠ 0` for every `x : ZMod p`. -/
theorem exists_eval_add_ne_zero_of_no_common_root (p : ℕ) [hp : Fact (Nat.Prime p)]
    (f g : Polynomial (ZMod p))
    (hfg : ∀ x : ZMod p, ¬(eval x f = 0 ∧ eval x g = 0)) :
    ∃ a b : ZMod p, ∀ x : ZMod p, eval x (C a * f + C b * g) ≠ 0 := by
  by_contra hall
  push Not at hall
  have hpp := hp.out
  have hp2 : p ≥ 2 := hpp.two_le
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have hfg' : ∀ x : ZMod p, eval x f ≠ 0 ∨ eval x g ≠ 0 := by
    intro x; by_contra h; push Not at h; exact hfg x ⟨h.1, h.2⟩
  have hall' : ∀ a b : ZMod p, ∃ x : ZMod p, a * eval x f + b * eval x g = 0 := by
    intro a b
    obtain ⟨x, hx⟩ := hall a b
    exact ⟨x, by simp only [eval_add, eval_mul, eval_C] at hx; exact hx⟩
  let fiber := fun x : ZMod p =>
    (Finset.univ (α := ZMod p × ZMod p)).filter
      (fun ab => ab ≠ (0, 0) ∧ ab.1 * eval x f + ab.2 * eval x g = 0)
  have fiber_bound : ∀ x : ZMod p, (fiber x).card ≤ p - 1 := by
    intro x
    have hx_or := hfg' x
    suffices h : (fiber x).card + 1 ≤ p by omega
    have h00 : ((0 : ZMod p), (0 : ZMod p)) ∉ fiber x := by
      simp [fiber]
    have hsub : insert (0, 0) (fiber x) ⊆
        (Finset.univ (α := ZMod p × ZMod p)).filter
          (fun ab => ab.1 * eval x f + ab.2 * eval x g = 0) := by
      intro ⟨a, b⟩ hab
      simp only [fiber, mem_insert, mem_filter, mem_univ, true_and] at hab ⊢
      rcases hab with h1 | h1
      · obtain ⟨ha, hb⟩ := Prod.mk.inj h1; rw [ha, hb]; ring
      · exact h1.2
    have hinscard : (insert (0, 0) (fiber x)).card = (fiber x).card + 1 :=
      Finset.card_insert_of_notMem h00
    have hfull_le : (insert (0, 0) (fiber x)).card ≤
        ((Finset.univ (α := ZMod p × ZMod p)).filter
          (fun ab => ab.1 * eval x f + ab.2 * eval x g = 0)).card :=
      Finset.card_le_card hsub
    rw [hinscard] at hfull_le
    calc (fiber x).card + 1
        ≤ ((Finset.univ (α := ZMod p × ZMod p)).filter
            (fun ab => ab.1 * eval x f + ab.2 * eval x g = 0)).card := hfull_le
      _ ≤ p := by
          rcases hx_or with hfx | hgx
          · have hinj : ∀ a1 ∈ (Finset.univ (α := ZMod p × ZMod p)).filter
                (fun ab => ab.1 * eval x f + ab.2 * eval x g = 0),
              ∀ a2 ∈ (Finset.univ (α := ZMod p × ZMod p)).filter
                (fun ab => ab.1 * eval x f + ab.2 * eval x g = 0),
              a1.2 = a2.2 → a1 = a2 := by
              intro ⟨a, b⟩ hab ⟨a', b'⟩ hab' heq
              simp only [mem_filter, mem_univ, true_and] at hab hab'
              have hb : b = b' := heq
              ext
              · have h1 : a * eval x f = -(b * eval x g) := by linear_combination hab
                have h2 : a' * eval x f = -(b' * eval x g) := by linear_combination hab'
                have h3 : a * eval x f = a' * eval x f := by rw [h1, h2, hb]
                exact mul_right_cancel₀ hfx h3
              · exact hb
            have := Finset.card_le_card_of_injOn (fun ab : ZMod p × ZMod p => ab.2)
              (fun _ _ => Finset.mem_univ _) (fun a ha b hb => hinj a ha b hb)
            rwa [Finset.card_univ, hcard] at this
          · have hinj : ∀ a1 ∈ (Finset.univ (α := ZMod p × ZMod p)).filter
                (fun ab => ab.1 * eval x f + ab.2 * eval x g = 0),
              ∀ a2 ∈ (Finset.univ (α := ZMod p × ZMod p)).filter
                (fun ab => ab.1 * eval x f + ab.2 * eval x g = 0),
              a1.1 = a2.1 → a1 = a2 := by
              intro ⟨a, b⟩ hab ⟨a', b'⟩ hab' heq
              simp only [mem_filter, mem_univ, true_and] at hab hab'
              have ha : a = a' := heq
              ext
              · exact ha
              · have h1 : b * eval x g = -(a * eval x f) := by linear_combination hab
                have h2 : b' * eval x g = -(a' * eval x f) := by linear_combination hab'
                have h3 : b * eval x g = b' * eval x g := by rw [h1, h2, ha]
                exact mul_right_cancel₀ hgx h3
            have := Finset.card_le_card_of_injOn (fun ab : ZMod p × ZMod p => ab.1)
              (fun _ _ => Finset.mem_univ _) (fun a ha b hb => hinj a ha b hb)
            rwa [Finset.card_univ, hcard] at this
  have sum_bound : ∑ x : ZMod p, (fiber x).card ≤ p * (p - 1) := by
    calc ∑ x : ZMod p, (fiber x).card
        ≤ ∑ _ : ZMod p, (p - 1) := Finset.sum_le_sum (fun x _ => fiber_bound x)
      _ = Fintype.card (ZMod p) * (p - 1) := by
          simp [Finset.sum_const, Finset.card_univ]
      _ = p * (p - 1) := by rw [hcard]
  have cover : p * p - 1 ≤ ∑ x : ZMod p, (fiber x).card := by
    have hS : (Finset.univ (α := ZMod p × ZMod p)).filter (fun ab => ab ≠ (0, 0))
        ⊆ Finset.univ.biUnion (fun x => fiber x) := by
      intro ⟨a, b⟩ hab
      simp only [mem_filter, mem_univ, true_and] at hab
      simp only [mem_biUnion, mem_univ, true_and]
      obtain ⟨x, hx⟩ := hall' a b
      exact ⟨x, mem_filter.mpr ⟨mem_univ _, hab, hx⟩⟩
    have hScard : ((Finset.univ (α := ZMod p × ZMod p)).filter (fun ab => ab ≠ (0, 0))).card
        = p * p - 1 := by
      rw [filter_ne', card_erase_of_mem (mem_univ _), card_univ, Fintype.card_prod, hcard]
    calc p * p - 1
        = ((Finset.univ (α := ZMod p × ZMod p)).filter (fun ab => ab ≠ (0, 0))).card :=
          hScard.symm
      _ ≤ (Finset.univ.biUnion (fun x => fiber x)).card := card_le_card hS
      _ ≤ ∑ x ∈ Finset.univ, (fiber x).card := card_biUnion_le
  have h1 : p * p - 1 ≤ p * (p - 1) := le_trans cover sum_bound
  have h2 : p * (p - 1) + p * 1 = p * p := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have h3 : p * p ≤ p * (p - 1) + 1 := Nat.le_add_of_sub_le h1
  linarith

end Polynomial
