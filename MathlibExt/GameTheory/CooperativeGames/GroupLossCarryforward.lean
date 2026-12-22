/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! # Consolidating asymmetric profit and loss carryforwards -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.GroupLossCarryforward
open Finset

/-- **Charged base to date with full loss carryforward but no carryback.** The path $p_t$
gives cumulative operating profit, with zero at date zero. Past charges are never
refunded. Any retained loss offsets subsequent profit until that loss is exhausted.
The unpaid loss inventory is the charged base less cumulative profit; new assessed
profit is the increase of the charged base. There is no expiry or interest adjustment.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §12.1, p. 204, describes coalition worth.
The carryforward account used to value consolidation is defined here. -/
def assessed (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => max (assessed p t) (p (t + 1))

/-- **The value of consolidating carryforwards is determined by coincident peaks.** For
two cumulative profit paths starting at zero and nonnegative weakly decreasing date
weights, extend the weights by zero immediately after the last payment. At every date
let $g_t$ be the sum of separate assessed bases minus the combined assessed base. Each
$g_t$ is nonnegative, vanishing precisely when both cumulative profit paths reach their
respective running maxima at a common date up to $t$. The discounted saving is the sum
of the products of $g_t$ with the weight drops after those dates. It is zero exactly
when every strictly positive weight drop has such a common peak. An assessment at a
date is the positive part of that period's profit less the preceding loss inventory.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §12.1, p. 204, concerns joint value. The
no-carryback timing dividend and its equality criterion are derived here. -/
theorem consolidation (p q w : ℕ → ℝ) (p0 : p 0 = 0) (q0 : q 0 = 0) (n : ℕ)
    (down : ∀ j < n, w (j + 1) ≤ w j) (terminal : w n = 0) :
    let joint := fun j => p j + q j
    let g := fun j => assessed p j + assessed q j - assessed joint j
    let pay := fun f => ∑ j ∈ range n, w j * (assessed f (j + 1) - assessed f j)
    let common := fun j => ∃ t ≤ j, p t=assessed p j ∧ q t=assessed q j
    (∀ j, 0 ≤ g j ∧ (g j=0 ↔ common j)) ∧
      pay p + pay q - pay joint=(∑ j ∈ range n, (w j - w (j + 1)) * g (j + 1)) ∧
      pay joint ≤ pay p + pay q ∧
      (pay joint=pay p + pay q ↔ ∀ j < n, w (j + 1)<w j → common (j + 1)) ∧
      ∀ j, assessed joint (j + 1) - assessed joint j=
        max 0 ((joint (j + 1) - joint j) - (assessed joint j - joint j)) := by
  intro joint g pay common
  have bound f (start : f 0=0) j : ∀ t ≤ j, f t ≤ assessed f j := by
    induction j with
    | zero => intro t ht; simp_all [assessed]
    | succ j ih => intro t ht; rcases Nat.lt_or_eq_of_le ht with l|r
                   · exact (ih _ (by omega)).trans (le_max_left ..)
                   · simp [r, assessed]
  have att f (start : f 0=0) j : ∃ t ≤ j, f t=assessed f j := by
    induction j with
    | zero => exact ⟨0, le_rfl, start⟩
    | succ j ih => rcases le_total (assessed f j) (f (j + 1)) with l|l
                   · exact ⟨_, le_rfl, (max_eq_right l).symm⟩
                   · obtain ⟨t, h, e⟩ := ih; exact ⟨t, by omega, e.trans (max_eq_left l).symm⟩
  have joint0 : joint 0=0 := by simp [joint, p0, q0]
  have relation j : 0 ≤ g j ∧ (g j=0 ↔ common j) := by
    obtain ⟨t, h, eq⟩ := att joint joint0 j
    have a := bound p p0 j t h; have b := bound q q0 j t h; dsimp [joint] at eq
    have nn : 0 ≤ g j := by dsimp [g, joint]; linarith only [eq, a, b]
    refine ⟨nn,⟨?_, ?_⟩⟩
    · intro zero; refine ⟨t, h, ?_, ?_⟩ <;> dsimp [g, joint] at zero <;>
        linarith only [eq, a, b, zero]
    · rintro ⟨u, hu, ep, eq'⟩; have s := bound joint joint0 j u hu; dsimp [joint] at s
      dsimp [g, joint] at nn ⊢; linarith only [ep, eq', s, nn]
  have ibp t : (∑ j ∈ range t, w j * (g (j + 1) - g j))=
      (∑ j ∈ range t, (w j - w (j + 1)) * g (j + 1)) + w t * g t := by
    induction t with
    | zero => simp [g, assessed]
    | succ j ih =>
      rw [sum_range_succ, sum_range_succ (fun i => (w i - w (i + 1)) * g (i + 1)), ih]; ring
  have difference : pay p + pay q - pay joint=∑ j ∈ range n, (w j - w (j + 1)) * g (j + 1) := by
    calc
      _ = ∑ j ∈ range n, w j * (g (j + 1) - g j) := by
        dsimp [pay, g]; rw [← sum_add_distrib,← sum_sub_distrib]
        apply sum_congr rfl; intro i _; ring
      _ = _ := by rw [ibp, terminal]; ring
  have pos i (hi : i ∈ range n) :=
    mul_nonneg (sub_nonneg.mpr (down i (mem_range.mp hi))) (relation (i + 1)).1
  refine ⟨relation, difference, by linarith only [difference, sum_nonneg pos],⟨?_, ?_⟩, ?_⟩
  · intro eq j jn l; have zero := (sum_eq_zero_iff_of_nonneg pos).1
        (by linarith only [difference, eq]) j (mem_range.mpr jn)
    exact (relation _).2.1 ((mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr l.ne'))
  · intro all; have zero : (∑ j ∈ range n, (w j - w (j + 1)) * g (j + 1))=0 := by
      apply sum_eq_zero; intro i hi; rcases lt_or_eq_of_le (down i (mem_range.mp hi)) with l|e
      · rw [(relation _).2.2 (all i (mem_range.mp hi) l), mul_zero]
      · rw [e, sub_self, zero_mul]
    linarith only [difference, zero]
  · intro j; rw [assessed]; grind

end MathlibExt.GameTheory.GroupLossCarryforward
