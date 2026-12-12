/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-! # Exact memory cost of switches in a fixed schedule -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PolicyMemoryWindows

open Finset

/-- **Memory window of a scheduled action.** At time $t$ the loss can see the current action
and $m$ past actions, listed from newest to oldest. Times before zero use the initial action;
thus index $j$ returns the action at $\max(0,t-j)$. A frozen comparison window uses $a_t$
at every index. Only losses caused by changing the window are compared here.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 18.8, p. 332, asks about policies facing
bounded-memory losses. The padded window convention is defined here. -/
def window {I : Type*} (a : ℕ → I) (m t : ℕ) (j : Fin (m + 1)) := a (t - j.val)

private theorem flat {I : Type*} (a : ℕ → I) (l d : ℕ)
    (h : ∀ s, l ≤ s → s < l + d → a (s + 1) = a s) : a (l + d)=a l := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, h (l + d) (by omega) (by omega)]
    exact ih (fun s lo hi => h s lo (by omega))

/-- **A window differs exactly on the union of switch intervals.** Suppose times are
$0,\ldots,n-1$ and a switch occurs between $s$ and $s+1$. Its active times are $s+1$ through
$\min(n,s+1+m)-1$. The actual and frozen windows differ exactly in the union of these sets.
Consequently there are at most $m$ affected times per switch; nearby switches may share
affected times. Zero memory, an empty horizon and a constant schedule are allowed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 18.8, p. 332, uses fixed-action blocks.
The exact window union for an arbitrary schedule is proved here. -/
theorem affected {I : Type*} [DecidableEq I] (a : ℕ → I) (n m : ℕ) :
    let S := (range n).filter (fun s => s + 1 < n ∧ a (s + 1) ≠ a s)
    let U := S.biUnion (fun s => Ico (s + 1) (min n (s + 1 + m)))
    (∀ t < n, t ∈ U ↔ window a m t ≠ fun _ => a t) ∧ U.card ≤ S.card * m := by
  classical
  intro S U; constructor
  · intro t ht; constructor
    · intro mem same; obtain ⟨s, hs, hm⟩ := mem_biUnion.mp mem
      obtain ⟨l, r⟩ := mem_Ico.mp hm; have rm := r.trans_le (min_le_right ..)
      let j : Fin (m + 1) := ⟨t - s, by omega⟩; let k : Fin (m + 1) := ⟨t - (s + 1), by omega⟩
      have a₁ := congrFun same j; have a₂ := congrFun same k
      change a (t - (t - s))=a t at a₁; change a (t - (t - (s + 1)))=a t at a₂
      rw [Nat.sub_sub_self (by omega)] at a₁; rw [Nat.sub_sub_self l] at a₂
      exact (mem_filter.mp hs).2.2 (a₂.trans a₁.symm)
    · intro diff; by_contra missing; apply diff; funext j; let l := t - j.val
      have jt := j.isLt; have e : l + (t - l)=t := by dsimp [l]; omega
      have z := flat a l (t - l) (by
        intro s lo hi; rw [e] at hi; by_contra no; apply missing; apply mem_biUnion.mpr
        refine ⟨s, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, no⟩,
          mem_Ico.mpr ⟨by omega, ?_⟩⟩
        apply lt_min ht; dsimp [l] at lo; omega)
      rw [e] at z; exact z.symm
  · apply card_biUnion_le.trans; calc
      _ ≤ ∑ _s ∈ S, m := sum_le_sum (fun i _ => by rw [Nat.card_Ico]; omega)
      _ = _ := by simp

/-- **Attained worst memory correction.** At each time $t$ let the loss of any window range
from zero to $c_t≥0$. The greatest possible sum of actual loss minus frozen-action loss is
exactly the sum of $c_t$ on affected times, not the sum over switches with multiplicities.
One time-indexed loss table attains the whole bound simultaneously. No assumption is made
that losses at different times come from the same stationary function.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 18.8, p. 332, concerns bounded-memory
policy regret. The sharp schedule-dependent correction is proved here. -/
theorem sharp {I : Type*} [DecidableEq I] (a : ℕ → I) (n m : ℕ) (c : ℕ → ℝ) (nc : ∀ t, 0 ≤ c t) :
    let S := (range n).filter (fun s => s + 1 < n ∧ a (s + 1) ≠ a s)
    let U := S.biUnion (fun s => Ico (s + 1) (min n (s + 1 + m)))
    let D := fun (f : ℕ → (Fin (m + 1) → I) → ℝ) => ∑ t ∈ range n,
      (f t (window a m t) - f t (fun _ => a t))
    IsGreatest {z : ℝ | ∃ f, (∀ t v, f t v ∈ Set.Icc 0 (c t)) ∧ D f=z} (∑ t ∈ U, c t) := by
  classical
  intro S U D
  have id := (affected a n m).1; change ∀ t < n, t ∈ U ↔ _ at id
  have sub : U ⊆ range n := by
    intro t ht; obtain ⟨s, _, h⟩ := mem_biUnion.mp ht
    exact mem_range.mpr ((mem_Ico.mp h).2.trans_le (min_le_left ..))
  have sum : (∑ t ∈ U, c t) = ∑ t ∈ range n, if t ∈ U then c t else 0 := by
    rw [sum_ite_mem, inter_eq_right.mpr sub]
  rw [sum]; constructor
  · let f := fun t (v : Fin (m + 1) → I) => if v = (fun _ => a t) then 0 else c t
    refine ⟨f, fun t v => by dsimp [f]; split_ifs <;> simp [nc], ?_⟩
    dsimp [D, f]; apply sum_congr rfl; intro t ht; have h := id t (mem_range.mp ht)
    split_ifs <;> grind
  · rintro _ ⟨f, h, rfl⟩; apply sum_le_sum; intro t ht; split_ifs with yes
    · linarith [(h t (window a m t)).2, (h t (fun _ => a t)).1]
    · have same := not_not.mp (mt (id t (mem_range.mp ht)).2 yes); rw [same]; simp

end MathlibExt.GameTheory.PolicyMemoryWindows
