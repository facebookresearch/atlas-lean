/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # A critical exchange in a queue with two possible holding-cost technologies -/

@[expose] public section
namespace MathlibExt.GameTheory.PairQueueTechnologyMirror
open Finset

/-- **Queue positions available after a bounded number of adjacent exchanges.** There
are $n$ interchangeable regular jobs between two distinguished jobs, initially at
positions zero and $n+1$. A revision either keeps the queue or transposes two
neighboring positions. Only the two distinguished positions need recording. The
exchange budget applies to each realized queue, not just on average across a lottery.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares alternative
actions. The queue restrictions are defined here. -/
inductive reachable (n : ℕ) : ℕ → ℕ → ℕ → Prop
  | initial : reachable n 0 0 (n + 1)
  | keep {t i j} : reachable n t i j → reachable n (t + 1) i j
  | exchange {t i j} (k : ℕ) : k≤n → reachable n t i j → reachable n (t + 1)
      (if i=k then k + 1 else if i=k + 1 then k else i)
      (if j=k then k + 1 else if j=k + 1 then k else j)

/-- **One further permitted exchange cuts worst queue regret by a fixed amount.**
Use two possible technologies, globally interchanging duration and holding rate.
The distinguished jobs have pairs $(1,2)$ and $(2,1)$; every intervening job has
$(s,s)$ for the same $s>0$. Take the pairwise delay-cost comparison as given:
reversing a distinguished pair costs three, and reversing a distinguished/regular
pair costs $s$, relative to the cheaper ordering in that technology. Before learning
the technology choose any finite lottery of queues within the exchange budget.
At $n$ exchanges its least worst expected regret is $ns+3$; at $n+1$ it is $ns+3/2$.
The first is attained without reversing the two distinguished jobs. The second is
attained by a fair lottery on two queues differing by their adjacent transposition.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns comparisons
of alternatives. The robust queue frontier at the two budgets is derived here. -/
theorem critical (n : ℕ) (s : ℝ) (size : 0 < s) :
    let old := fun i j : ℕ =>
      s * ((i + (n + 1 - j) - (if j < i then 2 else 0) : ℕ) : ℝ) + (if j < i then 3 else 0)
    let G := 2 * (n : ℝ) * s + 3
    let risk := fun {T : Type} [Fintype T] (p : T → ℝ) (i j : T → ℕ) =>
      max (∑ t, p t * old (i t) (j t)) (∑ t, p t * (G - old (i t) (j t)))
    let feasible := fun k B => ∃ (T : Type) (_ : Fintype T) (p : T → ℝ) (i j : T → ℕ),
      (∀ t, 0≤p t ∧ reachable n k (i t) (j t)) ∧ (∑ t, p t)=1 ∧ risk p i j≤B
    (∀ B, feasible n B ↔ (n : ℝ) * s + 3≤B) ∧
      (∀ B, feasible (n + 1) B ↔ (n : ℝ) * s + 3 / 2≤B) ∧
        reachable n n n (n + 1) ∧ reachable n (n + 1) (n + 1) n := by
  classical
  intro old G risk feasible
  have invariant {k i j} (ok : reachable n k i j) (lim : k≤n) :
      i<j ∧ j≤n + 1 ∧ i + n + 1≤j + k := by
    induction ok with
    | initial => omega
    | keep h ih => obtain ⟨a, b, c⟩ := ih (by omega); omega
    | exchange m bound h ih =>
      obtain ⟨a, b, c⟩ := ih (by omega); split_ifs <;> omega
  have climb k (lim : k≤n) : reachable n k k (n + 1) := by
    induction k with
    | zero => exact .initial
    | succ k ih =>
      have h := reachable.exchange k (by omega) (ih (by omega))
      simpa [show n + 1≠k by omega, show n≠k by omega] using h
  have near := climb n le_rfl
  have far : reachable n (n + 1) (n + 1) n := by
    simpa using reachable.exchange n le_rfl near
  have costNear : old n (n + 1)=(n : ℝ) * s := by simp [old, mul_comm]
  have costFar : old (n + 1) n=(n : ℝ) * s + 3 := by
    dsimp [old]; simp only [Nat.lt_succ_self,↓reduceIte]
    rw [show n + 1 + (n + 1 - n) - 2=n by omega]; ring
  refine ⟨?_, ?_, near, far⟩
  · intro B; constructor
    · rintro ⟨T, inst, p, i, j, ok, mass, ub⟩
      have bound t : old (i t) (j t)≤(n : ℝ) * s := by
        obtain ⟨lt, room, count⟩ := invariant (ok t).2 le_rfl
        have len : i t + (n + 1 - j t)≤n := by omega
        dsimp [old]; simp only [not_lt_of_ge lt.le,↓reduceIte, Nat.sub_zero, add_zero]
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast len) size.le
      have z := sum_le_sum (s := univ) (fun t _ => mul_le_mul_of_nonneg_left
        (show (n : ℝ) * s + 3≤G - old (i t) (j t) by dsimp [G]; linarith only [bound t]) (ok t).1)
      rw [← sum_mul, mass, one_mul] at z; exact z.trans ((le_max_right ..).trans ub)
    · intro ub; refine ⟨Unit, inferInstance, fun _ => 1, fun _ => n, fun _ => n + 1,
        fun _ => ⟨by norm_num, near⟩, by simp, ?_⟩
      dsimp only [risk]; simp only [Fintype.sum_unique, one_mul, costNear]; dsimp [G]
      apply max_le <;> linarith
  · intro B; constructor
    · rintro ⟨T, inst, p, i, j, _, mass, ub⟩; obtain ⟨a, b⟩ := max_le_iff.mp ub
      have total : (∑ t, p t * old (i t) (j t)) + (∑ t, p t * (G - old (i t) (j t)))=G := by
        simp_rw [mul_sub]; rw [sum_sub_distrib,← sum_mul, mass, one_mul]; ring
      dsimp [G] at total; linarith only [a, b, total]
    · intro ub; refine ⟨Bool, inferInstance, fun _ => 1 / 2, fun t => if t then n else n + 1,
        fun t => if t then n + 1 else n, ?_, ?_, ?_⟩
      · intro t; cases t <;> exact ⟨by norm_num, by first | exact far | exact .keep near⟩
      · rw [Fintype.sum_bool]; norm_num
      · dsimp only [risk]
        simp only [Fintype.sum_bool, Bool.false_eq_true,↓reduceIte, costFar, costNear]
        dsimp [G]
        apply max_le <;> linarith only [ub]

end MathlibExt.GameTheory.PairQueueTechnologyMirror
