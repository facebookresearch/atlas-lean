/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Minimax stationarity of a finite time window

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk rows and Definition 2.50, pp. 35–37; §6.1.1, Definition 6.2, p. 169. Vadhan
gives finite transition rows, stationarity and event distance. The minimax weighting and sharp
path witnesses for a time-averaged law are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.WindowStationarityMinimax
open Finset

/-- **Defect of a weighted time window on one event.** If the successive event
probabilities of a walk are $a_0,\ldots,a_n$, advancing the window by one step changes
its event probability by this weighted sum. No stationary initial law is assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk rows and Definition 2.50, pp. 35–37; §6.1.1, Definition 6.2, p. 169. Vadhan
evolves an initial distribution by a walk matrix. This is the one-step change of a mixture over
observation times. -/
noncomputable def defect {n : ℕ} (w : Fin n → ℝ) (a : Fin (n + 1) → ℝ) :=
  ∑ k,w k*(a k.succ-a k.castSucc)

/-- **Realizing a bounded profile.** On a deterministic finite path ending in an
absorbing last state, read a bounded score at the visited position. After $n$ or fewer
steps its value is exactly the corresponding profile entry. When the profile is Boolean
this is an ordinary event indicator, so the sharp tests below require no randomized scores.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk rows and Definition 2.50, pp. 35–37; §6.1.1, Definition 6.2, p. 169. The book
permits directed walks. This path realizes extremal event-time profiles for the window problem.
-/
def next {n : ℕ} (k : Fin (n + 1)) : Fin (n + 1) := ⟨min (k.val+1) n,by omega⟩

/-- **Uniform weights are the unique minimax weights.** For a positive window length,
uniform time weights give a one-step defect at most $1/n$ on every bounded score profile.
Conversely, any normalized nonnegative weights satisfying this guarantee on all zero–one
profiles must be uniform: a step profile isolates each individual weight. Testing just the
deterministic path suffices for necessity. This bounds a stationarity residual, not distance
to any particular stationary distribution and not a mixing time.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk rows and Definition 2.50, pp. 35–37; §6.1.1, Definition 6.2, p. 169.
Definition 6.2 measures discrepancies by event probabilities. The worst-window bound and
uniqueness of the minimizing weights are derived here. -/
theorem minimax (n : ℕ) [NeZero n] (w : Fin n → ℝ) (hw : ∀ k, 0 ≤ w k) (norm : ∑ k, w k = 1) :
    (∀ t : Fin (n + 1),(next^[t.val]) (0 : Fin (n + 1))=t) ∧
    (∀ a : Fin (n + 1) → ℝ,(∀ k,0 ≤ a k ∧ a k ≤ 1) → |defect (fun _ ↦ 1/(n:ℝ)) a| ≤ 1/n) ∧
      ((∀ a : Fin (n + 1) → ℝ,(∀ k,a k=0 ∨ a k=1) → |defect w a| ≤ 1/n) ↔ ∀ k,w k=1/n) := by
  have pos : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have tel (k : ℕ) (a : Fin (k+1) → ℝ) :
      (∑ i : Fin k,(a i.succ-a i.castSucc))=a (Fin.last k)-a 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]; have e := ih (fun i ↦ a i.castSucc)
      change (∑ i : Fin k,(a i.succ.castSucc-a i.castSucc.castSucc))=_ at e
      rw [show (∑ i : Fin k,(a i.castSucc.succ-a i.castSucc.castSucc))=
        (∑ i : Fin k,(a i.succ.castSucc-a i.castSucc.castSucc)) from rfl,e]
      change _ - a 0 + (a (Fin.last (k+1)) - _) = _; ring
  have bound (a : Fin (n + 1) → ℝ) (h : ∀ k,0 ≤ a k ∧ a k ≤ 1) :
      |defect (fun _ ↦ 1/(n:ℝ)) a| ≤ 1/n := by
    rw [defect,← mul_sum,tel,abs_mul,abs_of_pos (by positivity : 0 < 1/(n:ℝ))]
    have e : |a (Fin.last n)-a 0| ≤ 1 := abs_le.mpr
      ⟨by linarith [(h (Fin.last n)).1,(h 0).2],by linarith [(h (Fin.last n)).2,(h 0).1]⟩
    simpa only [mul_one] using mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 1/(n:ℝ))
  refine ⟨?_,bound,⟨?_,?_⟩⟩
  · intro t; induction t using Fin.induction with
    | zero => rfl
    | succ i ih => rw [Fin.val_succ,Function.iterate_succ_apply',← Fin.val_castSucc i,ih]
                   apply Fin.ext; simp [next]
  · intro h; have upper (i : Fin n) : w i ≤ 1/n := by
      let a := fun t : Fin (n + 1) ↦ if i.val < t.val then (1:ℝ) else 0
      have test := h a (by intro t; dsimp [a]; split_ifs <;> simp)
      have dz : defect w a=w i := by
        unfold defect; rw [sum_eq_single i]
        · simp [a]
        · intro k _ ne; have nk : k.val ≠ i.val := fun e ↦ ne (Fin.ext e)
          dsimp [a]; split_ifs <;> first | omega | ring
        · simp
      rwa [dz,abs_of_nonneg (hw i)] at test
    have zero : (∑ k,(1/(n:ℝ)-w k))=0 := by rw [sum_sub_distrib,norm]; simp [pos.ne']
    intro k; have z := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ sub_nonneg.mpr (upper i))).mp
      zero k (mem_univ k)
    exact (sub_eq_zero.mp z).symm
  · intro eq a h; simp_rw [show w=fun _ ↦ 1/(n:ℝ) from funext eq]; apply bound
    intro k; rcases h k with z|z <;> simp [z]

end MathlibExt.Probability.WindowStationarityMinimax
