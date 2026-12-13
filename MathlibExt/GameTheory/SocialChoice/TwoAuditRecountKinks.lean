/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # Recounting under separate false-award limits -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.TwoAuditRecountKinks

/-- **Recount rate of a three-reading award policy.** Conditional on a true yes, the
three public readings have relative frequencies $4,2,1$; for a true no these are
$1,2,4$. Both outcomes have equal prior probability. On reading $i$ the office awards
yes with probability $y_i$, no with $n_i$, and orders an exact recount otherwise.
There is no requirement that the policy treat the two sides symmetrically.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, concerns the
choice of an outcome. The readings and certified decision are specified here. -/
def recount (y n : Fin 3 → ℝ) :=
  1 - (5 * (y 0 + n 0) + 4 * (y 1 + n 1) + 5 * (y 2 + n 2)) / 14

/-- **Separate error ceilings determine a unique recount policy until recounts disappear.**
For a common nonnegative ceiling $e$ on each conditional false-award probability,
the least recount rate is $\max(0,1-5e,4/7-2e)$. On the first and last readings
award the favored side with probability $\min(1,7e)$ and never award its opponent.
On the middle reading award each side with probability $\min(1/2,\max(0,(7e-1)/2))$.
Recount any remaining mass. This policy attains the least rate at every ceiling and
is the only optimum for $e≤2/7$, even among asymmetric randomized policies. Thus
one seventh is the point where a middle-reading award first becomes affordable
immediately above the cutoff, and two sevenths is the first zero-recount ceiling.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, supplies the
choice-rule context. The recount frontier and equality conditions are derived here. -/
theorem frontier (e : ℝ) (ceiling : 0 ≤ e) :
    let ok := fun y n : Fin 3 → ℝ => (∀ i, 0≤y i ∧ 0≤n i ∧ y i + n i≤1) ∧
      y 0 + 2 * y 1 + 4 * y 2≤7 * e ∧ 4 * n 0 + 2 * n 1 + n 2≤7 * e
    let u := min 1 (7 * e); let v := min (1 / 2) (max 0 ((7 * e - 1) / 2))
    let Y : Fin 3 → ℝ := ![u, v, 0]; let N : Fin 3 → ℝ := ![0, v, u]
    let R := max 0 (max (1 - 5 * e) (4 / 7 - 2 * e))
    ok Y N ∧ recount Y N=R ∧ ∀ y n, ok y n → R≤recount y n ∧
      (e≤2 / 7 → (recount y n=R ↔ y=Y ∧ n=N)) := by
  intro ok u v Y N R
  have facts : 0≤u ∧ u≤1 ∧ 0≤v ∧ 2 * v≤1 ∧ u + 2 * v≤7 * e ∧ 1 - (10 * u + 8 * v) / 14=R := by
    rcases le_total e (1 / 7) with low|high
    · dsimp [u, v, R]; rw [min_eq_right (by linarith), max_eq_left (by linarith),
        min_eq_right (by norm_num), max_eq_left (by linarith : 4 / 7 - 2 * e≤1 - 5 * e),
        max_eq_right (by linarith : 0≤1 - 5 * e)]
      exact ⟨by linarith, by linarith, le_rfl, by norm_num, by linarith, by ring⟩
    · dsimp [u, v, R]; rw [min_eq_left (by linarith), max_eq_right (by linarith),
        max_eq_right (by linarith : 1 - 5 * e≤4 / 7 - 2 * e)]
      rcases le_total e (2 / 7) with mid|hi
      · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
        exact ⟨zero_le_one, le_rfl, by linarith, by linarith, by linarith, by ring⟩
      · rw [min_eq_left (by linarith), max_eq_left (by linarith)]
        exact ⟨zero_le_one, le_rfl, by norm_num, by norm_num, by linarith, by norm_num⟩
  obtain ⟨pu, cu, pv, cv, mass, val⟩ := facts
  have good : ok Y N := by
    refine ⟨?_, ?_, ?_⟩
    · intro i; fin_cases i <;> norm_num [Y, N] <;> constructor <;> linarith
    all_goals norm_num [Y, N]; linarith only [mass]
  have rv : recount Y N=R := by dsimp [recount, Y, N]; linarith only [val]
  refine ⟨good, rv, ?_⟩; intro y n h; obtain ⟨lim, ey, en⟩ := h
  obtain ⟨a, b, c⟩ := lim 0; obtain ⟨d, f, g⟩ := lim 1; obtain ⟨i, j, k⟩ := lim 2
  constructor
  · dsimp [R, recount]; rw [max_le_iff, max_le_iff]
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro tight; constructor
    · intro reached; dsimp [recount] at reached
      rcases le_total e (1 / 7) with low|high
      · have ur : u=7 * e := min_eq_right (by linarith)
        have vr : v=0 := by dsimp [v]; rw [max_eq_left (by linarith), min_eq_right (by norm_num)]
        rw [ur, vr,← reached] at val; constructor <;> funext z <;> fin_cases z <;>
          norm_num [Y, N, ur, vr] <;> linarith
      · have ur : u=1 := min_eq_left (by linarith)
        have vr : v=(7 * e - 1) / 2 := by
          dsimp [v]; rw [max_eq_right (by linarith), min_eq_right (by linarith)]
        rw [ur, vr,← reached] at val; constructor <;> funext z <;> fin_cases z <;>
          norm_num [Y, N, ur, vr] <;> linarith
    · rintro ⟨rfl, rfl⟩; exact rv

end MathlibExt.GameTheory.TwoAuditRecountKinks
