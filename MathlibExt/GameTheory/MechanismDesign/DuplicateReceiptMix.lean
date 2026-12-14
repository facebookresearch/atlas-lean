/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # A procurement mix when the second receipt can duplicate the first -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.DuplicateReceiptMix

/-- **Expected payment for sourcing share $x$ from the marked supplier.** The first
receipt is marked with probability $x$. With probability $q$ the second is a fresh
independent draw; otherwise it is a copy of the first. With zero, one or two marked
receipts pay respectively zero, $(1+d)/2$ or $d$. The contractor chooses its
sourcing mix to maximize expected pay; $d$ is fixed before the sampling rate.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares unilateral
choices. The receipt draws and the payment menu are defined here. -/
def fee (q d x : ℝ) := q * (2 * x * (1 - x) * ((1 + d) / 2) + x ^ 2 * d) + (1 - q) * x * d

/-- **The unique best contract still misses an off-center sourcing target.** For a
target $t$ between one half and three quarters, choose a differential $0≤d≤1/2$.
The unknown fresh-draw probability lies between one half and one, inclusively.
Every rate gives a unique optimal sourcing share. Its greatest absolute deviation
from the target is realized at an endpoint rate. The smallest achievable worst
error is $(t-1/2)/3$, and only $d=4(t-1/2)/3$ realizes it. At that setting the
endpoint mixes bracket $t$ symmetrically. Hence even exact knowledge of both
suppliers' sampling shares does not remove the effect of unknown receipt reuse.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, supplies the payoff
comparison. The minimax differential and the size of the error are derived here. -/
theorem calibration (t : ℝ) (target : t ∈ Set.Icc (1 / 2 : ℝ) (3 / 4)) :
    let I := Set.Icc (0 : ℝ) 1; let Q := Set.Icc (1 / 2 : ℝ) 1; let D := Set.Icc (0 : ℝ) (1 / 2)
    let X := fun q d : ℝ => 1 / 2 + d / (2 * q)
    let peak := fun d => max |X 1 d - t| |X (1 / 2) d - t|
    let A := 4 * (t - 1 / 2) / 3; let E := (t - 1 / 2) / 3
    (∀ q ∈ Q,∀ d ∈ D, X q d ∈ I ∧ ∀ x ∈ I,
      ((∀ y ∈ I, fee q d y≤fee q d x) ↔ x=X q d)) ∧
      (∀ d ∈ D, IsGreatest {e | ∃ q ∈ Q, e=|X q d - t|} (peak d)) ∧
      A ∈ D ∧ X 1 A=t - E ∧ X (1 / 2) A=t + E ∧
      ∀ d ∈ D, E≤peak d ∧ (peak d=E ↔ d=A) := by
  intro I Q D X peak A E
  have endpts d : X 1 d=1 / 2 + d / 2 ∧ X (1 / 2) d=1 / 2 + d := by dsimp [X]; constructor <;> ring
  have between q (hq : q ∈ Q) d (hd : d ∈ D) : X 1 d≤X q d ∧ X q d≤X (1 / 2) d := by
    have qpos : 0<2 * q := by linarith [hq.1]
    rw [(endpts d).1, (endpts d).2]; dsimp [X]; constructor
    · apply add_le_add_right; apply (le_div_iff₀ qpos).2
      nlinarith only [mul_le_mul_of_nonneg_left hq.2 hd.1]
    · apply add_le_add_right; apply (div_le_iff₀ qpos).2
      nlinarith only [mul_le_mul_of_nonneg_left hq.1 hd.1]
  have aEnd : X 1 A=t - E ∧ X (1 / 2) A=t + E := by
    rw [(endpts A).1, (endpts A).2]; dsimp [A, E]; constructor <;> ring
  have en : 0≤E := by dsimp [E]; linarith [target.1]
  refine ⟨?_, ?_,⟨by dsimp [A]; linarith [target.1], by dsimp [A]; linarith [target.2]⟩,
    aEnd.1, aEnd.2, ?_⟩
  · intro q hq d hd; obtain ⟨l, r⟩ := between q hq d hd; rw [(endpts d).1] at l
    rw [(endpts d).2] at r; have inside : X q d ∈ I := ⟨by linarith [hd.1], by linarith [hd.2]⟩
    have qpos : 0<q := by linarith [hq.1]
    have gap x : fee q d (X q d) - fee q d x=q * (x - X q d) ^ 2 := by
      dsimp [fee, X]; field_simp; ring
    refine ⟨inside, ?_⟩; intro x _; constructor
    · intro best; by_contra ne; have b := best (X q d) inside
      nlinarith only [b, gap x, mul_pos qpos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
    · rintro rfl y _; nlinarith only [gap y, mul_nonneg qpos.le (sq_nonneg (y - X q d))]
  · intro d hd; have a : (1 : ℝ) ∈ Q := ⟨by norm_num, le_rfl⟩
    have b : (1 / 2 : ℝ) ∈ Q := ⟨le_rfl, by norm_num⟩
    constructor
    · dsimp only [peak]; rw [max_def]
      split_ifs <;> first | exact ⟨1, a, rfl⟩ | exact ⟨1 / 2, b, rfl⟩
    · rintro e ⟨q, hq, rfl⟩; obtain ⟨l, r⟩ := between q hq d hd
      have l₁ := le_max_left |X 1 d - t| |X (1 / 2) d - t|
      have r₁ := le_max_right |X 1 d - t| |X (1 / 2) d - t|
      apply abs_le.mpr; constructor <;> dsimp only [peak] <;> grind
  · intro d _; have ends := endpts d; have lp : |X 1 d - t|≤peak d := le_max_left ..
    have up : |X (1 / 2) d - t|≤peak d := le_max_right ..
    obtain ⟨l, _⟩ := abs_le.mp lp; obtain ⟨_, u⟩ := abs_le.mp up
    constructor
    · dsimp [E]; linarith only [ends.1, ends.2, l, u]
    · constructor
      · intro eq; dsimp [A, E] at *; linarith only [ends.1, ends.2, l, u, eq]
      · rintro rfl; dsimp only [peak]; rw [aEnd.1, aEnd.2]; grind

end MathlibExt.GameTheory.DuplicateReceiptMix
