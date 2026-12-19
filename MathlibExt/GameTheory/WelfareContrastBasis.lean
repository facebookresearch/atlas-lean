/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Welfare comparisons identifiable from unilateral payoff differences -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.WelfareContrastBasis

open Finset

/-- **Signed welfare comparison.** For a finite bimatrix game and a table $d$ of signed
weights on action pairs, the comparison is the weighted sum of the two players' payoffs.
For example $d$ can be the difference of two outcome lotteries. Knowledge of all unilateral
gains leaves the row player's payoffs free up to a column-specific constant, and the column
player's payoffs free up to a row-specific constant. No normalization of $d$ is needed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, tests unilateral payoff
changes. The signed identification problem is defined here. -/
def value {I J : Type*} [Fintype I] [Fintype J] (d A B : I → J → ℝ) :=
  ∑ i,∑ j, d i j * (A i j + B i j)

/-- **Identification and rectangle reconstruction.** A signed welfare comparison is the
same for every bimatrix game having the given unilateral payoff differences exactly when
all row sums and column sums of $d$ vanish. In that case fix any anchor row and column:
the comparison is the sum of each cell weight times the alternating four-corner welfare
difference against the two anchors. Conversely, if either marginal is nonzero, every real
comparison value is attained without changing any unilateral payoff difference. Thus even
the sign of that comparison is not identified absent further restrictions on payoff levels.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares own-action
payoffs at fixed opponents' actions. The identification criterion is proved here. -/
theorem identify {I J : Type*} [Fintype I] [Fintype J] (A B d : I → J → ℝ) (r : I) (c : J) :
    let same := fun (U V : I → J → ℝ) => (∀ i k j, U i j - U k j=A i j - A k j) ∧
      ∀ i j l, V i j - V i l=B i j - B i l
    let Z := (∀ i, (∑ j, d i j)=0) ∧ ∀ j, (∑ i, d i j)=0
    let W := fun i j => A i j + B i j
    (Z ↔ ∀ U V, same U V → value d U V=value d A B) ∧
      (Z → value d A B = ∑ i,∑ j, d i j * (W i j - W r j - W i c + W r c)) ∧
      (¬Z → ∀ t : ℝ, ∃ U V, same U V ∧ value d U V=t) := by
  classical
  intro same Z W
  have shift (f : J → ℝ) (g : I → ℝ) :
      value d (fun i j => A i j + f j) (fun i j => B i j + g i) =
        value d A B + (∑ j, (∑ i, d i j) * f j)+∑ i, (∑ j, d i j) * g i := by
    have one i j : d i j * ((A i j + f j) + (B i j + g i)) =
        d i j * (A i j + B i j) + d i j * f j + d i j * g i := by ring
    dsimp [value]; simp_rw [one, sum_add_distrib]; congr 1
    · congr 1; rw [sum_comm]; simp_rw [← sum_mul]
    · simp_rw [← sum_mul]
  have equiv (f : J → ℝ) (g : I → ℝ) : same (fun i j => A i j + f j) (fun i j => B i j + g i) := by
    constructor <;> intros <;> ring
  have arbitrary (no : ¬Z) (t : ℝ) : ∃ U V, same U V ∧ value d U V=t := by
    change ¬((_ ∧ _)) at no; push Not at no
    by_cases rows : ∀ i, (∑ j, d i j)=0
    · obtain ⟨j, nz⟩ := no rows
      let f := fun k => if k=j then (t - value d A B) / (∑ i, d i j) else 0
      refine ⟨_, _, equiv f (fun _ => 0), ?_⟩; rw [shift]; simp [f, mul_ite]; field_simp; ring
    · push Not at rows; obtain ⟨i, nz⟩ := rows
      let g := fun k => if k=i then (t - value d A B) / (∑ j, d i j) else 0
      refine ⟨_, _, equiv (fun _ => 0) g, ?_⟩; rw [shift]; simp [g, mul_ite]; field_simp; ring
  refine ⟨⟨?_, ?_⟩, ?_, arbitrary⟩
  · rintro ⟨row, col⟩ U V ⟨du, dv⟩
    let f := fun j => U r j - A r j; let g := fun i => V i c - B i c
    have hU : U=fun i j => A i j + f j := by funext i j; dsimp [f]; linarith [du i r j]
    have hV : V=fun i j => B i j + g i := by funext i j; dsimp [g]; linarith [dv i j c]
    rw [hU, hV, shift]; simp [row, col]
  · intro all; by_contra no; obtain ⟨U, V, ok, e⟩ := arbitrary no (value d A B + 1)
    linarith [all U V ok]
  · rintro ⟨row, col⟩; let f := fun j => -W r j; let g := fun i => W r c - W i c
    have zero := shift f g; simp only [row, col, zero_mul, sum_const_zero, add_zero] at zero
    rw [← zero]; dsimp [value, W, f, g]; apply sum_congr rfl; intro i _; apply sum_congr rfl
    intro j _; ring

end MathlibExt.GameTheory.WelfareContrastBasis
