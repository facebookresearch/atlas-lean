/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic

/-! # A pooling switch under the Bucklin majority-depth rule -/

@[expose] public section
namespace MathlibExt.GameTheory.BucklinPoolingDepth

/-- **Cumulative approvals in a mixture of two six-ballot blocs.** Label the alternatives
$0,1,2$. The first bloc has four rankings $012$ and two $120$; the second has three
$102$ and three $201$. At depth $k$ a ballot approves its first $k$ alternatives. With
$x,y$ copies of the two blocs, the majority test is strict: a candidate needs more than
$3(x+y)$ approvals. When the earliest majority depth has several candidates, select
those with the largest tally there, retaining ties.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 13.5, p. 231, asks about pooling
elections. The majority-depth rule and these ballot blocs are specified here. -/
def count (x y k : ℕ) (i : Fin 3) :=
  let score := fun (p : List (Fin 3)) => if p.idxOf i < k then 1 else 0
  4 * x * score [0, 1, 2]+2 * x * score [1, 2, 0]+3 * y * score [1, 0, 2]+3 * y * score [2, 0, 1]

/-- **Pooling can remove and restore a majority-depth winner.** For nonnegative integer
bloc counts $x,y$ not both zero, each homogeneous electorate elects zero alone. In the
mixture depth one decides exactly when $3y<x$, electing zero. Otherwise depth two
decides: one wins alone when $3y<2x$, zero wins alone when $2x<3y$, and both tie when
$2x=3y$. Alternative two never wins. Thus an interior interval of mixtures reverses the
common endpoint outcome; equality $x=3y$ belongs to depth two, not depth one. When
$x>0$, zero is preferred to each rival on $4x+3y$ ballots, strictly more than half,
including throughout the interval that elects one.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 13.5, p. 231, treats consistency.
The majority-depth pooling intervals for these complete rankings are proved here. -/
theorem switchDepth (x y : ℕ) (live : 0 < x + y) :
    let q := 3 * (x + y); let k : ℕ := if 3 * y < x then 1 else 2
    let win := fun i => ∀ j : Fin 3, count x y k j ≤ count x y k i
    IsLeast {t : ℕ | ∃ i : Fin 3, q < count x y t i} k ∧
      (win 0 ↔ 3 * y < x ∨ 2 * x ≤ 3 * y) ∧ (win 1 ↔ x ≤ 3 * y ∧ 3 * y ≤ 2 * x) ∧ ¬win 2 ∧
      (0 < x → q < 4 * x + 3 * y) := by
  intro q k win
  have tab0 i : count x y 0 i=0 := by simp [count]
  have first i : count x y 1 i=(![4 * x, 2 * x + 3 * y, 3 * y] : Fin 3 → ℕ) i := by
    fin_cases i <;> simp [count]
  have later i : count x y 2 i=(![4 * x + 6 * y, 6 * x + 3 * y, 2 * x + 3 * y] : Fin 3 → ℕ) i := by
    fin_cases i <;> simp [count] <;> omega
  by_cases early : 3 * y < x
  · have kk : k=1 := ite_eq_left early
    refine ⟨⟨⟨0, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rw [kk, first]; dsimp [q]; omega
    · rintro t ⟨i, h⟩; rw [kk]; by_contra! small; have z : t=0 := by omega
      rw [z, tab0] at h; omega
    · dsimp only [win]; rw [kk]; simp only [first, Fin.forall_fin_succ]; norm_num; omega
    · dsimp only [win]; rw [kk]; simp only [first, Fin.forall_fin_succ]; norm_num; omega
    · intro ok; have z := ok 0; rw [kk, first, first] at z; norm_num at z; omega
    · dsimp [q]; omega
  · have kk : k=2 := ite_eq_right early
    refine ⟨⟨⟨0, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rw [kk, later]; dsimp [q]; omega
    · rintro t ⟨i, h⟩; rw [kk]; by_contra! small
      rcases (show t=0 ∨ t=1 by omega) with rfl|rfl
      · rw [tab0] at h; omega
      · rw [first] at h; dsimp [q] at h; fin_cases i <;> norm_num at h <;> omega
    · dsimp only [win]; rw [kk]; simp only [later, Fin.forall_fin_succ]; norm_num; omega
    · dsimp only [win]; rw [kk]; simp only [later, Fin.forall_fin_succ]; norm_num; omega
    · intro ok; have z := ok 0; rw [kk, later, later] at z; norm_num at z; omega
    · dsimp [q]; omega

end MathlibExt.GameTheory.BucklinPoolingDepth
