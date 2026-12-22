/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic

/-! # Below-average Borda elimination under pooling, with mean-score ties retained -/

@[expose] public section
namespace MathlibExt.GameTheory.NansonZeroSurvival

/-- **Centered Borda score on a surviving slate for two concrete ranked electorates.**
The first bloc's rankings $1032,0132,3021,3012$ have weights $4,4,1,2$. In the second,
$0321,2310,1032,3210$ have weights $4,4,3,1$. With $x,y$ copies respectively, count
each pairwise victory on a ballot as one and each defeat as minus one, considering only
surviving rivals. This sum is twice the ordinary restricted Borda score less a number
common to all survivors; zero is exactly the mean score. Negative scores are removed
together. A score at zero survives, and if no score is negative all survivors tie.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 13.5, p. 231, asks about pooling
ranked electorates. The simultaneous-deletion profile is defined here. -/
def score (x y : ℤ) (S : List (Fin 4)) (i : Fin 4) :=
  let ballots : List (ℤ × List (Fin 4)) := [(4 * x,[1, 0, 3, 2]), (4 * x,[0, 1, 3, 2]),
    (x,[3, 0, 2, 1]), (2 * x,[3, 0, 1, 2]), (4 * y,[0, 3, 2, 1]), (4 * y,[2, 3, 1, 0]),
    (3 * y,[1, 0, 3, 2]), (y,[3, 2, 1, 0])]
  (ballots.map fun z => z.1 * (S.map fun j => if z.2.idxOf i < z.2.idxOf j then (1:ℤ)
    else if z.2.idxOf j < z.2.idxOf i then -1 else 0).sum).sum

/-- **Two electorates favor zero separately, but their union can elect one.** With
nonnegative integer bloc counts $x,y$ not both zero, repeat simultaneous deletion of
strictly below-average candidates. Three rounds suffice (an unchanged slate can be
repeated). Exactly when $3x<4y$ and $y≤x$, one is the sole winner. At $3x=4y$ zero and
one tie; in every other mixture zero alone wins. In particular, the upper endpoint
$y=x$ belongs to one's victory interval: one has exactly the mean after two is removed,
so it survives for the last comparison. Both homogeneous endpoints elect zero alone.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 13.5, p. 231, asks about consistency.
The mixture window for this below-average rule is derived here. -/
theorem window (x y : ℤ) (first : 0 ≤ x) (second : 0 ≤ y) (live : 0 < x + y) :
    let next := fun S : List (Fin 4) => S.filter (fun i => decide (0 ≤ score x y S i))
    let endset := next (next (next [0, 1, 2, 3]))
    (endset=[1] ↔ 3 * x < 4 * y ∧ y ≤ x) ∧ (endset=[0, 1] ↔ 3 * x=4 * y) ∧
      (endset=[0] ↔ 4 * y < 3 * x ∨ x < y) ∧
      (x=y → next [0, 1, 2, 3]=[0, 1, 3] ∧ next [0, 1, 3]=[0, 1] ∧ score x y [0, 1, 3] 1=0) := by
  intro next endset
  have sc0123_0 : score x y [0, 1, 2, 3] 0=(19:ℤ) * x + (0:ℤ) * y := by
    norm_num [score]; ring
  have sc0123_1 : score x y [0, 1, 2, 3] 1=(11:ℤ) * x + (-8:ℤ) * y := by
    norm_num [score]; ring
  have sc0123_2 : score x y [0, 1, 2, 3] 2=(-31:ℤ) * x + (0:ℤ) * y := by
    norm_num [score]; ring
  have sc0123_3 : score x y [0, 1, 2, 3] 3=(1:ℤ) * x + (8:ℤ) * y := by
    norm_num [score]; ring
  have sc013_0 : score x y [0, 1, 3] 0=(8:ℤ) * x + (-2:ℤ) * y := by
    norm_num [score]; ring
  have sc013_1 : score x y [0, 1, 3] 1=(2:ℤ) * x + (-2:ℤ) * y := by
    norm_num [score]; ring
  have sc013_3 : score x y [0, 1, 3] 3=(-10:ℤ) * x + (4:ℤ) * y := by
    norm_num [score]; ring
  have sc023_0 : score x y [0, 2, 3] 0=(16:ℤ) * x + (4:ℤ) * y := by
    norm_num [score]; ring
  have sc023_2 : score x y [0, 2, 3] 2=(-22:ℤ) * x + (-6:ℤ) * y := by
    norm_num [score]; ring
  have sc023_3 : score x y [0, 2, 3] 3=(6:ℤ) * x + (2:ℤ) * y := by
    norm_num [score]; ring
  have sc03_0 : score x y [0, 3] 0=(5:ℤ) * x + (2:ℤ) * y := by
    norm_num [score]; ring
  have sc03_3 : score x y [0, 3] 3=(-5:ℤ) * x + (-2:ℤ) * y := by
    norm_num [score]; ring
  have sc01_0 : score x y [0, 1] 0=(3:ℤ) * x + (-4:ℤ) * y := by
    norm_num [score]; ring
  have sc01_1 : score x y [0, 1] 1=(-3:ℤ) * x + (4:ℤ) * y := by
    norm_num [score]; ring
  have sc0_0 : score x y [0] 0=(0:ℤ) * x + (0:ℤ) * y := by
    norm_num [score]
  have sc1_1 : score x y [1] 1=(0:ℤ) * x + (0:ℤ) * y := by
    norm_num [score]
  have base (u0 : x=0) : next [0, 1, 2, 3]=[0, 2, 3] := by
    have h0 : 0 ≤ score x y [0, 1, 2, 3] 0 := by rw [sc0123_0]; omega
    have h1 : ¬ 0 ≤ score x y [0, 1, 2, 3] 1 := by rw [sc0123_1]; omega
    have h2 : 0 ≤ score x y [0, 1, 2, 3] 2 := by rw [sc0123_2]; omega
    have h3 : 0 ≤ score x y [0, 1, 2, 3] 3 := by rw [sc0123_3]; omega
    simp only [next, List.filter_cons, List.filter_nil, decide_eq_true_eq, h0, h1, h2, h3,
      ite_true, ite_false]
  have short (u0 : 0<x) (u1 : 11 * x<8 * y) : next [0, 1, 2, 3]=[0, 3] := by
    have h0 : 0 ≤ score x y [0, 1, 2, 3] 0 := by rw [sc0123_0]; omega
    have h1 : ¬ 0 ≤ score x y [0, 1, 2, 3] 1 := by rw [sc0123_1]; omega
    have h2 : ¬ 0 ≤ score x y [0, 1, 2, 3] 2 := by rw [sc0123_2]; omega
    have h3 : 0 ≤ score x y [0, 1, 2, 3] 3 := by rw [sc0123_3]; omega
    simp only [next, List.filter_cons, List.filter_nil, decide_eq_true_eq, h0, h1, h2, h3,
      ite_true, ite_false]
  have reg (u0 : 0<x) (u1 : 8 * y≤11 * x) : next [0, 1, 2, 3]=[0, 1, 3] := by
    have h0 : 0 ≤ score x y [0, 1, 2, 3] 0 := by rw [sc0123_0]; omega
    have h1 : 0 ≤ score x y [0, 1, 2, 3] 1 := by rw [sc0123_1]; omega
    have h2 : ¬ 0 ≤ score x y [0, 1, 2, 3] 2 := by rw [sc0123_2]; omega
    have h3 : 0 ≤ score x y [0, 1, 2, 3] 3 := by rw [sc0123_3]; omega
    simp only [next, List.filter_cons, List.filter_nil, decide_eq_true_eq, h0, h1, h2, h3,
      ite_true, ite_false]
  have zero (u0 : x=0) : next [0, 2, 3]=[0, 3] := by
    have h0 : 0 ≤ score x y [0, 2, 3] 0 := by rw [sc023_0]; omega
    have h2 : ¬ 0 ≤ score x y [0, 2, 3] 2 := by rw [sc023_2]; omega
    have h3 : 0 ≤ score x y [0, 2, 3] 3 := by rw [sc023_3]; omega
    simp only [next, List.filter_cons, List.filter_nil, decide_eq_true_eq, h0, h2, h3,
      ite_true, ite_false]
  have two (u0 : 0<x) (u1 : y≤x) : next [0, 1, 3]=[0, 1] := by
    have h0 : 0 ≤ score x y [0, 1, 3] 0 := by rw [sc013_0]; omega
    have h1 : 0 ≤ score x y [0, 1, 3] 1 := by rw [sc013_1]; omega
    have h3 : ¬ 0 ≤ score x y [0, 1, 3] 3 := by rw [sc013_3]; omega
    simp only [next, List.filter_cons, List.filter_nil, decide_eq_true_eq, h0, h1, h3,
      ite_true, ite_false]
  have single (u0 : x<y) (u1 : 8 * y≤11 * x) : next [0, 1, 3]=[0] := by
    have h0 : 0 ≤ score x y [0, 1, 3] 0 := by rw [sc013_0]; omega
    have h1 : ¬ 0 ≤ score x y [0, 1, 3] 1 := by rw [sc013_1]; omega
    have h3 : ¬ 0 ≤ score x y [0, 1, 3] 3 := by rw [sc013_3]; omega
    simp only [next, List.filter_cons, List.filter_nil, decide_eq_true_eq, h0, h1, h3,
      ite_true, ite_false]
  have a : next [0, 3]=[0] := by
    have h0 : 0 ≤ score x y [0, 3] 0 := by rw [sc03_0]; omega
    have h3 : ¬ 0 ≤ score x y [0, 3] 3 := by rw [sc03_3]; omega
    simp only [next, List.filter_cons, List.filter_nil, decide_eq_true_eq, h0, h3,
      ite_true, ite_false]
  have b (u0 : 4 * y<3 * x) : next [0, 1]=[0] := by
    have h0 : 0 ≤ score x y [0, 1] 0 := by rw [sc01_0]; omega
    have h1 : ¬ 0 ≤ score x y [0, 1] 1 := by rw [sc01_1]; omega
    simp only [next, List.filter_cons, List.filter_nil, decide_eq_true_eq, h0, h1,
      ite_true, ite_false]
  have c (u0 : 3 * x<4 * y) : next [0, 1]=[1] := by
    have h0 : ¬ 0 ≤ score x y [0, 1] 0 := by rw [sc01_0]; omega
    have h1 : 0 ≤ score x y [0, 1] 1 := by rw [sc01_1]; omega
    simp only [next, List.filter_cons, List.filter_nil, decide_eq_true_eq, h0, h1,
      ite_true, ite_false]
  have tie (u0 : 3 * x=4 * y) : next [0, 1]=[0, 1] := by
    have h0 : 0 ≤ score x y [0, 1] 0 := by rw [sc01_0]; omega
    have h1 : 0 ≤ score x y [0, 1] 1 := by rw [sc01_1]; omega
    simp only [next, List.filter_cons, List.filter_nil, decide_eq_true_eq, h0, h1,
      ite_true]
  have alone : next [0]=[0] := by
    have h0 : 0 ≤ score x y [0] 0 := by rw [sc0_0]; omega
    simp only [next, List.filter_cons, List.filter_nil, decide_eq_true_eq, h0,
      ite_true]
  have result : endset=
      (if 3 * x=4 * y then [0, 1] else if 3 * x<4 * y ∧ y≤x then [1] else [0]) := by
    dsimp only [endset]; by_cases z : x=0
    · rw [base z, zero z, a]; split_ifs <;> first | rfl | exfalso; omega
    · have xp : 0 < x := by omega
      by_cases hi : 11 * x<8 * y
      · rw [short xp hi, a, alone]; split_ifs <;> first | rfl | exfalso; omega
      · rw [reg xp (by omega)]; by_cases near : y≤x
        · rw [two xp near]; rcases lt_trichotomy (3 * x) (4 * y) with l|e|r
          · rw [c l]; split_ifs <;> first | rfl | exfalso; omega
          · rw [tie e, ite_eq_left e]
          · rw [b r]; split_ifs <;> first | rfl | exfalso; omega
        · rw [single (by omega) (by omega), alone]; split_ifs <;> first | rfl | exfalso; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [result]; split_ifs <;> norm_num <;> omega
  · rw [result]; split_ifs <;> norm_num <;> omega
  · rw [result]; split_ifs <;> norm_num <;> omega
  · intro same; refine ⟨reg (by omega) (by omega), two (by omega) (by omega), ?_⟩
    rw [sc013_1]; omega

end MathlibExt.GameTheory.NansonZeroSurvival
