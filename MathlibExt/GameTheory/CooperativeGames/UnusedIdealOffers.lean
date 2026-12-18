/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Arbitrary compromise reversals driven by unchosen offers -/

@[expose] public section
namespace MathlibExt.GameTheory.UnusedIdealOffers

/-- **An expanding menu of indivisible agreements.** Disagreement gives both parties
zero. Two original projects give gains $(2,1)$ and $(1,2)$. At date $j$ two further
offers give $(u_j,0)$ and $(0,v_j)$. Every earlier offer remains available; no lotteries
or mixtures of projects are admitted. In particular, adding an offer does not change
the physical payoffs of any earlier project.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 12.4.2, p. 210, uses a convex
bargaining set. The indivisible menu considered instead is defined here. -/
def offered (u v : ℕ → ℝ) (n : ℕ) (p : ℝ × ℝ) :=
  p=(2, 1) ∨ p=(1, 2) ∨ ∃ j ≤ n, p=(u j, 0) ∨ p=(0, v j)

/-- **Rejected offers can prescribe any sequence of ideal-relative agreements.** For
any binary sequence there are strictly increasing sequences of offers on the two axes.
At each date their latest coordinates are the attainable individual ideal gains, both
between two and four and within $2(1/2)^n$ of four. The agreement maximizes the smaller
of the two gains divided by the respective ideals. It is unique at every date and is
the first original project on true dates, the second on false dates. No new axis offer
is ever selected. Thus even monotone menu expansions with converging bounded ideals
can make the same two projects exchange places arbitrarily often.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 12.4.2, p. 210, describes feasible
gains. The nonconvex menus and the choice-sequence construction are proved here. -/
theorem prescribe (choose : ℕ → Bool) :
    ∃ u v : ℕ → ℝ, StrictMono u ∧ StrictMono v ∧ ∀ n,
      u n ∈ Set.Ioo 2 4 ∧ v n ∈ Set.Ioo 2 4 ∧ max (4 - u n) (4 - v n) ≤ 2 * (1 / 2 : ℝ) ^ n ∧
      IsGreatest {x | ∃ y, offered u v n (x, y)} (u n) ∧
      IsGreatest {y | ∃ x, offered u v n (x, y)} (v n) ∧
      (let score := fun p : ℝ × ℝ => min (p.1 / u n) (p.2 / v n)
       ∀ p, offered u v n p ∧ (∀ q, offered u v n q → score q ≤ score p) ↔
         p=(if choose n then (2, 1) else (1, 2))) := by
  let h := fun n : ℕ => (1 / 2 : ℝ) ^ n
  let f := fun n (b : Bool) => 4 - (if b then 1 else 3 / 2) * h n
  let u := fun n => f n (choose n); let v := fun n => f n (!(choose n))
  have hp n : 0<h n := by dsimp [h]; positivity
  have hl n : h n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hn n : h (n + 1)=h n / 2 := by dsimp [h]; rw [pow_succ]; ring
  have inc n (a b : Bool) : f n a < f (n + 1) b := by
    cases a <;> cases b <;> dsimp [f] <;> rw [hn] <;> linarith only [hp n]
  have um : StrictMono u := strictMono_nat_of_lt_succ (fun n => inc n _ _)
  have vm : StrictMono v := strictMono_nat_of_lt_succ (fun n => inc n _ _)
  have box n (b : Bool) : f n b ∈ Set.Ioo 2 4 ∧ 4 - f n b ≤ 2 * h n := by
    cases b <;> dsimp [f] <;> exact ⟨⟨by linarith only [hp n, hl n], by linarith only [hp n]⟩,
      by linarith only [hp n]⟩
  refine ⟨u, v, um, vm, ?_⟩; intro n
  have ub : u n ∈ Set.Ioo 2 4 := (box n _).1; have vb : v n ∈ Set.Ioo 2 4 := (box n _).1
  have up : 0<u n := by linarith only [ub.1]
  have vp : 0<v n := by linarith only [vb.1]
  have bounded p (m : offered u v n p) : p.1 ≤ u n ∧ p.2 ≤ v n := by
    rcases m with rfl|rfl|⟨i, le, rfl|rfl⟩ <;> dsimp <;> first
      | exact ⟨um.monotone le, vp.le⟩ | exact ⟨up.le, vm.monotone le⟩ |
        constructor <;> linarith only [ub.1, vb.1]
  have X : offered u v n (2, 1) := Or.inl rfl
  have Y : offered u v n (1, 2) := Or.inr (Or.inl rfl)
  refine ⟨ub, vb, max_le (box n _).2 (box n _).2,⟨⟨0, Or.inr (Or.inr ⟨n, le_rfl, Or.inl rfl⟩)⟩,
    fun _ ⟨_, o⟩ => (bounded _ o).1⟩,⟨⟨0, Or.inr (Or.inr ⟨n, le_rfl, Or.inr rfl⟩)⟩,
    fun _ ⟨_, o⟩ => (bounded _ o).2⟩, ?_⟩
  intro score
  have first : score (2, 1)=1 / v n := min_eq_right ((div_le_div_iff₀ vp up).2
    (by linarith only [ub.2, vb.1]))
  have second : score (1, 2)=1 / u n := min_eq_left ((div_le_div_iff₀ up vp).2
    (by linarith only [ub.1, vb.2]))
  have axes i : score (u i, 0)=0 ∧ score (0, v i)=0 := by
    have ui := (box i (choose i)).1.1; have vi := (box i (!(choose i))).1.1
    change 2<u i at ui; change 2<v i at vi
    dsimp [score]; simp [div_nonneg (by linarith : 0≤u i) up.le,
      div_nonneg (by linarith : 0≤v i) vp.le]
  intro p; cases ch : choose n
  · have lt : u n<v n := by dsimp [u, v, f]; rw [ch]; dsimp; linarith only [hp n]
    have pref := one_div_lt_one_div_of_lt up lt
    simp only [Bool.false_eq_true, ite_false]; constructor
    · rintro ⟨o, all⟩; have hy := all _ Y; rw [second] at hy
      rcases o with rfl|rfl|⟨i, _, rfl|rfl⟩
      · rw [first] at hy; exact (pref.not_ge hy).elim
      · rfl
      · rw [(axes i).1] at hy; exact ((one_div_pos.mpr up).not_ge hy).elim
      · rw [(axes i).2] at hy; exact ((one_div_pos.mpr up).not_ge hy).elim
    · rintro rfl; refine ⟨Y, ?_⟩; rintro q (rfl|rfl|⟨i, _, rfl|rfl⟩)
      · rw [first, second]; exact pref.le
      · exact le_rfl
      · rw [(axes i).1, second]; exact one_div_nonneg.mpr up.le
      · rw [(axes i).2, second]; exact one_div_nonneg.mpr up.le
  · have lt : v n<u n := by dsimp [u, v, f]; rw [ch]; dsimp; linarith only [hp n]
    have pref := one_div_lt_one_div_of_lt vp lt
    simp only [ite_true]; constructor
    · rintro ⟨o, all⟩; have hx := all _ X; rw [first] at hx
      rcases o with rfl|rfl|⟨i, _, rfl|rfl⟩
      · rfl
      · rw [second] at hx; exact (pref.not_ge hx).elim
      · rw [(axes i).1] at hx; exact ((one_div_pos.mpr vp).not_ge hx).elim
      · rw [(axes i).2] at hx; exact ((one_div_pos.mpr vp).not_ge hx).elim
    · rintro rfl; refine ⟨X, ?_⟩; rintro q (rfl|rfl|⟨i, _, rfl|rfl⟩)
      · exact le_rfl
      · rw [first, second]; exact pref.le
      · rw [(axes i).1, first]; exact one_div_nonneg.mpr vp.le
      · rw [(axes i).2, first]; exact one_div_nonneg.mpr vp.le

end MathlibExt.GameTheory.UnusedIdealOffers
