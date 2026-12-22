/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Using the threat of a second advertising layout -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.StandbyAdLayoutRevenue

/-- **Total pivot receipts with a choice between two layouts.** For real numbers $y,z,a$
the receipts are $\max(y,a(y+z))$ when $a(1+y)\le 1$, and
$(\max(y,a(y+z))-ay)+(\max(1,a(1+z))-a)$ otherwise. The formula ranks the buyers as
$1,y,z$ for every input. When $z\le y\le 1$ it is the total pivot revenue for three
advertisers valuing a click at $1,y,z$: a spotlight delivers one unit of reach to the top
buyer, a double layout delivers $a$ to each of the top two, the higher-value layout is
chosen, keeping the spotlight at ties, and a winner pays what the other buyers could obtain
without it, with either layout allowed, minus their allocated value.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 15.5, p. 286, asks about slot values
and pivot payments. The two feasible layouts are specified here. -/
def receipts (y z a : ℝ) :=
  let noTop := max y (a * (y + z)); let noSecond := max 1 (a * (1 + z))
  if a * (1 + y)≤1 then noTop else (noTop - a * y) + (noSecond - a)

/-- **Revenue-maximizing reach of a second layout.** Assume $0<z<y<1$ and consider the
receipts at reach $a$ for click values $1,y,z$. Reach $1/2$ earns $y$, reach $1$ earns $2z$,
and reach $1/(1+y)$ earns $\max(y,(y+z)/(1+y))$. Over reaches in $[1/2,1]$ the receipts attain
a greatest value, the largest of $y$, $2z$ and $(y+z)/(1+y)$. The receipts at reach $1/(1+y)$
exceed both $y$ and $2z$ exactly when $y^2<z<y/(1+2y)$, and in that case $1/(1+y)$ is the
only reach in $[1/2,1]$ attaining the greatest value. A real number $u$ with $0<u<y$ and
$y^2<u<y/(1+2y)$ exists exactly when $y<1/2$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 15.5, p. 286, gives the click-value
setting. The reach choice and exact bid window are derived here. -/
theorem design (y z : ℝ) (pos : 0 < z) (zy : z < y) (y1 : y < 1) :
    let I := Set.Icc (1 / 2 : ℝ) 1; let A := 1 / (1 + y); let P := A * (y + z)
    let B := max y (max P (2 * z)); let R := receipts y z
    R (1 / 2)=y ∧ R 1=2 * z ∧ R A=max y P ∧ IsGreatest (R '' I) B ∧
      ((y<R A ∧ 2 * z<R A) ↔ y ^ 2<z ∧ z<y / (1 + 2 * y)) ∧
      (y ^ 2<z → z<y / (1 + 2 * y) → ∀ a ∈ I, R a=B ↔ a=A) ∧
      ((∃ u ∈ Set.Ioo (0 : ℝ) y, y ^ 2<u ∧ u<y / (1 + 2 * y)) ↔ y<1 / 2) := by
  intro I A P B R; have yp := pos.trans zy; have z1 := zy.trans y1
  have den : 0<1 + y := by linarith
  have den2 : 0<1 + 2 * y := by linarith
  have ap : 0<A := div_pos zero_lt_one den
  have id : A * (1 + y)=1 := div_mul_cancel₀ _ den.ne'
  have aI : A ∈ I := ⟨(le_div_iff₀ den).2 (by linarith), (div_le_one den).2 (by linarith)⟩
  have pform : P=(y + z) / (1 + y) := by dsimp [P, A]; ring
  have lp : y<P ↔ y ^ 2<z := by
    rw [pform, lt_div_iff₀ den]; constructor <;> intro h <;> nlinarith only [h]
  have hp : 2 * z<P ↔ z<y / (1 + 2 * y) := by
    rw [pform, lt_div_iff₀ den, lt_div_iff₀ den2]; constructor <;> intro h <;> nlinarith only [h]
  have left : R (1 / 2)=y := by dsimp [R, receipts]; split_ifs <;> grind
  have right : R 1=2 * z := by dsimp [R, receipts]; split_ifs <;> grind
  have tie : R A=max y P := by dsimp only [R, receipts, P]; rw [ite_eq_left id.le]
  have pre a (ha : a≤A) : R a=max y (a * (y + z)) := by
    dsimp only [R, receipts]
    rw [ite_eq_left (by nlinarith only [id, mul_le_mul_of_nonneg_right ha den.le])]
  have post a (ha : A<a) (ax : a≤1) : R a<max y P ∨ R a=2 * a * z := by
    have cross : 1<a * (1 + y) := by nlinarith only [id, mul_lt_mul_of_pos_right ha den]
    dsimp only [R, receipts]; rw [ite_eq_right cross.not_ge]; by_cases outside : a * (1 + z)≤1
    · left; rw [max_eq_left outside, max_def]; split_ifs
      · apply lt_of_lt_of_le _ (le_max_right y P); dsimp [P]
        nlinarith only [id, mul_lt_mul_of_pos_right ha (show 0<1 - z by linarith)]
      · apply lt_of_lt_of_le _ (le_max_left y P); nlinarith only [cross]
    · right; have also : y≤a * (y + z) := by
        by_contra! low
        have need := mul_lt_mul_of_pos_right (lt_of_not_ge outside) yp
        have non := mul_nonneg (sub_nonneg.mpr y1.le) (mul_nonneg (ap.trans ha).le pos.le)
        nlinarith only [need, low, non]
      rw [max_eq_right also, max_eq_right (by linarith)]; ring
  have tB : max y P≤B := max_le (le_max_left ..) ((le_max_left P (2 * z)).trans (le_max_right ..))
  have ez : 2 * z≤B := (le_max_right P (2 * z)).trans (le_max_right ..)
  have upper a (ha : a ∈ I) : R a≤B := by
    rcases le_or_gt a A with before|after
    · rw [pre _ before]; apply le_trans _ tB
      exact max_le_max_left _ (mul_le_mul_of_nonneg_right before (by linarith))
    · rcases post _ after ha.2 with lo|eq
      · exact lo.le.trans tB
      · rw [eq]; nlinarith only [ez, mul_le_mul_of_nonneg_right ha.2 pos.le]
  refine ⟨left, right, tie,⟨?_, fun _ ⟨a, ha, e⟩ => e ▸ upper a ha⟩, ?_, ?_, ?_⟩
  · by_cases le : 2 * z≤max y P
    · exact ⟨A, aI, by rw [tie]; dsimp [B]; grind⟩
    · exact ⟨1,⟨by norm_num, le_rfl⟩, by rw [right]; dsimp [B]; grind⟩
  · rw [tie,← lp,← hp]; grind
  · intro l h a ia; have yp' := lp.mpr l; have zp := hp.mpr h
    have value : B=P := by dsimp [B]; grind
    rw [value]; constructor
    · intro best; rcases lt_trichotomy a A with lo|e|hi
      · rw [pre _ lo.le] at best
        have t := mul_lt_mul_of_pos_right lo (show 0<y + z by linarith)
        change _<P at t; grind
      · exact e
      · rcases post a hi ia.2 with small|eq
        · grind
        · nlinarith only [eq, best, zp, mul_le_mul_of_nonneg_right ia.2 pos.le]
    · rintro rfl; rw [tie, max_eq_right yp'.le]
  · have positive : 0<1 + 2 * y := by linarith
    have room : y ^ 2<y / (1 + 2 * y) ↔ y<1 / 2 := by
      rw [lt_div_iff₀ positive]
      have pref := mul_pos yp den
      constructor
      · intro h; by_contra! large
        nlinarith only [h, mul_nonneg pref.le (show 0≤2 * y - 1 by linarith)]
      · intro h; nlinarith only [mul_pos pref (show 0<1 - 2 * y by linarith)]
    constructor
    · rintro ⟨u, _, lo, hi⟩; exact room.mp (lo.trans hi)
    · intro h; have sep := room.mpr h
      have small : y / (1 + 2 * y)<y := (div_lt_iff₀ positive).2 (by
          nlinarith only [sq_pos_of_pos yp])
      let u := (y ^ 2 + y / (1 + 2 * y)) / 2
      refine ⟨u,⟨?_, ?_⟩, ?_, ?_⟩ <;> dsimp [u] <;> linarith [sq_nonneg y]

end MathlibExt.GameTheory.StandbyAdLayoutRevenue
