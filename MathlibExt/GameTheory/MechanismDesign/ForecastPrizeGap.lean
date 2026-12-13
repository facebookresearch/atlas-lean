/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # An isolated top forecast and an interior band in a prize competition -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ForecastPrizeGap

/-- **Rank prize less expected quadratic reporting loss.** Two forecasters agree that
success has probability $3/4$. Write a probability report as $(3+x)/4$, so $-3≤x≤1$,
and truth is $x=0$. The closer forecast to the binary outcome wins, splitting ties.
A larger report wins on success and a smaller one on failure. After dropping an
additive constant and rescaling, the expected prize is one for reporting higher, zero
for lower, and one half for a tie. The separate accuracy award subtracts $c x^2$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Corollary 16.3.7, p. 295, gives a quadratic
scoring rule. The report competition and its prize are defined here. -/
def net (c x y : ℝ) := (if y<x then 1 else if x=y then 1 / 2 else 0) - c * x ^ 2

/-- **A proper accuracy award can coexist with a forecast gap and a mass at certainty.**
Choose any $0<b<1$ and set $c=1/(2-b^2)$. There is no pure equilibrium. Against the
lottery with cumulative mass $c x^2$ from zero through $b$, no mass between $b$ and
one, and the remaining mass at one, the best responses are exactly $[0,b]$ and one.
In particular two copies of this lottery are mutually optimal. Both its continuous
part and its atom are positive. The half share on ties at the atom is essential;
reports immediately below certainty do strictly worse than reporting certainty itself.
A uniform seed generates the lottery: invert the quadratic cumulative mass through $b$,
then send all the remaining seeds to certainty.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Corollary 16.3.7, p. 295, concerns expected
scores at fixed probabilities. The prize-adjusted incentive and lottery are proved here. -/
theorem gap (b : ℝ) (band : b ∈ Set.Ioo 0 1) :
    let I := Set.Icc (-3 : ℝ) 1; let c := 1 / (2 - b ^ 2); let M := c * b ^ 2
    let H := fun x : ℝ =>
      if x<0 then 0 else if x≤b then c * x ^ 2 else if x<1 then M else (1 + M) / 2
    let u := fun x => H x - c * x ^ 2
    let best := fun f x => x ∈ I ∧ ∀ z ∈ I, f z≤f x
    let draw := fun v : ℝ => if v≤M then Real.sqrt (v / c) else 1
    (∀ v ∈ Set.Icc (0 : ℝ) 1, (draw v=1 ↔ M<v) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) b, (draw v≤x ↔ v≤c * x ^ 2)) ∧
    0<M ∧ M<1 ∧ (∀ x, best u x ↔ x ∈ Set.Icc 0 b ∨ x=1) ∧
      ¬∃ x y, best (fun z => net c z y) x ∧ best (fun z => net c z x) y := by
  intro I c M H u best draw
  have sq := mul_pos (sub_pos.mpr band.2) (show 0<1 + b by linarith only [band.1])
  have den : 1<2 - b ^ 2 := by nlinarith only [sq]
  have cp : 0<c := one_div_pos.mpr (by linarith)
  have c1 : c<1 := (div_lt_one (by linarith : 0<2 - b ^ 2)).2 den
  have id : c * (2 - b ^ 2)=1 := div_mul_cancel₀ _ (by linarith only [den] : 2 - b ^ 2≠0)
  have mid : 1 / 2<c := by nlinarith only [id, mul_pos cp (sq_pos_of_pos band.1)]
  have atom : (1 + M) / 2=c := by dsimp [M]; linarith only [id]
  have zero : (0 : ℝ) ∈ I := by constructor <;> norm_num
  have truth : u 0=0 := by dsimp [u, H]; simp [band.1.le]
  have test x (ix : x ∈ I) : u x≤0 ∧ (u x=0 ↔ x ∈ Set.Icc 0 b ∨ x=1) := by
    dsimp [u, H]; by_cases neg : x<0
    · rw [ite_eq_left neg]; have cost := mul_pos cp (sq_pos_of_ne_zero neg.ne)
      exact ⟨by linarith, iff_of_false (by linarith) (by rintro (h|e) <;> grind)⟩
    · rw [ite_eq_right neg]; by_cases le : x≤b
      · rw [ite_eq_left le, sub_self]
        exact ⟨le_rfl, iff_of_true rfl (Or.inl ⟨le_of_not_gt neg, le⟩)⟩
      · rw [ite_eq_right le]; rcases lt_or_eq_of_le ix.2 with lt|e
        · rw [ite_eq_left lt]; have loss := mul_pos cp (mul_pos (sub_pos.mpr (lt_of_not_ge le))
              (show 0<x + b by linarith only [band.1, le])); dsimp [M]
          exact ⟨by nlinarith only [loss], iff_of_false (by nlinarith only [loss]) (by grind)⟩
        · subst x; rw [ite_eq_right (lt_irrefl _), atom]; norm_num
  have cut v (nn : 0≤v) x (xn : 0≤x) : Real.sqrt (v / c)≤x ↔ v≤c * x ^ 2 := by
    rw [Real.sqrt_le_iff, div_le_iff₀ cp, mul_comm (x ^ 2) c]; simp [xn]
  refine ⟨?_, mul_pos cp (sq_pos_of_pos band.1), by linarith only [atom, c1], ?_, ?_⟩
  · intro v vv; by_cases below : v≤M
    · dsimp only [draw]; rw [ite_eq_left below]
      have small := (cut v vv.1 b band.1.le).2 below
      exact ⟨iff_of_false (by linarith only [small, band.2]) below.not_gt,
        fun x hx => cut v vv.1 x hx.1⟩
    · dsimp only [draw]; rw [ite_eq_right below]; refine ⟨iff_of_true rfl (lt_of_not_ge below), ?_⟩
      intro x hx
      have hi := mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith only [hx.1, band.1]) hx.2) cp.le
      change c * x ^ 2≤M at hi
      exact iff_of_false (by linarith only [hx.2, band.2]) (fun h => below (h.trans hi))
  · intro x; constructor
    · rintro ⟨ix, win⟩; exact (test _ ix).2.1 (le_antisymm (test _ ix).1 (truth ▸ win _ zero))
    · intro pick; have ix : x ∈ I := by rcases pick with h|e <;> constructor <;> grind [band.2]
      refine ⟨ix, ?_⟩; intro z hz; rw [(test _ ix).2.2 pick]; exact (test _ hz).1
  · rintro ⟨x, y, A, B⟩
    have distinct p q (pw : best (fun z => net c z q) p) (qw : best (fun z => net c z p) q)
        (order : q<p) : False := by
      by_cases pos : 0<p
      · let z := (p + max 0 q) / 2
        have zp : 0<z := by dsimp [z]; linarith only [pos, le_max_left 0 q]
        have low : q<z := by dsimp [z]; linarith only [order, le_max_right 0 q]
        have high : z<p := by dsimp [z]; grind
        have w := pw.2 z ⟨by linarith only [zp], high.le.trans pw.1.2⟩
        simp only [net, low, order, ite_true] at w
        nlinarith only [w, mul_pos cp (mul_pos (sub_pos.mpr high) (show 0<p + z by linarith))]
      · have w := qw.2 p pw.1
        simp only [net, lt_irrefl, ite_false, ite_true, order.not_gt, order.ne] at w
        nlinarith only [w, mul_neg_of_pos_of_neg cp (mul_neg_of_pos_of_neg (sub_pos.mpr order)
          (show p + q<0 by linarith only [pos, order]))]
    rcases lt_trichotomy x y with lt|eq|lt
    · exact distinct y x B A lt
    · subst y; rcases lt_or_eq_of_le A.1.2 with lt|eq
      · let d := (1 - x) / 16; have dp : 0<d := by dsimp [d]; linarith
        have small : d≤1 / 4 := by dsimp [d]; linarith only [A.1.1]
        have plus : x<x + d := by linarith
        have ix : x + d ∈ I := ⟨by linarith only [A.1.1, dp], by dsimp [d]; linarith⟩
        have w := A.2 _ ix; simp only [net, plus, ite_true, lt_irrefl, ite_false] at w
        have sum : 2 * x + d≤2 := by linarith only [ix.2, lt]
        have lim := mul_le_mul_of_nonneg_left sum dp.le
        nlinarith only [w, mul_le_mul_of_nonneg_left lim cp.le,
          mul_le_mul_of_nonneg_left small (show 0≤2 * c by positivity), c1]
      · subst x; have w := A.2 _ zero; norm_num [net] at w; linarith
    · exact distinct x y A B lt

end MathlibExt.GameTheory.ForecastPrizeGap
