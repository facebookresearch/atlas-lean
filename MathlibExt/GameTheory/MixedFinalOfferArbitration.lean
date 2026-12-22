/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Equilibrium spread and risk in mixed final-offer arbitration -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.MixedFinalOfferArbitration

/-- **Mean monetary award for two final offers.** The lower party chooses $-x$ and the upper
party $y$, with $x,y$ between zero and $2s$. The midpoint is implemented with probability
$1-t$. Otherwise the offer nearest a neutral estimate, uniform on $[-s,s]$, wins. Its
cutoff is the midpoint, which is always in that interval. The lower party minimizes and
the upper party maximizes the same award. Offers coinciding at zero pay zero either way.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §12.4, pp. 210–211, considers bilateral settlement.
The lottery over settlement rules and its mean award are defined here. -/
def award (s t x y : ℝ) :=
  let l := (s + (y - x) / 2) / (2 * s)
  (1 - t) * ((y - x) / 2) + t * (l * (-x) + (1 - l) * y)

/-- **Equilibrium offers and the nonmonotone award variance.** For $s>0$ both equilibrium
magnitudes are $2s$ if final-offer arbitration has probability at most one half; otherwise
they are $s/t$. These are the unique best responses to every legal opposing offer. The
equilibrium award has mean zero, and its variance is $4ts^2$ up to the cutoff and $s^2/t$
above it. Thus the greatest equilibrium variance is $2s^2$, attained only at the equal
mixture, rather than by always using final offers. Risk neutrality is assumed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §12.4, pp. 210–211, uses a two-party agreement
setting. The capped arbitration game and variance maximum are analyzed here. -/
theorem equilibrium (s : ℝ) (ps : 0 < s) :
    let q := fun t : ℝ => if t ≤ 1 / 2 then 2 * s else s / t
    let var := fun t => t * (q t) ^ 2
    (∀ t ∈ Set.Icc (0 : ℝ) 1, let h := q t
      h ∈ Set.Icc 0 (2 * s) ∧ award s t h h=0 ∧
      (∀ x y, x ∈ Set.Icc 0 (2 * s) → y ∈ Set.Icc 0 (2 * s) →
        (award s t x y ≤ award s t h y ↔ x=h) ∧ (award s t x h ≤ award s t x y ↔ y=h)) ∧
      var t=(if t ≤ 1 / 2 then 4 * t * s ^ 2 else s ^ 2 / t)) ∧
      IsGreatest (Set.range fun t : Set.Icc (0 : ℝ) 1 =>
        var t.val) (2 * s ^ 2) ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, var t=2 * s ^ 2 ↔ t=1 / 2 := by
  intro q var
  let g := fun t z : ℝ => z / 2 - t * z ^ 2 / (4 * s)
  have form t x y : award s t x y=g t y - g t x := by dsimp [award, g]; field_simp; ring
  have legal t : q t ∈ Set.Icc 0 (2 * s) := by
    dsimp [q]; split_ifs with lo
    · exact ⟨by linarith, le_rfl⟩
    · have pt : 0 < t := by linarith
      exact ⟨(div_pos ps pt).le, (div_le_iff₀ pt).2 (by
        nlinarith [mul_pos ps (show 0 < t - 1 / 2 by linarith)])⟩
  have strict t (ht : t ∈ Set.Icc 0 1) z (hz : z ∈ Set.Icc 0 (2 * s)) (ne : z ≠ q t) :
      g t z < g t (q t) := by
    have diff : (g t (q t) - g t z) * (4 * s)=(q t - z) * (2 * s - t * (q t + z)) := by
      dsimp [g]; field_simp; ring
    rcases le_or_gt t (1 / 2) with low|high
    · have eq : q t=2 * s := ite_eq_left low; rw [eq] at diff ne ⊢
      have h := lt_of_le_of_ne hz.2 ne; have small : 0 < 2 * s - t * (2 * s + z) := by
        nlinarith only [h, mul_nonneg (show 0 ≤ 1 / 2 - t by linarith)
          (by linarith [hz.1] : 0 ≤ 2 * s + z)]
      exact sub_pos.mp (pos_of_mul_pos_left
        (diff.trans_gt (mul_pos (sub_pos.mpr h) small)) (by positivity))
    · have tp : 0 < t := by linarith
      have eq : q t * t=s := by dsimp [q]; rw [ite_eq_right high.not_ge, div_mul_cancel₀ _ tp.ne']
      have h := sq_pos_of_ne_zero (sub_ne_zero.mpr ne)
      have sq := mul_pos tp h; by_contra! bad
      nlinarith only [diff, congrArg (fun u : ℝ => 2 * u * (q t - z)) eq, sq,
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr bad) (by positivity : 0 ≤ 4 * s)]
  have bound t (ht : t ∈ Set.Icc 0 1) : var t ≤ 2 * s ^ 2 ∧ (var t=2 * s ^ 2 ↔ t=1 / 2) := by
    dsimp [var, q]; split_ifs with low
    · by_cases eq : t=1 / 2
      · rw [eq]; constructor <;> norm_num <;> ring_nf; simp
      · have p := mul_pos (sq_pos_of_pos ps) (sub_pos.mpr (lt_of_le_of_ne low eq))
        have lt : t * (2 * s) ^ 2 < 2 * s ^ 2 := by nlinarith only [p]
        exact ⟨lt.le, by grind⟩
    · have tp : 0 < t := by linarith
      have h := mul_pos (sq_pos_of_pos ps) (show 0 < 2 * t - 1 by linarith)
      have eq : t * (s / t) ^ 2=s ^ 2 / t := by field_simp
      rw [eq]; have lt : s ^ 2 / t < 2 * s ^ 2 := (div_lt_iff₀ tp).2 (by linarith only [h])
      exact ⟨lt.le, by grind⟩
  refine ⟨?_, ?_, fun t ht => (bound t ht).2⟩
  · intro t ht h; refine ⟨legal t, by rw [form]; ring, ?_, ?_⟩
    · intro x y hx hy; simp only [form, sub_le_sub_iff_left, sub_le_sub_iff_right]
      constructor <;> constructor
      · intro le; by_contra ne; exact (strict t ht x hx ne).not_ge le
      · rintro rfl; rfl
      · intro le; by_contra ne; exact (strict t ht y hy ne).not_ge le
      · rintro rfl; rfl
    · dsimp [var, q]; split_ifs with small
      · ring
      · have tp : 0 < t := by linarith
        field_simp
  · constructor
    · exact ⟨⟨1 / 2, by constructor <;> norm_num⟩,
        (bound (1 / 2) (by constructor <;> norm_num)).2.mpr rfl⟩
    · rintro _ ⟨t, rfl⟩; exact (bound t.val t.property).1

end MathlibExt.GameTheory.MixedFinalOfferArbitration
