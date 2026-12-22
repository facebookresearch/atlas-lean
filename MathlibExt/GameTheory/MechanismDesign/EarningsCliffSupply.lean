/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # A downward labor-supply branch at an earnings-tested grant -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.EarningsCliffSupply

/-- **Worker payoff with an inclusive earnings ceiling.** At wage $w$ the worker picks
nonnegative hours $x$. Earnings are $wx$ and effort costs $x^2/2$. A grant worth $b^2/2$
is paid when earnings are at most one; exceeding one forfeits the entire grant. The
worker is free to stay exactly at the ceiling.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 4.11, p. 96, considers work versus
aid. The continuous hours and eligibility rule are defined here. -/
def net (b w x : ℝ) := w * x - x ^ 2 / 2 + (if w * x≤1 then b ^ 2 / 2 else 0)

/-- **Higher wages reduce hours before triggering a jump out of eligibility.** For
$b>0$ the exit wage is $W=(b+\sqrt{b^2+4})/2>1$. At positive wages up to one, the unique
best hours are $w$. From one to $W$ the worker bunches at $1/w$, so hours strictly fall
as wages rise while earnings stay at one. At $W$ exactly $1/W$ and $W$ maximize payoff;
they differ by $b$ hours. Above $W$ only $w$ is optimal and the grant is forfeited.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 4.11, p. 96, describes work and
aid choices. The wage thresholds and discrete exit in hours are proved here. -/
theorem hours (b : ℝ) (grant : 0 < b) :
    let W := (b + Real.sqrt (b ^ 2 + 4)) / 2
    let best := fun w x => 0≤x ∧ ∀ y≥0, net b w y ≤ net b w x
    1<W ∧ W - 1 / W=b ∧ (∀ w>0,∀ x, best w x ↔
      (w≤1 ∧ x=w) ∨ (1<w ∧ w≤W ∧ x=1 / w) ∨ (W≤w ∧ x=w)) ∧
      (∀ u v : ℝ, 1<u → u<v → v<W → ∀ x y, best u x → best v y → y<x) := by
  intro W best
  have sq := Real.sq_sqrt (show 0≤b ^ 2 + 4 by positivity); have sp := Real.sqrt_nonneg (b ^ 2 + 4)
  have more : 1<W := by dsimp [W]; nlinarith only [sq, sp, grant, sq_nonneg b]
  have wp : 0<W := by linarith
  have poly : W ^ 2 - b * W=1 := by dsimp [W]; linarith only [sq]
  have jump : W - 1 / W=b := by field_simp; nlinarith only [poly]
  have compare (u v : ℝ) (up : 0<u) (lt : u<v) : u - 1 / u < v - 1 / v := by
    linarith only [lt, one_div_lt_one_div_of_lt up lt]
  have rule w (pos : 0<w) x : best w x ↔ (w≤1 ∧ x=w) ∨
      (1<w ∧ w≤W ∧ x=1 / w) ∨ (W≤w ∧ x=w) := by
    let c := 1 / w; have cp : 0<c := one_div_pos.mpr pos
    have wc : w * c=1 := by dsimp [c]; field_simp
    have elig y : w * y≤1 ↔ y≤c := by rw [← wc]; exact mul_le_mul_iff_right₀ pos
    by_cases low : w≤1
    · have ew : w * w≤1 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr low) (show 0≤w + 1 by linarith)]
      have win y (ne : y≠w) : net b w y < net b w w := by
        dsimp [net]; rw [ite_eq_left ew]; split_ifs <;> nlinarith only [sq_pos_of_ne_zero
          (sub_ne_zero.mpr ne), sq_nonneg b]
      constructor
      · intro h; left; refine ⟨low, ?_⟩; by_contra ne; exact (win x ne).not_ge (h.2 _ pos.le)
      · rintro (⟨_, rfl⟩|⟨z, _⟩|⟨z, rfl⟩)
        · exact ⟨pos.le, fun y _ =>
            (eq_or_ne y _).elim (fun e => e ▸ le_rfl) (fun e => (win _ e).le)⟩
        · exact (z.not_ge low).elim
        · linarith only [z, low, more]
    · have hi := lt_of_not_ge low; have cw : c<w := (div_lt_iff₀ pos).2 (by nlinarith)
      have ew : ¬w * w≤1 := mt (elig w).1 cw.not_ge
      have gap : net b w c - net b w w=(b ^ 2 - (w - c) ^ 2) / 2 := by
        dsimp [net]; rw [ite_eq_left ((elig c).2 le_rfl), ite_eq_right ew]; ring
      have first y (le : y≤c) (ne : y≠c) : net b w y < net b w c := by
        dsimp [net]; rw [ite_eq_left ((elig _).2 le), ite_eq_left ((elig _).2 le_rfl)]
        nlinarith only [mul_pos (sub_pos.mpr (lt_of_le_of_ne le ne))
          (show 0<2 * w - y - c by linarith)]
      have second y (gt : c<y) (ne : y≠w) : net b w y < net b w w := by
        dsimp [net]; rw [ite_eq_right (mt (elig _).1 gt.not_ge), ite_eq_right ew]
        nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
      have a : net b w w ≤ net b w c ↔ w≤W := by
        rcases lt_trichotomy w W with lt|eq|lt
        · have z := compare _ _ pos lt; rw [jump] at z; change w - c<b at z
          exact iff_of_true (by
            nlinarith only [gap, mul_pos (sub_pos.mpr z) (show 0<b + (w - c) by linarith)]) lt.le
        · subst w; change W - c=b at jump; rw [jump, sub_self, zero_div] at gap
          simp [show net b W c=net b W W by linarith]
        · have z := compare _ _ wp lt; rw [jump] at z; change b<w - c at z
          exact iff_of_false (by
            nlinarith only [gap, mul_pos (sub_pos.mpr z)
              (show 0<b + (w - c) by linarith)]) lt.not_ge
      have z : net b w c ≤ net b w w ↔ W≤w := by
        rcases lt_trichotomy w W with lt|eq|lt
        · have z := compare _ _ pos lt; rw [jump] at z; change w - c<b at z
          exact iff_of_false (by
            nlinarith only [gap, mul_pos (sub_pos.mpr z)
              (show 0<b + (w - c) by linarith)]) lt.not_ge
        · subst w; change W - c=b at jump; rw [jump, sub_self, zero_div] at gap
          simp [show net b W c=net b W W by linarith]
        · have z := compare _ _ wp lt; rw [jump] at z; change b<w - c at z
          exact iff_of_true (by
            nlinarith only [gap, mul_pos (sub_pos.mpr z) (show 0<b + (w - c) by linarith)]) lt.le
      have bound y : net b w y ≤ max (net b w c) (net b w w) := by
        rcases le_or_gt y c with le|gt
        · apply le_trans _ (le_max_left ..)
          exact ((eq_or_ne y c).elim (fun e => e ▸ le_rfl) (fun e => (first _ le e).le))
        · apply le_trans _ (le_max_right ..)
          exact ((eq_or_ne y w).elim (fun e => e ▸ le_rfl) (fun e => (second _ gt e).le))
      constructor
      · intro h; right; rcases le_or_gt x c with le|gt
        · have e : x=c := by by_contra ne; exact (first _ le ne).not_ge (h.2 _ cp.le)
          subst x; exact Or.inl ⟨hi, a.1 (h.2 _ pos.le), rfl⟩
        · have e : x=w := by by_contra ne; exact (second _ gt ne).not_ge (h.2 _ pos.le)
          subst x; exact Or.inr ⟨z.1 (h.2 _ cp.le), rfl⟩
      · rintro (⟨no, _⟩|⟨_, le, rfl⟩|⟨le, rfl⟩)
        · exact (low no).elim
        · exact ⟨cp.le, fun y _ => (bound y).trans (max_le le_rfl (a.2 le))⟩
        · exact ⟨pos.le, fun y _ => (bound y).trans (max_le (z.2 le) le_rfl)⟩
  refine ⟨more, jump, rule, ?_⟩; intro u v u1 uv vw x y hx hy
  rcases (rule _ (by linarith) _).1 hx with ⟨z, _⟩|⟨_, _, rfl⟩|⟨z, _⟩ <;>
    rcases (rule _ (by linarith) _).1 hy with ⟨z', _⟩|⟨_, _, rfl⟩|⟨z', _⟩ <;>
    first | exact one_div_lt_one_div_of_lt (by linarith) uv | linarith

end MathlibExt.GameTheory.EarningsCliffSupply
