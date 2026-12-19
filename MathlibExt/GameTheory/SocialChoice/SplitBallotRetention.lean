/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Keeping one side of a split vote for the next hearing -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.SplitBallotRetention

/-- **Winner probability and further hearings after a split pair.** Require two
matching ballots. Each new ballot independently favors the first side with rate
$p$. Whenever there is a split, keep the first side with probability $a$, the
second with probability $b$, or discard both otherwise. A retained ballot needs
one new partner; a discarded pair needs two fresh ballots. Divide the probability
of an affirmative agreement and the number of fresh ballots per attempt by the
agreement probability: after another split the same rule starts again.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, gives independent
randomization. The hearing and retention procedures are specified here. -/
def readings (p a b : ℝ) :=
  let q := 1 - p; let d := 1 - a - b; let yes := a * p + d * p ^ 2; let no := b * q + d * q ^ 2
  (yes / (yes + no), (1 + d) / (yes + no))

/-- **The winner rate and expected hearing bill identify the whole retention lottery.**
For known $0<p<1$, observe these quantities conditional on an initial split. The
winner rate alone fixes the per-attempt agreement rate; adding the hearing bill
determines both retention probabilities. The all-fresh winner law is preserved
exactly when $a(1-p)=bp$. Among rules preserving it the unique fastest keeps a
ballot every time, favoring the affirmative ballot with probability $p$, and needs
half as many additional hearings as repeatedly drawing fresh pairs. A rule with
fixed coefficients preserving fresh-pair winners at two different underlying
rates must discard both ballots after every split.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, supplies the draw
convention. The identification and cost comparison are derived here. -/
theorem retention (p : ℝ) (rate : p ∈ Set.Ioo (0 : ℝ) 1) :
    let good := fun a b : ℝ => 0≤a ∧ 0≤b ∧ a + b≤1
    let q := 1 - p; let T := p ^ 2 + q ^ 2; let W := fun a b => (readings p a b).1
    let L := fun a b => (readings p a b).2
    (∀ a b, good a b → let w := W a b; let s := 1 / (w / p + (1 - w) / q)
      1 - a - b=L a b * s - 1 ∧ a=(w * s - (1 - a - b) * p ^ 2) / p ∧
        b=((1 - w) * s - (1 - a - b) * q ^ 2) / q) ∧
      (∀ a b, good a b → (W a b=W 0 0 ↔ a * q=b * p) ∧ (W a b=W 0 0 →
        1 / T≤L a b ∧ (L a b=1 / T ↔ a=p ∧ b=q))) ∧
      good p q ∧ W p q=W 0 0 ∧ 2 * L p q=L 0 0 ∧
      ∀ a b t : ℝ, good a b → t≠p → a * q=b * p → a * (1 - t)=b * t → a=0 ∧ b=0 := by
  intro good q T W L; have pp := rate.1; have qp : 0<q := sub_pos.mpr rate.2
  have sum : p + q=1 := by dsimp [q]; ring
  have tp : 0<T := add_pos (sq_pos_of_pos pp) (sq_pos_of_pos qp)
  let s := fun a b : ℝ => a * p + b * q + (1 - a - b) * T
  have pos a b (h : good a b) : 0<s a b := by
    have dn : 0≤1 - a - b := by linarith [h.2.2]
    dsimp [s]; by_cases e : 0<a
    · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos e pp)
        (mul_nonneg h.2.1 qp.le)) (mul_nonneg dn tp.le)
    · have az : a=0 := le_antisymm (le_of_not_gt e) h.1; rw [az]; by_cases f : 0<b
      · nlinarith only [mul_pos f qp, mul_nonneg dn tp.le, az, congrArg (fun x : ℝ => x * T) az]
      · have bz := le_antisymm (le_of_not_gt f) h.2.1; simp [bz, tp]
  have laws a b (h : good a b) : W a b * s a b=a * p + (1 - a - b) * p ^ 2 ∧
      (1 - W a b) * s a b=b * q + (1 - a - b) * q ^ 2 ∧ L a b * s a b=1 + (1 - a - b) := by
    have nz := (pos a b h).ne'
    have eq : a * p + (1 - a - b) * p ^ 2 + (b * q + (1 - a - b) * q ^ 2)=s a b := by
      dsimp [s, T]; ring
    have win : W a b=(a * p + (1 - a - b) * p ^ 2) / (s a b) := by
      change _ / (a * p + (1 - a - b) * p ^ 2 + (b * q + (1 - a - b) * q ^ 2))=_; rw [eq]
    have time : L a b=(1 + (1 - a - b)) / (s a b) := by
      change _ / (a * p + (1 - a - b) * p ^ 2 + (b * q + (1 - a - b) * q ^ 2))=_; rw [eq]
    rw [win, time, div_mul_cancel₀ _ nz, div_mul_cancel₀ _ nz]; constructor
    · rfl
    · refine ⟨?_, rfl⟩; rw [sub_mul, one_mul, div_mul_cancel₀ _ nz,← eq]; ring
  have empty : W 0 0=p ^ 2 / T ∧ L 0 0=2 / T := by norm_num [W, L, readings, T, q]
  have keep a b (h : good a b) : W a b=W 0 0 ↔ a * q=b * p := by
    obtain ⟨u, v, _⟩ := laws a b h; rw [empty.1]; constructor
    · intro w; have z := (eq_div_iff tp.ne').1 w
      have e : p * q * (a * q - b * p)=0 := by
        dsimp [T] at z; linear_combination -q ^ 2 * u + p ^ 2 * v + (s a b) * z
      exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (mul_pos pp qp).ne')
    · intro same
      have ax : a=p * (a + b) := by nlinarith only [same, congrArg (fun x : ℝ => a * x) sum]
      have bx : b=q * (a + b) := by nlinarith only [same, congrArg (fun x : ℝ => b * x) sum]
      have sameS : s a b=T := by dsimp [s, T]; nlinarith only [congrArg (p*·) ax, congrArg (q*·) bx]
      rw [sameS] at u; apply (eq_div_iff tp.ne').2; nlinarith only [u, congrArg (p*·) ax]
  refine ⟨?_, ?_,⟨pp.le, qp.le, sum.le⟩, (keep p q ⟨pp.le, qp.le, sum.le⟩).2 (mul_comm ..), ?_, ?_⟩
  · intro a b h w S; obtain ⟨u, v, l⟩ := laws a b h
    have ax : w * s a b / p=a + (1 - a - b) * p := by
      apply (div_eq_iff pp.ne').2; dsimp [w]; nlinarith only [u]
    have bx : (1 - w) * s a b / q=b + (1 - a - b) * q := by
      apply (div_eq_iff qp.ne').2; dsimp [w]; nlinarith only [v]
    have inv : (w / p + (1 - w) / q) * s a b=1 := by
      calc
        _ = w * s a b / p + (1 - w) * s a b / q := by ring
        _ = 1 := by rw [ax, bx]; nlinarith only [congrArg (fun x : ℝ => (1 - a - b) * x) sum]
    have den : w / p + (1 - w) / q≠0 := by intro z; rw [z, zero_mul] at inv; norm_num at inv
    have sr : S=s a b := (div_eq_iff den).2 (by nlinarith only [inv])
    rw [sr]; exact ⟨by linarith only [l], (eq_div_iff pp.ne').2 (by dsimp [w]; linarith only [u]),
      (eq_div_iff qp.ne').2 (by dsimp [w]; linarith only [v])⟩
  · intro a b h; refine ⟨keep a b h, ?_⟩; intro law; have eq := (keep a b h).1 law
    have ax : a=p * (a + b) := by nlinarith only [eq, congrArg (a*·) sum]
    have bx : b=q * (a + b) := by nlinarith only [eq, congrArg (b*·) sum]
    have sameS : s a b=T := by dsimp [s, T]; nlinarith only [congrArg (p*·) ax, congrArg (q*·) bx]
    have bill := (laws a b h).2.2; rw [sameS] at bill
    refine ⟨(div_le_iff₀ tp).2 (by linarith [h.2.2]), ?_, ?_⟩
    · intro hit; rw [hit, div_mul_cancel₀ _ tp.ne'] at bill
      have unit : a + b=1 := by linarith
      rw [unit, mul_one] at ax bx
      exact ⟨ax, bx⟩
    · rintro ⟨rfl, rfl⟩; apply (eq_div_iff tp.ne').2; linarith only [bill, sum]
  · have bill := (laws p q ⟨pp.le, qp.le, sum.le⟩).2.2
    have es : s p q=T := by dsimp [s]; rw [show 1 - p - q=0 by linarith]; dsimp [T]; ring
    rw [es] at bill; rw [empty.2]; apply (eq_div_iff tp.ne').2; nlinarith only [sum, bill]
  · intro a b t h diff x y
    have z : (t - p) * (a + b)=0 := by dsimp [q] at x; nlinarith only [x, y]
    have e := (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr diff)
    constructor <;> linarith [h.1, h.2.1]

end MathlibExt.GameTheory.SplitBallotRetention
