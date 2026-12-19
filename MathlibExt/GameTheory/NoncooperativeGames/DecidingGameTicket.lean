/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # When to spend a performance ticket in a finite series -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.DecidingGameTicket

/-- **Series accounts with an unused performance ticket.** The two score coordinates
are wins still needed by the team and its rival. Games are independent with team
win chance $p$. Once, immediately before a live game, the team may instead choose
chance $r$ and pay $c$ whether it wins or loses. A series win pays one. The three
entries $(W, H, V)$ are title chance without the ticket, probability of reaching a game both
sides must win under ordinary play, and best expected net payoff with the ticket.
For all real $p$, $r$, $c$, the entries are $(1, 0, 1)$ when the team needs no win (so the
score $(0, 0)$ counts as a team win) and $(0, 0, 0)$ when only the rival needs none. At a live
score, writing $X'$ and $X''$ for an entry's values after a win and after a loss of the next
game, $W = pW' + (1-p)W''$; $H = 1$ at the score $(1, 1)$ and $H = pH' + (1-p)H''$ otherwise;
and $V = \max(rW' + (1-r)W'' - c,\ pV' + (1-p)V'')$. For $0 \le p, r \le 1$ these are the
chances and the payoff described above.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Section 6.1, p. 115, compares actions using
continuation values. These score accounts and the per-use charge are defined here. -/
def book (p r c : ℝ) : ℕ → ℕ → ℝ × ℝ × ℝ
  | 0, _ => (1, 0, 1)
  | _ + 1, 0 => (0, 0, 0)
  | a + 1, b + 1 =>
    let L := book p r c a (b + 1); let R := book p r c (a + 1) b
    (p * L.1 + (1 - p) * R.1, if a=0 ∧ b=0 then 1 else p * L.2.1 + (1 - p) * R.2.1,
      max (r * L.1 + (1 - r) * R.1 - c) (p * L.2.2 + (1 - p) * R.2.2))

/-- **Only a game deciding the whole series merits a positive exercise charge.**
For independent games with $0<p<r≤1$ and a use fee strictly between zero and
$r-p$, the option adds its one-game net gain times the ordinary probability of
reaching a double match point. At every live score, forcing immediate use costs
exactly the fee times the chance that ordinary play never reaches double match
point. This loss vanishes exactly when *both* teams need only one more win;
being one loss away from elimination does not by itself justify exercising.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Section 6.1, p. 115, supplies backward
comparison. The exercise loss and its strictness are derived here. -/
theorem timing (p r c : ℝ) (hp : 0 < p) (pr : p < r ∧ r ≤ 1) (hc : 0 < c ∧ c < r - p) :
    let B := book p r c; let W := fun a b => (B a b).1
    let H := fun a b => (B a b).2.1; let V := fun a b => (B a b).2.2
    (∀ a b, V a b=W a b + (r - p - c) * H a b) ∧ ∀ a b : ℕ,
      let loss := V (a + 1) (b + 1) - (r * W a (b + 1) + (1 - r) * W (a + 1) b - c)
      loss=c * (1 - H (a + 1) (b + 1)) ∧ (loss=0 ↔ a=0 ∧ b=0) := by
  intro B W H V
  have pl : 0<1 - p := by linarith [pr.1, pr.2]
  have w a b : W (a + 1) (b + 1)=p * W a (b + 1) + (1 - p) * W (a + 1) b := by
    simp only [B, W, book]
  have step a b : H (a + 1) (b + 1)=if a=0 ∧ b=0 then 1 else
      p * H a (b + 1) + (1 - p) * H (a + 1) b := by simp only [B, H, book]
  have wz b : W 0 b=1 := by simp [W, B, book]
  have w0 a : W (a + 1) 0=0 := by simp [W, B, book]
  have hz b : H 0 b=0 := by simp [H, B, book]
  have h0 a : H (a + 1) 0=0 := by simp [H, B, book]
  have gain a b : H (a + 1) (b + 1)=W a (b + 1) - W (a + 1) b := by
    induction a generalizing b with
    | zero =>
      induction b with
      | zero => norm_num [H, W, B, book]
      | succ b ih =>
        rw [step, w]; simp only [Nat.succ_ne_zero, and_false,↓reduceIte]
        rw [ih]; simp only [wz, hz]; ring
    | succ a ih =>
      induction b with
      | zero =>
        rw [step, w]; simp only [Nat.succ_ne_zero, false_and,↓reduceIte, ih]
        simp only [w0, h0]; ring
      | succ b jh =>
        rw [step]; simp only [Nat.succ_ne_zero, false_and,↓reduceIte]
        rw [ih, jh, w a (b + 1), w (a + 1) b]; ring
  have bounds a b : H a b≤1 ∧ (H a b=1 ↔ a=1 ∧ b=1) := by
    induction a generalizing b with
    | zero => norm_num [H, B, book]
    | succ a ih =>
      induction b with
      | zero => norm_num [H, B, book]
      | succ b jh =>
        rw [step]; by_cases last : a=0 ∧ b=0
        · obtain ⟨rfl, rfl⟩ := last; norm_num
        · simp only [last,↓reduceIte]; have l := ih (b + 1)
          have low : p * H a (b + 1) + (1 - p) * H (a + 1) b<1 := by
            by_cases eq : H a (b + 1)=1
            · obtain ⟨ax, bx⟩ := l.2.mp eq
              have lt : H (a + 1) b<1 := lt_of_le_of_ne jh.1 (by
                intro e; obtain ⟨ay, _⟩ := jh.2.mp e; omega)
              rw [eq]; nlinarith only [mul_lt_mul_of_pos_left lt pl]
            · nlinarith only [mul_lt_mul_of_pos_left (lt_of_le_of_ne l.1 eq) hp,
                mul_le_mul_of_nonneg_left jh.1 pl.le]
          exact ⟨low.le, fun e => False.elim (low.ne e),
            fun ⟨x, y⟩ => False.elim (last (by omega))⟩
  have val a b : V a b=W a b + (r - p - c) * H a b := by
    induction a generalizing b with
    | zero => simp [V, W, H, B, book]
    | succ a ih =>
      induction b with
      | zero => simp [V, W, H, B, book]
      | succ b jh =>
        have next : V (a + 1) (b + 1)=max (r * W a (b + 1) + (1 - r) * W (a + 1) b - c)
            (p * V a (b + 1) + (1 - p) * V (a + 1) b) := by simp only [V, W, B, book]
        rw [next]
        rw [ih, jh, w]; by_cases last : a=0 ∧ b=0
        · obtain ⟨rfl, rfl⟩ := last; norm_num [H, W, B, book]; grind [hc.2]
        · have eq := step a b; simp only [last,↓reduceIte] at eq
          have g := gain a b; have bound := (bounds (a + 1) (b + 1)).1
          have diff := mul_nonneg hc.1.le (sub_nonneg.mpr bound)
          apply max_eq_iff.mpr; right; constructor
          · nlinarith only [congrArg (fun x : ℝ => (r - p - c) * x) eq]
          · nlinarith only [diff, congrArg (fun x : ℝ => (r - p) * x) g,
              congrArg (fun x : ℝ => (r - p - c) * x) eq]
  refine ⟨val, ?_⟩; intro a b loss
  have e : loss=c * (1 - H (a + 1) (b + 1)) := by
    dsimp only [loss]; rw [val, w, gain]; ring
  refine ⟨e, ?_⟩; rw [e, mul_eq_zero]; have h := (bounds (a + 1) (b + 1)).2
  constructor
  · rintro (z|z); · linarith [hc.1]
    obtain ⟨l, r⟩ := h.mp (by linarith only [z]); omega
  · rintro ⟨rfl, rfl⟩; right; rw [h.mpr ⟨rfl, rfl⟩]; ring

end MathlibExt.GameTheory.DecidingGameTicket
