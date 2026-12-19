/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # A public action indicator can reverse the optimal support -/

@[expose] public section
namespace MathlibExt.GameTheory.ActionCamouflageSwitch

/-- **Payoff against two independently chosen public-contingency replies.** The row
probabilities of actions $A,B,C$ are $a,b,c$. Against columns left and right the row
payoffs are $(1,0),(0,1),(1-d,-d)$. Only $A$ sometimes lights an indicator, with
probability $e$. The responder minimizes the row payoff and chooses a column for each
signal, true meaning left. Thus $A$ strictly dominates $C$ in the stage matrix when
$d>0$, but the two actions have different public observability.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 2.2.1, p. 37, defines a safety
strategy. The contingent reply and action-dependent indicator are defined here. -/
def payoff (d e a b c : ℝ) (quiet lit : Bool) :=
  (if quiet then (1 - e) * a + (1 - d) * c else b - d * c) + (if lit then e * a else 0)

/-- **The optimal support switches to a stagewise dominated action.** Take $0<d,e<1$.
Write $D=e(1+d)-2d$, $U=(1-e)/(2-e)$ and $W=(1-d)/2$. The security value is $U$ for
$D≤0$ and $W$ otherwise. A probability triple attains it exactly when the two quiet
reply payoffs agree and it omits $C$ if $D<0$ or omits $A$ if $D>0$. Thus the low
region uses $(1/(2-e),U,0)$, the high region uses $(0,1/2,1/2)$, and at equality both
and all their mixtures work. Dominance here refers to the stage payoffs before
observation, not to dominance against full signal-contingent strategies.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 2.2.1, p. 37, describes maximin
play. The observation threshold and the optimal action restrictions are proved here. -/
theorem observed (d e : ℝ) (loss : d ∈ Set.Ioo 0 1) (rate : e ∈ Set.Ioo 0 1) :
    let D := e * (1 + d) - 2 * d; let U := (1 - e) / (2 - e); let W := (1 - d) / 2
    let V := if D≤0 then U else W
    let G := fun a b c => let f := payoff d e a b c
      min (min (f false false) (f false true)) (min (f true false) (f true true))
    (∀ a b c : ℝ, 0≤a → 0≤b → 0≤c → a + b + c=1 → G a b c ≤ V ∧
      (G a b c=V ↔ (1 - e) * a + (1 - d) * c=b - d * c ∧ (D<0 → c=0) ∧ (0<D → a=0))) ∧
      (D≤0 → G (1 / (2 - e)) U 0=V) ∧ (0≤D → G 0 (1 / 2) (1 / 2)=V) := by
  intro D U W V G
  have den : 0<2 - e := by linarith [rate.2]
  have ue : (2 - e) * U=1 - e := by dsimp [U]; field_simp
  have form a b c (nn : 0≤a) : G a b c=min ((1 - e) * a + (1 - d) * c) (b - d * c) := by
    dsimp [G, payoff]; have h := mul_nonneg rate.1.le nn; grind
  have avg (L R v x y p : ℝ) (xp : 0<x) (yp : 0<y) (nn : 0≤p)
      (sum : x * L + y * R + p=(x + y) * v) : min L R ≤ v ∧ (min L R=v ↔ L=R ∧ p=0) := by
    let m := min L R; have l : m≤L := min_le_left ..; have r : m≤R := min_le_right ..
    have lp := mul_nonneg xp.le (sub_nonneg.mpr l); have rp := mul_nonneg yp.le (sub_nonneg.mpr r)
    have vm : (x + y) * (v - m)=x * (L - m) + y * (R - m) + p := by linarith only [sum]
    have xy := add_pos xp yp
    have bound : 0 ≤ (x + y) * (v - m) := vm.symm ▸ add_nonneg (add_nonneg lp rp) nn
    refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right bound xy), ?_, ?_⟩
    · intro eq; change m=v at eq; rw [← eq, sub_self, mul_zero] at vm
      have left : x * (L - m)=0 := by linarith only [vm, nn, lp, rp]
      have right : y * (R - m)=0 := by linarith only [vm, nn, lp, rp]
      have a := sub_eq_zero.mp ((mul_eq_zero.mp left).resolve_left xp.ne')
      have b := sub_eq_zero.mp ((mul_eq_zero.mp right).resolve_left yp.ne')
      exact ⟨a.trans b.symm, by linarith only [vm, left, right]⟩
    · rintro ⟨rfl, rfl⟩; rw [min_self]; apply mul_left_cancel₀ xy.ne'; linarith only [sum]
  refine ⟨?_, ?_, ?_⟩
  · intro a b c an _ cn mass; rw [form _ _ _ an]; dsimp only [V]
    by_cases low : D≤0
    · rw [ite_eq_left low]
      have h := avg ((1 - e) * a + (1 - d) * c) (b - d * c) U 1 (1 - e) (-D * c)
        zero_lt_one (sub_pos.mpr rate.2) (mul_nonneg (neg_nonneg.mpr low) cn) (by
          dsimp [D]; linear_combination (1 - e) * mass - ue)
      rw [h.2]; refine ⟨h.1, ?_, ?_⟩
      · rintro ⟨eq, z⟩; refine ⟨eq, fun neg => ?_, fun pos => (pos.not_ge low).elim⟩
        exact (mul_eq_zero.mp z).resolve_left (neg_ne_zero.mpr neg.ne)
      · rintro ⟨eq, kill, _⟩; refine ⟨eq, ?_⟩; rcases lt_or_eq_of_le low with lt|z
        · rw [kill lt, mul_zero]
        · rw [z, neg_zero, zero_mul]
    · rw [ite_eq_right low]; have dp := lt_of_not_ge low
      have h := avg ((1 - e) * a + (1 - d) * c) (b - d * c) W (1 + d) (1 - d) (D * a)
        (by linarith [loss.1]) (sub_pos.mpr loss.2) (mul_nonneg dp.le an) (by
          dsimp [D, W]; linear_combination (1 - d) * mass)
      rw [h.2]; refine ⟨h.1, ?_, ?_⟩
      · rintro ⟨eq, z⟩; exact ⟨eq, fun l => (l.not_gt dp).elim,
          fun _ => (mul_eq_zero.mp z).resolve_left dp.ne'⟩
      · rintro ⟨eq, _, kill⟩; exact ⟨eq, by rw [kill dp, mul_zero]⟩
  · intro le; rw [form _ _ _ (one_div_nonneg.mpr den.le)]; dsimp only [V]; rw [ite_eq_left le]
    have q : (1 - e) * (1 / (2 - e))=U := by dsimp [U]; ring
    simp only [mul_zero, add_zero, sub_zero, q, min_self]
  · intro le; rw [form _ _ _ le_rfl]; dsimp only [V]; split_ifs with h
    · have zero := le_antisymm h le; have eq : U=W := by
        apply mul_left_cancel₀ den.ne'; dsimp [W]; dsimp [D] at zero
        linear_combination ue - zero / 2
      rw [eq]; dsimp [W]; grind
    · dsimp [W]; grind

end MathlibExt.GameTheory.ActionCamouflageSwitch
