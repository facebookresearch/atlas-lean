/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Choosing two allowable policies for a biased delegate -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.TwoPolicyDelegationSpacing

/-- **Principal's mean squared loss under a two-policy delegation menu.**
The state is uniform on the unit interval. The principal wants the state itself;
the delegate wants the state plus a known nonnegative bias $b$. Given ordered
policies $l,h$ in the unit interval the delegate chooses whichever is closer to
its ideal. The lower policy is used below $t=\max(0,(l+h)/2-b)$. Integrating
squared errors on the two pieces gives this loss; a tie at a single state is immaterial.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares feasible
choices. The uniform state, bias and two allowed policies are specified here. -/
def loss (b l h : ℝ) :=
  let t := max 0 ((l + h) / 2 - b)
  (l ^ 3 - (l - t) ^ 3 + (1 - h) ^ 3 - (t - h) ^ 3) / 3

/-- **Bias reduces optimal menu spacing quadratically before delegation ceases to help.**
Over all ordered pairs $0≤l≤h≤1$, if $0≤b<1/2$ the unique best menu is centered
at one half and has spacing $1/2-2b^2$. Its improvement over the best constant
policy is $(1/4-b^2)^2$. At bias one half or greater no improvement is possible:
the complete set of optimal menus has upper policy one half and lower policy
anywhere from zero through one half. A second written option is then either
identical to the first or unused except possibly at a single boundary state.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns payoff
comparisons. The optimal two-point menu and the bias transition are derived here. -/
theorem menus (b : ℝ) (bias : 0 ≤ b) :
    let K := max 0 (1 / 4 - b ^ 2); let L := 1 / 2 - K; let H := 1 / 2 + K
    let V := 1 / 12 - K ^ 2
    let legal := fun l h : ℝ => 0≤l ∧ l≤h ∧ h≤1
    legal L H ∧ loss b L H=V ∧ ∀ l h, legal l h → V≤loss b l h ∧
      (loss b l h=V ↔ (b<1 / 2 ∧ l=L ∧ h=H) ∨ (1 / 2≤b ∧ h=1 / 2)) := by
  intro K L H V legal
  have kn : 0≤K := le_max_left ..
  have cap : K≤1 / 4 := max_le (by norm_num) (by nlinarith only [sq_nonneg b])
  have may : legal L H :=
    ⟨by dsimp [L]; linarith, by dsimp [L, H]; linarith, by dsimp [H]; linarith⟩
  have active l h (a : 0≤(l + h) / 2 - b) : loss b l h=1 / 12 - (1 / 4 - b ^ 2) ^ 2+
      (1 - (h - l)) * ((l + h) / 2 - 1 / 2) ^ 2 + ((h - l) / 2 - (1 / 4 - b ^ 2)) ^ 2 := by
    dsimp [loss]; rw [max_eq_right a]; ring
  have off l h (a : (l + h) / 2 - b≤0) : loss b l h=1 / 12 + (h - 1 / 2) ^ 2 := by
    dsimp [loss]; rw [max_eq_left a]; ring
  have cen : (L + H) / 2=1 / 2 := by dsimp [L, H]; ring
  have wid : (H - L) / 2=K := by dsimp [L, H]; ring
  by_cases small : b<1 / 2
  · have kp : 0<1 / 4 - b ^ 2 := by
      nlinarith only [mul_pos (sub_pos.mpr small) (show 0<1 / 2 + b by linarith)]
    have ke : K=1 / 4 - b ^ 2 := max_eq_right kp.le
    have reached : loss b L H=V := by
      rw [active _ _ (by linarith only [cen, small]), cen, wid,← ke]; dsimp [V]; ring
    refine ⟨may, reached, ?_⟩; intro l h ⟨nl, ord, hh⟩
    by_cases no : (l + h) / 2 - b≤0
    · rw [off _ _ no]; dsimp [V]; have strict := sq_pos_of_pos (ke.trans_gt kp)
      refine ⟨by nlinarith only [strict, sq_nonneg (h - 1 / 2)], ?_, ?_⟩
      · intro e; nlinarith only [e, strict, sq_nonneg (h - 1 / 2)]
      · rintro (⟨_, rfl, rfl⟩|⟨lim, _⟩) <;> linarith
    · have law := active l h (le_of_not_ge no); rw [← ke] at law
      have gap : loss b l h - V=
          (1 - (h - l)) * ((l + h) / 2 - 1 / 2) ^ 2 + ((h - l) / 2 - K) ^ 2 := by
        dsimp [V]; linarith only [law]
      have pos := mul_nonneg (show 0≤1 - (h - l) by linarith) (sq_nonneg ((l + h) / 2 - 1 / 2))
      refine ⟨by nlinarith only [gap, pos, sq_nonneg ((h - l) / 2 - K)], ?_, ?_⟩
      · intro eq; have eqw : (h - l) / 2=K := by nlinarith only [eq, gap, pos]
        have width : 0<1 - (h - l) := by linarith only [eqw, cap]
        have eqc : (l + h) / 2=1 / 2 := by
          by_contra ne
          nlinarith only [mul_pos width (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)), gap, eq,
            sq_nonneg ((h - l) / 2 - K)]
        exact Or.inl ⟨small, by dsimp [L]; linarith only [eqw, eqc],
          by dsimp [H]; linarith only [eqw, eqc]⟩
      · rintro (⟨_, rfl, rfl⟩|⟨lim, _⟩)
        · exact reached
        · exact False.elim (small.not_ge lim)
  · have ge := not_lt.mp small
    have neg : 1 / 4 - b ^ 2≤0 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr ge) (show 0≤b + 1 / 2 by linarith)]
    have ke : K=0 := max_eq_left neg; have vv : V=1 / 12 := by dsimp [V]; rw [ke]; ring
    have high : H=1 / 2 := by dsimp [H]; rw [ke]; ring
    refine ⟨may, by rw [off _ _ (by linarith only [cen, ge]), high, vv]; ring, ?_⟩
    intro l h ⟨nl, ord, hh⟩; by_cases no : (l + h) / 2 - b≤0
    · rw [off _ _ no, vv]; refine ⟨by nlinarith only [sq_nonneg (h - 1 / 2)], ?_, ?_⟩
      · intro e; exact Or.inr ⟨ge, by nlinarith only [e]⟩
      · rintro (⟨bad, _, _⟩|⟨_, rfl⟩)
        · exact False.elim (small bad)
        · ring
    · have law := active l h (le_of_not_ge no); have p := mul_nonneg
        (show 0≤1 - (h - l) by linarith) (sq_nonneg ((l + h) / 2 - 1 / 2))
      have d0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ord) neg
      have strict : V<loss b l h := by
        by_cases eq : l=h
        · subst h; have id : loss b l l=1 / 12 + (l - 1 / 2) ^ 2 := by dsimp [loss]; ring
          rw [id, vv]; have nz : l - 1 / 2≠0 := by intro e; apply no; linarith
          nlinarith only [sq_pos_of_ne_zero nz]
        · have diff := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm eq))
          rw [vv]; nlinarith only [law, p, d0, diff]
      refine ⟨strict.le, fun eq => False.elim (strict.ne' eq), ?_⟩
      rintro (⟨bad, _, _⟩|⟨_, eq⟩)
      · exact False.elim (small bad)
      · exfalso; apply no; linarith

end MathlibExt.GameTheory.TwoPolicyDelegationSpacing
