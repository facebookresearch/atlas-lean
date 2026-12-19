/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Capping the runner-up payment in a second-price sale -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CappedRunnerUpSale

/-- **Cash payoffs with a capped runner-up rebate.** Let $c$ and $t$ be real numbers. Two
bidders value an item at $h$ and $l$. Their real bids are $x,y$ and ties favor the second
bidder. The winner pays the losing bid. The runner-up receives $c$ times its own bid capped
at $t$, that is $c\min(\text{bid},t)$. The definition returns the pair of the first and the
second bidder's payoffs: $(h-y, c\min(y,t))$ if $y<x$, and $(c\min(x,t), l-x)$ otherwise.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 14.2.2, p. 237, describes the
second-price payment. The covered fraction and tie priority are specified here. -/
def cash (c t h l x y : ℝ) := if y<x then (h - y, c * min y t) else (c * min x t, l - x)

private theorem saleCases (c h l : ℝ) (cp : 0 < c) (values : 0 < l ∧ l < h)
    (t : ℝ) (tp : 0 < t) (x y : ℝ) :
    (0≤x ∧ 0≤y ∧ (∀ a≥0, (cash c t h l a y).1≤(cash c t h l x y).1) ∧
        ∀ b≥0, (cash c t h l x b).2≤(cash c t h l x y).2) ↔
      (y<x ∧ t≤y ∧ y≤h - c * t ∧ l - c * t≤x) ∨ (x≤y ∧ t≤x ∧ h - c * t≤y ∧ x≤l - c * t) := by
  constructor
  · rintro ⟨xn, yn, A, B⟩; rcases lt_or_ge y x with high|low
    · have cover : t≤y := by
        by_contra! bad; let z := (y + min x t) / 2
        have yz : y<z := by dsimp [z]; grind
        have zx : z<x := by dsimp [z]; grind
        have zt : z<t := by dsimp [z]; grind
        have up : c * z≤c * y := by
          simpa [cash, zx, high, min_eq_left zt.le, min_eq_left bad.le] using B z (by linarith)
        exact (mul_lt_mul_of_pos_left yz cp).not_ge up
      have lose : c * t≤h - y := by simpa [cash, high, min_eq_right cover] using A y yn
      have take : l - x≤c * t := by simpa [cash, high, min_eq_right cover] using B x xn
      exact Or.inl ⟨high, cover, by linarith, by linarith⟩
    · have win : h - y≤c * min x t := by simpa [cash, low.not_gt] using A (y + 1) (by linarith)
      have cover : t≤x := by
        by_contra! bad; rw [min_eq_left bad.le] at win
        rcases lt_or_eq_of_le low with lt|tie
        · let z := min t y; have zx : x<z := lt_min bad lt
          have zy : ¬y<z := not_lt.mpr (min_le_right t y)
          have step : c * z≤c * x := by
            simpa [cash, low.not_gt, zy, min_eq_left bad.le,
              min_eq_left (show z≤t from min_le_left ..)] using A z (by linarith)
          exact (mul_lt_mul_of_pos_left zx cp).not_ge step
        · subst y; have xp : 0<x := by
            by_contra! h0; have eq : x=0 := by linarith
            rw [eq] at win; linarith only [win, values.1, values.2]
          let z := (x + max 0 ((l - x) / c)) / 2
          have d : (l - x) / c<x := (div_lt_iff₀ cp).2 (by linarith only [win, values.2])
          have zx : z<x := by dsimp [z]; grind
          have zlo : (l - x) / c<z := by dsimp [z]; grind
          have pay : c * z≤l - x := by
            simpa [cash, zx, min_eq_left (zx.trans bad).le] using B z (by dsimp [z]; grind)
          nlinarith only [pay, (div_lt_iff₀ cp).1 zlo]
      rw [min_eq_right cover] at win
      have loss : c * t≤l - x := by
        by_contra! bad; let z := (t + max 0 ((l - x) / c)) / 2
        have below : (l - x) / c<t := (div_lt_iff₀ cp).2 (by linarith only [bad])
        have zt : z<t := by dsimp [z]; grind
        have zlo : (l - x) / c<z := by dsimp [z]; grind
        have pay : c * z≤l - x := by
          simpa [cash, low.not_gt, zt.trans_le cover, min_eq_left zt.le] using
            B z (by dsimp [z]; grind)
        nlinarith only [pay, (div_lt_iff₀ cp).1 zlo]
      exact Or.inr ⟨low, cover, by linarith, by linarith⟩
  · have limited b : c * min b t≤c * t := mul_le_mul_of_nonneg_left (min_le_right ..) cp.le
    rintro (⟨g, v, p, q⟩|⟨g, v, p, q⟩)
    · refine ⟨by linarith, by linarith, ?_, ?_⟩
      · intro z _; dsimp only [cash]; rw [ite_eq_left g, min_eq_right v]
        split_ifs <;> dsimp <;> linarith [limited z]
      · intro z _; dsimp only [cash]; rw [ite_eq_left g, min_eq_right v]
        split_ifs <;> dsimp <;> linarith [limited z]
    · refine ⟨by linarith, by linarith, ?_, ?_⟩
      · intro z _; dsimp only [cash]; rw [ite_eq_right g.not_gt, min_eq_right v]
        split_ifs <;> dsimp <;> linarith [limited z]
      · intro z _; dsimp only [cash]; rw [ite_eq_right g.not_gt, min_eq_right v]
        split_ifs <;> dsimp <;> linarith [limited z]

/-- **The upper cutoff is the only covered-bid ceiling guaranteeing efficient receipts
$(1-c)h/(1+c)$.**
Assume $0<c<1$, $0<l<h$ and $t>0$, with the payoffs `cash`, where the first bidder values
the item at $h$. A pure equilibrium is a pair of nonnegative real bids from which neither
bidder gains by switching to another nonnegative real bid, including bids above $t$.
Some pure equilibrium is won by the stronger bidder exactly when $t≤h/(1+c)$, and some is
won by the weaker bidder exactly when $t≤l/(1+c)$. The net seller receipts are the losing
bid minus $c$ times the smaller of the losing bid and $t$. A pure equilibrium exists and at
every pure equilibrium the stronger bidder wins and the seller nets at least $z$ exactly
when $l/(1+c)<t≤h/(1+c)$ and $z≤(1-c)t$. For $t=h/(1+c)$ this holds with
$z=(1-c)h/(1+c)$, and no other $t>0$ guarantees that amount; for this $t$, at every pure
equilibrium the weaker bidder bids $h/(1+c)$ and the net receipts equal $(1-c)h/(1+c)$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 14.2.2, p. 237, supplies the
auction convention. The cutoffs and the unique ceiling are derived here. -/
theorem design (c h l : ℝ) (ratio : c ∈ Set.Ioo (0 : ℝ) 1) (values : 0 < l ∧ l < h) :
    let E := fun t x y => 0≤x ∧ 0≤y ∧ (∀ a≥0, (cash c t h l a y).1≤(cash c t h l x y).1) ∧
      ∀ b≥0, (cash c t h l x b).2≤(cash c t h l x y).2
    let net := fun t x y : ℝ => min x y - c * min (min x y) t
    let ok := fun t z => (∃ x y, E t x y) ∧ ∀ x y, E t x y → y<x ∧ z≤net t x y
    let H := h / (1 + c); let L := l / (1 + c); let best := (1 - c) * H
    (∀ t>0, ((∃ x y, E t x y ∧ y<x) ↔ t≤H) ∧ ((∃ x y, E t x y ∧ x≤y) ↔ t≤L) ∧
      ∀ z, ok t z ↔ L<t ∧ t≤H ∧ z≤(1 - c) * t) ∧
      ok H best ∧ (∀ t>0, ok t best → t=H) ∧ (∀ x y, E H x y → y=H ∧ net H x y=best) := by
  intro E net ok H L best; have cp := ratio.1; have cu := ratio.2
  have denom : 0<1 + c := by linarith
  have hp : 0<H := div_pos (values.1.trans values.2) denom
  have lh : L<H := (div_lt_div_iff_of_pos_right denom).2 values.2
  have hval : H * (1 + c)=h := div_mul_cancel₀ _ denom.ne'
  have characterize t (tp : 0<t) x y : E t x y ↔
      (y<x ∧ t≤y ∧ y≤h - c * t ∧ l - c * t≤x) ∨ (x≤y ∧ t≤x ∧ h - c * t≤y ∧ x≤l - c * t) :=
    saleCases c h l cp values t tp x y
  have high t (tp : 0<t) (cap : t≤H) : E t (max t (l - c * t) + 1) t := by
    have w := (le_div_iff₀ denom).1 cap
    apply (characterize _ tp ..).2; left; refine ⟨?_, le_rfl, by nlinarith only [w], ?_⟩ <;> grind
  have low t (tp : 0<t) (cap : t≤L) : E t t (max t (h - c * t)) := by
    have w := (le_div_iff₀ denom).1 cap; apply (characterize _ tp ..).2
    right; exact ⟨le_max_left .., le_rfl, le_max_right .., by nlinarith only [w]⟩
  have casesE t (tp : 0<t) : ((∃ x y, E t x y ∧ y<x) ↔ t≤H) ∧
      ((∃ x y, E t x y ∧ x≤y) ↔ t≤L) := by
    constructor
    · constructor
      · rintro ⟨x, y, e, l⟩; have v := (characterize _ tp ..).1 e
        apply (le_div_iff₀ denom).2; rcases v with ⟨_, t1, t2, _⟩|⟨contra, _, _, _⟩
        · nlinarith only [t1, t2]
        · exact False.elim (contra.not_gt l)
      · intro cap; exact ⟨_, _, high t tp cap, by linarith only [le_max_left t (l - c * t)]⟩
    · constructor
      · rintro ⟨x, y, e, l⟩; have v := (characterize _ tp ..).1 e
        apply (le_div_iff₀ denom).2; rcases v with ⟨contra, _, _, _⟩|⟨_, t1, _, t2⟩
        · exact False.elim (l.not_gt contra)
        · nlinarith only [t1, t2]
      · intro cap; exact ⟨_, _, low t tp cap, le_max_left ..⟩
  have implementation t (tp : 0<t) z : ok t z ↔ L<t ∧ t≤H ∧ z≤(1 - c) * t := by
    obtain ⟨one, two⟩ := casesE t tp; constructor
    · rintro ⟨⟨x, y, e⟩, all⟩; have cap := one.mp ⟨x, y, e, (all x y e).1⟩
      have small : L<t := by
        by_contra! bad; obtain ⟨u, v, yes, lt⟩ := two.mpr bad; exact lt.not_gt (all _ _ yes).1
      have v := (all _ _ (high _ tp cap)).2; dsimp [net] at v
      have le : t≤max t (l - c * t) + 1 := by linarith only [le_max_left t (l - c * t)]
      rw [min_eq_right le, min_self] at v; exact ⟨small, cap, by linarith only [v]⟩
    · rintro ⟨small, cap, amt⟩; refine ⟨⟨_, _, high _ tp cap⟩, ?_⟩; intro x y e
      have v := (characterize _ tp ..).1 e; rcases v with ⟨lt, cv, _, _⟩|⟨le, _, _, _⟩
      · refine ⟨lt, ?_⟩; dsimp [net]; rw [min_eq_right lt.le, min_eq_right cv]
        linarith only [amt, cv]
      · exact False.elim (small.not_ge (two.mp ⟨x, y, e, le⟩))
  refine ⟨fun t tp => ⟨(casesE _ tp).1, (casesE _ tp).2, implementation _ tp⟩,
    (implementation H hp best).2 ⟨lh, le_rfl, le_rfl⟩, ?_, ?_⟩
  · intro t tp h; obtain ⟨_, upper, v⟩ := (implementation _ tp _).1 h
    exact le_antisymm upper (le_of_mul_le_mul_left v (sub_pos.mpr cu))
  · intro x y e; have v := (characterize _ hp ..).1 e
    rcases v with ⟨lt, cv, price, _⟩|⟨le, _, _, _⟩
    · have eq : y=H := by nlinarith only [cv, price, hval]
      exact ⟨eq, by dsimp [net, best]; rw [min_eq_right lt.le, eq, min_self]; ring⟩
    · exact False.elim (lh.not_ge ((casesE H hp).2.mp ⟨x, y, e, le⟩))

end MathlibExt.GameTheory.CappedRunnerUpSale
