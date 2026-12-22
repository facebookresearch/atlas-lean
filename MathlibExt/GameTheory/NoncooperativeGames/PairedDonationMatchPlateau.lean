/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # A sponsor's match on the smaller of two gifts -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PairedDonationMatchPlateau

/-- **Donor utility with a two-sided matching grant.** A donor values each unit of
provision at $v>0$ and chooses a nonnegative gift $x$ at quadratic cost $x²/2$.
The other gift is $y$. The sponsor adds $m$ units per unit of the smaller gift,
so unmatched giving still benefits the common project but earns no extra match.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares unilateral
choices. The sponsor rule and gift costs are specified here. -/
def utility (v m x y : ℝ) := v * (x + y + m * min x y) - x ^ 2 / 2

/-- **The larger donor's valuation limits the private gift floor a sponsor can guarantee.**
Let $0<a<b$ be the two donors' marginal valuations and $m≥0$ the match rate.
Write $U=a(1+m)$. One equilibrium gives $(\min(U,b),b)$; all other equilibria
are equal gifts between $b$ and $U$. Thus the guaranteed total private gift is
$b+\min(U,b)$, which stops growing even as the sponsor raises the rate. For a
requested floor $t>a$ on both gifts every equilibrium meets it exactly when
$t≤b$ and $m≥t/a-1$. At that least rate the sole equilibrium is $(t,b)$ and the
sponsor pays $t(t/a-1)$, including the case $t=b$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, supplies the
unilateral comparison. The equilibrium range and guaranteed floor are derived here. -/
theorem provision (a b m : ℝ) (pa : 0 < a) (ab : a < b) (mn : 0 ≤ m) :
    let U := a * (1 + m)
    let eq := fun h x y => 0≤x ∧ 0≤y ∧ (∀ z≥0, utility a h z y≤utility a h x y) ∧
      ∀ z≥0, utility b h z x≤utility b h y x
    (∀ x y, eq m x y ↔ (x=min U b ∧ y=b) ∨ (b≤x ∧ x≤U ∧ y=x)) ∧
      IsLeast {z | ∃ x y, eq m x y ∧ z=x + y} (min U b + b) ∧
      ∀ t, a<t → ((∀ x y, eq m x y → t≤x ∧ t≤y) ↔ t≤b ∧ t / a - 1≤m) ∧
        (t≤b → let h := t / a - 1
          (∀ x y, eq h x y ↔ x=t ∧ y=b) ∧ h * min t b=t * (t / a - 1)) := by
  intro U eq; have pb := pa.trans ab
  have response v h y (vp : 0<v) (hp : 0≤h) x :
      (0≤x ∧ ∀ z≥0, utility v h z y≤utility v h x y) ↔ x=max v (min y (v * (1 + h))) := by
    let T := v * (1 + h); let B := max v (min y T)
    have more : v≤T := by dsimp [T]; nlinarith only [mul_nonneg vp.le hp]
    have bn : 0≤B := vp.le.trans (le_max_left ..)
    have diff z : utility v h B y - utility v h z y≥(z - B) ^ 2 / 2 := by
      have subg : v * h * (min z y - min B y)≤(B - v) * (z - B) := by
        rcases le_total y v with low|mid
        · have r : B=v := max_eq_left ((min_le_left y T).trans low)
          rw [r, min_eq_right low]; nlinarith only [mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg vp.le hp) (sub_nonpos.mpr (min_le_right z y))]
        · rcases le_total T y with high|tall
          · have r : B=T := by dsimp only [B]; rw [min_eq_right high, max_eq_right more]
            rw [r, min_eq_left high]; dsimp [T]; nlinarith only [mul_le_mul_of_nonneg_left
              (min_le_left z y) (mul_nonneg vp.le hp)]
          · have r : B=y := by dsimp only [B]; rw [min_eq_left tall, max_eq_right mid]
            rw [r, min_self]; rcases le_total z y with l|u
            · rw [min_eq_left l]; dsimp [T] at tall
              nlinarith only [mul_nonneg (show 0≤v * (1 + h) - y by linarith only [tall])
                (sub_nonneg.mpr l)]
            · rw [min_eq_right u]
              nlinarith only [mul_nonneg (sub_nonneg.mpr mid) (sub_nonneg.mpr u)]
      dsimp [utility]; nlinarith only [subg]
    constructor
    · rintro ⟨_, win⟩; by_contra ne
      nlinarith only [diff x, win B bn, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
    · intro same; change x=B at same; subst x
      exact ⟨bn, fun z _ => by nlinarith only [diff z, sq_nonneg (z - B)]⟩
  have rules h (hp : 0≤h) x y : eq h x y ↔ (x=min (a * (1 + h)) b ∧ y=b) ∨
      (b≤x ∧ x≤a * (1 + h) ∧ y=x) := by
    let A := a * (1 + h); let B := b * (1 + h)
    have aa : a≤A := by dsimp [A]; nlinarith only [mul_nonneg pa.le hp]
    have big : A≤B := mul_le_mul_of_nonneg_right ab.le (by linarith)
    have br := response a h y pa hp x; have cr := response b h x pb hp y
    have joint : eq h x y ↔ x=max a (min y A) ∧ y=max b (min x B) := by
      constructor
      · rintro ⟨xn, yn, r, s⟩; exact ⟨br.1 ⟨xn, r⟩, cr.1 ⟨yn, s⟩⟩
      · rintro ⟨r, s⟩; exact ⟨(br.2 r).1, (cr.2 s).1, (br.2 r).2, (cr.2 s).2⟩
    rw [joint]; change _ ↔ (x=min A b ∧ y=b) ∨ (b≤x ∧ x≤A ∧ y=x)
    constructor
    · rintro ⟨r, s⟩; have by' : b≤y := s ▸ le_max_left ..
      have xa : x≤A := r ▸ max_le aa (min_le_right ..)
      rw [max_eq_right (le_min (ab.le.trans by') aa)] at r
      rw [min_eq_left (xa.trans big)] at s
      rcases le_total x b with small|large
      · left; rw [max_eq_left small] at s; exact ⟨by rwa [s, min_comm] at r, s⟩
      · right; exact ⟨large, xa, s.trans (max_eq_right large)⟩
    · rintro (⟨r, s⟩|⟨lo, hi, s⟩)
      · rw [r, s, min_comm b A, max_eq_right (le_min aa ab.le),
          min_eq_left ((min_le_left ..).trans big),
          max_eq_left (min_le_right ..)]; exact ⟨rfl, rfl⟩
      · rw [s, min_eq_left hi, max_eq_right (ab.le.trans lo),
          min_eq_left (hi.trans big), max_eq_right lo]
        exact ⟨rfl, rfl⟩
  have pair := (rules m mn (min U b) b).2 (Or.inl ⟨rfl, rfl⟩)
  refine ⟨rules m mn,⟨⟨min U b, b, pair, rfl⟩, ?_⟩, ?_⟩
  · rintro z ⟨x, y, stable, rfl⟩; rcases (rules m mn _ _).1 stable with ⟨r, s⟩|⟨lo, _, s⟩
    · rw [r, s]
    · linarith only [lo, s, min_le_right U b]
  · intro t at'; constructor
    · have rate : t / a - 1≤m ↔ t≤U := by
        dsimp [U]; rw [sub_le_iff_le_add, div_le_iff₀ pa]
        constructor <;> intro z <;> linarith
      rw [rate]; constructor
      · intro all; exact ⟨(all _ _ pair).2, ((all _ _ pair).1).trans (min_le_left ..)⟩
      · rintro ⟨tb, tu⟩ x y e; rcases (rules m mn _ _).1 e with ⟨r, s⟩|⟨lo, _, s⟩
        · rw [r, s]; exact ⟨le_min tu tb, tb⟩
        · rw [s]; exact ⟨tb.trans lo, tb.trans lo⟩
    · intro tb h; have hn : 0≤h := by dsimp [h]; rw [sub_nonneg, le_div_iff₀ pa]; linarith
      have eqU : a * (1 + h)=t := by dsimp [h]; field_simp; ring
      refine ⟨?_, by rw [min_eq_left tb]; dsimp [h]; ring⟩; intro x y
      rw [rules h hn, eqU, min_eq_left tb]; constructor
      · rintro (p|⟨lo, hi, s⟩)
        · exact p
        · exact ⟨by linarith, by linarith⟩
      · exact Or.inl

end MathlibExt.GameTheory.PairedDonationMatchPlateau
