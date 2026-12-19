/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Choosing an imbalance-pooling partner after optimizing physical corrections -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PooledImbalancePartner

/-- **Settlement bill of a pair of accounts.** Two accounts with signed deviations
$x,y$ can make arbitrary real corrections $z,w$. Their respective correction costs
are half the squares. Only the absolute residual *sum* pays the common imbalance
rate $t$. Separate settlement would charge on each residual's absolute value.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares alternative
choices. The corrections and joint imbalance contract are specified here. -/
def bill (t x y z w : ℝ) := (z ^ 2 + w ^ 2) / 2 + t*|x + y - z - w|

/-- **A large aligned account displaces a perfectly offsetting partner at high rates.**
One account has deviation one. Its potential partners have deviations minus one
and $h≥4$. Compare the *savings* from pairing relative to separate optimized
settlement for the two participants. At every positive price below $1+\sqrt2$,
the opposite partner saves more. Above that price the aligned one saves more;
at equality they tie. The crossover is independent of $h$. This uses optimal
corrections before settlement on both sides of the comparison, including the
option to move a large correction into a smaller account under pooled billing.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, supplies the feasible
choice comparison. The cost functions and partner switch are derived here. -/
theorem partners (h : ℝ) (large : 4 ≤ h) : let T : ℝ := 1 + Real.sqrt 2
    let single := fun t x z : ℝ => z ^ 2 / 2 + t*|x - z|
    let U := fun t x : ℝ => if x≤t then x ^ 2 / 2 else t * x - t ^ 2 / 2
    ∀ t>0, (∀ x≥0, IsLeast (Set.range (single t x)) (U t x)) ∧
      IsLeast (Set.range (single t (-1))) (U t 1) ∧
      (∀ x y : ℝ, 0≤x + y → IsLeast {c | ∃ z w, bill t x y z w=c} (2 * U t ((x + y) / 2))) ∧
      (let O := 2 * U t 1; let A := U t 1 + U t h - 2 * U t ((1 + h) / 2)
       (A<O ↔ t<T) ∧ (A=O ↔ t=T) ∧ (O<A ↔ T<t)) := by
  intro T single U t tp
  have solo x (xn : 0≤x) : IsLeast (Set.range (single t x)) (U t x) := by
    by_cases low : x≤t
    · have eq : U t x=x ^ 2 / 2 := by simp [U, low]
      rw [eq]; refine ⟨⟨x, by simp [single]⟩, ?_⟩; rintro _ ⟨z, rfl⟩; dsimp [single]
      rcases le_total z x with l|r
      · rw [abs_of_nonneg (sub_nonneg.mpr l)]
        nlinarith only [sq_nonneg (x - z), mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr l)]
      · rw [abs_of_nonpos (sub_nonpos.mpr r)]; nlinarith only [sq_nonneg (z - x),
          mul_nonneg (add_nonneg xn tp.le) (sub_nonneg.mpr r)]
    · have l := le_of_not_ge low
      have eq : U t x=t * x - t ^ 2 / 2 := by simp [U, low]
      rw [eq]; refine ⟨⟨t, by dsimp [single]; rw [abs_of_nonneg (sub_nonneg.mpr l)]; ring⟩, ?_⟩
      rintro _ ⟨z, rfl⟩; dsimp [single]
      nlinarith only [mul_le_mul_of_nonneg_left (le_abs_self (x - z)) tp.le, sq_nonneg (z - t)]
  have flip z : single t (-1) (-z)=single t 1 z := by
    dsimp [single]; rw [show -1- -z= -(1 - z) by ring, abs_neg]; ring
  have pair x y z w : bill t x y z w=
      2 * single t ((x + y) / 2) ((z + w) / 2) + (z - w) ^ 2 / 4 := by
    dsimp [bill, single]
    rw [show (x + y) / 2 - (z + w) / 2=(x + y - z - w) / 2 by ring, abs_div]
    norm_num; ring
  refine ⟨solo, ?_, ?_, ?_⟩
  · obtain ⟨⟨z, e⟩, all⟩ := solo 1 (by norm_num)
    refine ⟨⟨-z, (flip z).trans e⟩, ?_⟩; rintro _ ⟨v, rfl⟩
    simpa only [← flip (-v), neg_neg] using all ⟨-v, rfl⟩
  · intro x y pos; obtain ⟨⟨z, e⟩, best⟩ := solo ((x + y) / 2) (by linarith)
    refine ⟨⟨z, z, ?_⟩, ?_⟩
    · rw [pair, show (z + z) / 2=z by ring, e]; ring
    · rintro _ ⟨z, w, rfl⟩; have key := best ⟨(z + w) / 2, rfl⟩; rw [pair]
      nlinarith only [key, sq_nonneg (z - w)]
  · intro O A
    have root := Real.sq_sqrt (by norm_num : (0 : ℝ)≤2); have nn := Real.sqrt_nonneg (2 : ℝ)
    have lowT : 1<T := by dsimp [T]; nlinarith
    have highT : T<5 / 2 := by dsimp [T]; nlinarith
    let m := (1 + h) / 2; have mh : m≤h := by dsimp [m]; linarith
    have ml : 5 / 2≤m := by dsimp [m]; linarith
    have dif : A - O=U t h - U t 1 - 2 * U t m := by dsimp [A, O, m]; ring
    rcases le_total t 1 with early|after
    · have sub z (k : t≤z) : U t z=t * z - t ^ 2 / 2 := by dsimp [U]; split_ifs <;> nlinarith
      rw [sub h (by linarith), sub 1 early, sub m (by linarith)] at dif
      have neg : A<O := by
        dsimp [m] at dif; nlinarith only [dif, mul_pos tp (show 0<2 - t by linarith)]
      grind
    · have one : U t 1=1 / 2 := by simp [U, after]
      rw [one] at dif; by_cases mid : t≤m
      · have lin z (hz : t≤z) : U t z=t * z - t ^ 2 / 2 := by
          dsimp [U]; split_ifs with h <;> first | rw [le_antisymm h hz]; ring | rfl
        rw [lin h (mid.trans mh), lin m mid] at dif; dsimp [m] at dif
        have fac : 2 * (A - O)=(t - T) * (t - 1 + Real.sqrt 2) := by
          dsimp [T]; nlinarith only [dif, root]
        have f : 0<t - 1 + Real.sqrt 2 := by dsimp [T] at lowT; linarith
        rcases lt_trichotomy t T with l|e|r
        · have neg := mul_neg_of_neg_of_pos (sub_neg.mpr l) f; grind
        · rw [e, sub_self, zero_mul] at fac; grind
        · have pos := mul_pos (sub_pos.mpr r) f; grind
      · have hi := le_of_not_ge mid
        have med : U t m=m ^ 2 / 2 := by simp [U, hi]
        rw [med] at dif
        have mlow : (3 / 2 : ℝ)≤m - 1 := by linarith
        have f : 1<m ^ 2 / 2 - m + 1 / 2 := by
          nlinarith only [mul_self_le_mul_self (by norm_num : (0 : ℝ)≤3 / 2) mlow]
        have pos : O<A := by
          dsimp [U] at dif; split_ifs at dif with ht
          · dsimp [m] at dif
            have hl : (3 : ℝ)≤h - 1 := by linarith
            nlinarith only [dif, mul_self_le_mul_self (by norm_num : (0 : ℝ)≤3) hl]
          · have profit := mul_nonneg (sub_nonneg.mpr hi) (show 0≤2 * h - t - m by linarith)
            dsimp [m] at f profit dif; nlinarith only [f, profit, dif]
        grind

end MathlibExt.GameTheory.PooledImbalancePartner
