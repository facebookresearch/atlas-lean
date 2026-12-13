/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # A fixed aggregate debt can clear or fail depending on its concentration -/

@[expose] public section
namespace MathlibExt.GameTheory.CollateralConcentration

/-- **Solvent, price-taking response to a collateral call.** A borrower initially has
one unit of collateral and debt $d$. At a positive price $p$, selling $x∈[0,1]$ units
repays $px$. The residual debt cannot exceed half the market value of the remaining
collateral, or $2d≤p(1+x)$. Sales are the least needed to comply: if any sale takes
place the constraint binds. There is no default write-off or outside buyer of last resort.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.2.1, p. 198, concerns assets
and creditor claims. The price-taking collateral requirement is defined here. -/
def response (d p x : ℝ) := x ∈ Set.Icc 0 1 ∧ 2 * d ≤ p * (1 + x) ∧ (0<x → 2 * d=p * (1 + x))

/-- **Debt concentration alone can eliminate every solvent clearing.** Two borrowers
have one unit each and total debt $7/2$. Let $d∈[7/4,7/2]$ be the larger debt. Sales
$x,y$ clear at $p=4-x-y$. At $d≤2$ the only clearing price is four with no sales. At
$2<d≤3$ only the larger borrower sells, and its unique sale is
$(3-\sqrt{25-8d})/2$. In particular it sells all its collateral at $d=3$. At $d>3$
no price and individually feasible sales clear the market. Thus equal liabilities allow
both borrowers to hold everything while concentrating the same total debt on one
balance sheet prevents solvent clearing altogether.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.2.1, p. 198, defines a claims
problem. The solvency boundary under liquidation price impact is proved here. -/
theorem concentration (d : ℝ) (debt : d ∈ Set.Icc (7 / 4) (7 / 2)) :
    let clear := fun a p x y => p=4 - x - y ∧ response a p x ∧ response (7 / 2 - a) p y
    let R := (3 - Real.sqrt (25 - 8 * d)) / 2
    (∀ p x y, clear d p x y ↔ (d≤2 ∧ p=4 ∧ x=0 ∧ y=0) ∨
      (2<d ∧ d≤3 ∧ x=R ∧ y=0 ∧ p=4 - x)) ∧
      clear (7 / 4) 4 0 0 ∧ clear 3 3 1 0 ∧ ¬ ∃ p x y, clear (7 / 2) p x y := by
  intro clear R
  have reduce a (ord : 7 / 4 ≤ a) p x y (c : clear a p x y) :
      y=0 ∧ p=4 - x ∧ (x=0 → a≤2) ∧ (0<x → 2 * a=(4 - x) * (1 + x)) := by
    obtain ⟨price,⟨bx, lx, ex⟩, by', ly, ey⟩ := c
    have pp : 2 ≤ p := by linarith only [price, bx.2, by'.2]
    have cap : p ≤ 4 := by linarith only [price, bx.1, by'.1]
    have zero : y=0 := by
      by_contra ne; have yp := lt_of_le_of_ne by'.1 (Ne.symm ne)
      have fy := ey yp
      have xp : 0<x := by
        by_contra! le; have eq := le_antisymm le bx.1; rw [eq] at lx
        nlinarith only [fy, lx, ord, mul_pos (show 0<p by linarith) yp]
      have fx := ex xp
      nlinarith only [fy, fx, mul_nonneg (sub_nonneg.mpr pp) (sub_nonneg.mpr cap),
        congrArg (p*·) price]
    subst y; simp only [sub_zero] at price; subst p
    exact ⟨rfl, rfl, fun e => by rw [e] at lx; linarith only [lx], ex⟩
  have root (lo : 2<d) (hi : d≤3) : R ∈ Set.Ioc 0 1 ∧ 2 * d=(4 - R) * (1 + R) := by
    let S := Real.sqrt (25 - 8 * d); have sp : 0 ≤ S := Real.sqrt_nonneg _
    have sq : S ^ 2=25 - 8 * d := Real.sq_sqrt (by linarith only [hi])
    have lower : 1 ≤ S := by nlinarith only [sq, hi, sp, sq_nonneg (S - 1)]
    have upper : S<3 := by nlinarith only [sq, lo, sp, sq_nonneg (S - 3)]
    change (3 - S) / 2 ∈ Set.Ioc 0 1 ∧ _; refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    change 2 * d=(4 - (3 - S) / 2) * (1 + (3 - S) / 2); linarith only [sq]
  refine ⟨?_, by norm_num [clear, response], by norm_num [clear, response], ?_⟩
  · intro p x y; constructor
    · intro ok; have bx := ok.2.1.1; obtain ⟨rfl, pr, low, high⟩ := reduce _ debt.1 _ _ _ ok
      by_cases z : x=0
      · left; exact ⟨low z, by rw [pr, z]; ring, z, rfl⟩
      · right; have xp := lt_of_le_of_ne bx.1 (Ne.symm z); have f := high xp
        have lo : 2<d := by nlinarith only [f, mul_pos xp (show 0<3 - x by linarith [bx.2])]
        have hi : d≤3 := by
          nlinarith only [f, mul_nonneg (sub_nonneg.mpr bx.2)
            (show 0≤2 - x by linarith [bx.2])]
        obtain ⟨r, fr⟩ := root lo hi
        have e : (x - R) * (3 - x - R)=0 := by linarith only [f, fr]
        have strict : 0<3 - x - R := by linarith only [bx.2, r.2]
        exact ⟨lo, hi, sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right strict.ne'), rfl, pr⟩
    · rintro (⟨small, rfl, rfl, rfl⟩|⟨lo, hi, rfl, rfl, rfl⟩)
      · norm_num [clear, response]; grind
      · obtain ⟨r, fr⟩ := root lo hi
        refine ⟨by ring,⟨⟨r.1.le, r.2⟩, fr.le, fun _ => fr⟩, ?_, ?_, ?_⟩
        · norm_num
        · linarith only [lo, r.2]
        · intro absurd; exact (lt_irrefl _ absurd).elim
  · rintro ⟨p, x, y, ok⟩; obtain ⟨_, _, low, high⟩ := reduce _ (by norm_num) _ _ _ ok
    have bx := ok.2.1.1; by_cases z : x=0
    · norm_num at low; exact low z
    · have e := high (lt_of_le_of_ne bx.1 (Ne.symm z))
      nlinarith only [e, mul_nonneg (sub_nonneg.mpr bx.2) (show 0≤2 - x by linarith [bx.2])]

end MathlibExt.GameTheory.CollateralConcentration
