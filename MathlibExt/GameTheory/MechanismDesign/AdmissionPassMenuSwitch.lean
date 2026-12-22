/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Coexisting day-ticket and pass menus -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.AdmissionPassMenuSwitch

/-- **Receipts when a pass competes with day admissions.** Three cohorts plan one,
two and three visits respectively. At total charge $z$ the masses purchasing are
$4(4-z)_+$, $(6-z)_+$ and $(2c-z)_+$, where the positive part is zero below zero.
A customer buys every planned visit or none, paying the smaller of the pass fee
$f$ and the number of visits times the day price $p$. Marginal service cost is zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns unilateral
choices. The three cohort demands and pass alternative are specified here. -/
def receipts (c p f : ℝ) :=
  let gain := fun m z : ℝ => z * max 0 (2 * m - z)
  4 * gain 2 (min p f) + gain 3 (min (2 * p) f) + gain c (min (3 * p) f)

/-- **Day and pass prices jump together at a market with two separated optimal menus.**
For nonnegative day and pass prices and $15/4≤c≤17/4$, maximal receipts equal
$25+c^2-\min((c-3)^2/2,1/2)$. Below four the unique day price is two and the pass
costs $(3+c)/2$. Above four the day price falls to $7/4$ and the pass costs $c$.
At four both menus and no others maximize receipts. The comparison includes menus
that exhaust demand in any cohort and those for which nobody prefers the pass.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, supplies the
payoff-comparison context. The switch between the two distinct menus is derived here. -/
theorem menus (c p f : ℝ) (demand : c ∈ Set.Icc (15 / 4) (17 / 4)) (np : 0 ≤ p) (nf : 0 ≤ f) :
    let M := 25 + c ^ 2 - min ((c - 3) ^ 2 / 2) (1 / 2)
    receipts c p f≤M ∧ (receipts c p f=M ↔
      (c≤4 ∧ p=2 ∧ f=(3 + c) / 2) ∨ (4≤c ∧ p=7 / 4 ∧ f=c)) := by
  intro M; let x := min p f; let y := min (2 * p) f; let z := min (3 * p) f
  let gap := fun m t : ℝ => m ^ 2 - t * max 0 (2 * m - t)
  let L := (c - 3) ^ 2 / 2; let k := min L (1 / 2); let E := 4 * gap 2 x + gap 3 y + gap c z
  have bound : k≤1 / 2 := min_le_right ..; have kl : k≤L := min_le_left ..
  have lower := demand.1; have upper := demand.2
  have ed : 25 + c ^ 2 - receipts c p f=E := by dsimp [receipts, E, gap, x, y, z]; ring
  have quad m t (hi : t≤2 * m) : gap m t=(t - m) ^ 2 := by
    dsimp [gap]; rw [max_eq_right (sub_nonneg.mpr hi)]; ring
  have cost m t (hi : 2 * m≤t) : gap m t=m ^ 2 := by
    dsimp [gap]; rw [max_eq_left (sub_nonpos.mpr hi)]; ring
  have non m t : 0≤gap m t := by
    rcases le_total t (2 * m) with l|h
    · rw [quad _ _ l]; positivity
    · rw [cost _ _ h]; positivity
  have side : L≤1 / 2 ↔ c≤4 := by
    dsimp [L]; constructor
    · intro h; by_contra b
      nlinarith only [h, mul_pos (show 0<c - 4 by linarith)
        (show 0<c - 2 by linarith)]
    · intro h; nlinarith only [mul_nonpos_of_nonpos_of_nonneg (show c - 4≤0 by linarith)
        (show 0≤c - 2 by linarith)]
  have other : 1 / 2≤L ↔ 4≤c := by
    dsimp [L]; constructor
    · intro h; by_contra b
      nlinarith only [h, mul_neg_of_neg_of_pos (show c - 4<0 by linarith)
        (show 0<c - 2 by linarith)]
    · intro h; nlinarith only [mul_nonneg (show 0≤c - 4 by linarith) (show 0≤c - 2 by linarith)]
  have solve (h : E≤k) : (c≤4 ∧ p=2 ∧ f=(3 + c) / 2) ∨ (4≤c ∧ p=7 / 4 ∧ f=c) := by
    have nx := non 2 x; have ny := non 3 y; have nz := non c z
    dsimp only [E] at h
    have hx : x≤2 * 2 := by by_contra no; rw [cost _ _ (le_of_not_ge no)] at h; linarith
    have hy : y≤2 * 3 := by by_contra no; rw [cost _ _ (le_of_not_ge no)] at h; linarith
    have hz : z≤2 * c := by
      by_contra no; rw [cost _ _ (le_of_not_ge no)] at h
      nlinarith only [nx, ny, h, bound, lower, sq_nonneg (c - 3)]
    rw [quad _ _ hx, quad _ _ hy, quad _ _ hz] at h
    rcases le_total f (2 * p) with early|late
    · have yy : y=f := min_eq_right early
      have zz : z=f := min_eq_right (by linarith only [early, nf])
      rw [yy, zz] at h; dsimp [L] at kl
      have eq : (x - 2) ^ 2=0 ∧ (2 * f - 3 - c) ^ 2=0 := by
        constructor <;> nlinarith only [h, kl, sq_nonneg (x - 2), sq_nonneg (2 * f - 3 - c)]
      have fx : x=2 := by nlinarith only [eq.1, sq_nonneg (x - 2)]
      have price : f=(3 + c) / 2 := by nlinarith only [eq.2, sq_nonneg (2 * f - 3 - c)]
      have xp : p=2 := by
        rcases le_total p f with a|a
        · rwa [show x=p from min_eq_left a] at fx
        · rw [show x=f from min_eq_right a] at fx; linarith only [fx, price, lower]
      refine Or.inl ⟨side.1 ?_, xp, price⟩
      dsimp [L]; nlinarith only [h, bound, price, sq_nonneg (x - 2)]
    · have xx : x=p := min_eq_left (by linarith only [late, np])
      have yy : y=2 * p := min_eq_left late
      rw [xx, yy] at h
      have fact : (4 * p - 7) ^ 2=0 ∧ (z - c) ^ 2=0 := by
        constructor <;> nlinarith only [h, bound, sq_nonneg (4 * p - 7), sq_nonneg (z - c)]
      have pp : p=7 / 4 := by nlinarith only [fact.1]
      have zz : z=c := by nlinarith only [fact.2]
      have ff : f=c := by
        rcases le_total f (3 * p) with a|a
        · rwa [show z=f from min_eq_right a] at zz
        · rw [show z=3 * p from min_eq_left a] at zz; linarith only [zz, pp, upper]
      refine Or.inr ⟨other.1 ?_, pp, ff⟩; nlinarith only [h, kl, pp, sq_nonneg (z - c)]
  have hit : (c≤4 ∧ p=2 ∧ f=(3 + c) / 2) ∨ (4≤c ∧ p=7 / 4 ∧ f=c) → receipts c p f=M := by
    rintro (⟨l, rfl, rfl⟩|⟨u, rfl, ef⟩)
    · dsimp [M, receipts]; rw [min_eq_left (side.2 l)]
      rw [min_eq_left (show (2 : ℝ)≤(3 + c) / 2 by linarith),
        min_eq_right (show (3 + c) / 2≤2 * 2 by linarith),
        min_eq_right (show (3 + c) / 2≤3 * 2 by linarith)]
      repeat rw [max_eq_right (by linarith only [lower, upper])]
      ring
    · rw [ef]; dsimp [M, receipts]; rw [min_eq_right (other.2 u)]
      rw [min_eq_left (show (7 / 4 : ℝ)≤c by linarith),
        min_eq_left (show 2 * (7 / 4 : ℝ)≤c by linarith),
        min_eq_right (show c≤3 * (7 / 4 : ℝ) by linarith)]
      repeat rw [max_eq_right (by linarith only [lower, upper])]
      ring
  have link : receipts c p f=M ↔ E=k := by
    dsimp [M, k, L]; constructor <;> intro h <;> linarith only [ed, h]
  refine ⟨?_, fun h => solve (link.1 h).le, hit⟩
  by_contra bad; have er : E<k := by
    change ¬receipts c p f≤25 + c ^ 2 - k at bad; linarith only [ed, bad]
  exact er.ne (link.1 (hit (solve er.le)))

end MathlibExt.GameTheory.AdmissionPassMenuSwitch
