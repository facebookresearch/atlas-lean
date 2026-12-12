/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Storage shifting against a two-period peak meter -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.DemandChargeStorage

/-- **Peak-meter bill with lossy storage.** Without storage the off-peak and peak loads
are $L<H$. Charging by $x$ in the first period increases its load to $L+x$ and reduces
the other load to $H-ex$, where $0<e≤1$. At nonnegative demand charge $p$ the customer
pays for the larger reading, plus cycling expense $bx^2/2$ with $b>0$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.4.1, p. 85, describes congestion
costs. The two-period peak bill with storage is defined here. -/
def bill (L H e b p x : ℝ) := p * max (L + x) (H - e * x) + b * x ^ 2 / 2

/-- **Meter equalization hides the marginal peak tariff.** Let $D=(H-L)/(1+e)$ be the
charge that equalizes the two loads. With capacity $K>0$ the unique best shift at price
$p≥0$ is $X=\min(K,D,ep/b)$. Below $S=\min(K,D)$ an observed feasible shift $x$
identifies exactly $p=bx/e$. At $x=S$ one recovers only $p≥bS/e$, even if capacity is
not binding and the two readings coincide. Every capacity increase strictly reduces the
optimized bill exactly while $K<\min(D,ep/b)$; once this threshold is reached, further
capacity has no value. All ties at equal meter readings belong to both descriptions of
the bill, but never create multiple optimal shifts.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.4.1, p. 85, concerns costs depending
on aggregate load. The storage response, tariff inverse and capacity threshold are proved here. -/
theorem shift (L H e b : ℝ) (spread : L < H) (eff : e ∈ Set.Ioc 0 1) (cycle : 0 < b) :
    let D := (H - L) / (1 + e); let S := fun K : ℝ => min K D
    let X := fun K p : ℝ => min (S K) (e * p / b)
    (∀ K p : ℝ, 0 < K → 0 ≤ p → X K p ∈ Set.Icc 0 K ∧
      (∀ x ∈ Set.Icc 0 K, bill L H e b p (X K p) ≤ bill L H e b p x ∧
        (bill L H e b p x=bill L H e b p (X K p) ↔ x=X K p)) ∧
      ∀ J : ℝ, K < J → (bill L H e b p (X J p) < bill L H e b p (X K p) ↔ K < min D (e * p / b))) ∧
      (∀ K x p : ℝ, 0 < K → 0 ≤ p → (x=X K p ↔
        (0 ≤ x ∧ x < S K ∧ p=b * x / e) ∨ (x=S K ∧ b * x / e ≤ p))) ∧ D ≥ (H - L) / 2 := by
  intro D S X
  have den : 0 < 1 + e := by linarith [eff.1]
  have dp : 0 < D := div_pos (sub_pos.mpr spread) den
  have balance : D * (1 + e)=H - L := div_mul_cancel₀ _ den.ne'
  have best K p (nk : 0 < K) (np : 0 ≤ p) : X K p ∈ Set.Icc 0 K ∧
      ∀ x ∈ Set.Icc 0 K, bill L H e b p (X K p) ≤ bill L H e b p x ∧
        (bill L H e b p x=bill L H e b p (X K p) ↔ x=X K p) := by
    let y := X K p
    have ny : 0 ≤ y := le_min (le_min nk.le dp.le) (div_nonneg (mul_nonneg eff.1.le np) cycle.le)
    have ys : y ≤ S K := min_le_left ..; have yd := ys.trans (min_le_right K D)
    have yk := ys.trans (min_le_left K D); have yr : y ≤ e * p / b := min_le_right ..
    have low : L + y ≤ H - e * y := by
      nlinarith only [balance, mul_nonneg den.le (sub_nonneg.mpr yd)]
    refine ⟨⟨ny, yk⟩, ?_⟩; intro x valid; by_cases sam : x=y
    · simp [sam, y]
    · have strict : bill L H e b p y < bill L H e b p x := by
        have sq := mul_pos cycle (sq_pos_of_ne_zero (sub_ne_zero.mpr sam))
        dsimp [bill]; rw [max_eq_right low]
        have down := mul_le_mul_of_nonneg_left (le_max_right (L + x) (H - e * x)) np
        have up := mul_le_mul_of_nonneg_left (le_max_left (L + x) (H - e * x)) np
        rcases lt_or_gt_of_ne sam with lt|gt
        · have h := (le_div_iff₀ cycle).1 yr
          nlinarith only [down, sq, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr lt.le)]
        · rcases le_total (e * p / b) (S K) with small|large
          · have v : y=e * p / b := min_eq_right small; have z := (eq_div_iff cycle.ne').1 v
            nlinarith only [down, sq, show (x - y) * (e * p - y * b)=0 by rw [← z]; ring]
          · have v : y=S K := min_eq_left large
            have s : y=D := by dsimp [S] at v; rcases min_cases K D with h | h <;> grind [valid.2]
            have z : L + y=H - e * y := by rw [s]; linarith only [balance]
            rw [← z]; nlinarith only [up, sq, mul_nonneg np (sub_nonneg.mpr gt.le),
              mul_nonneg (mul_nonneg cycle.le ny) (sub_nonneg.mpr gt.le)]
      exact ⟨strict.le, iff_of_false strict.ne' sam⟩
  refine ⟨?_, ?_, ?_⟩
  · intro K p nk np; obtain ⟨feas, opt⟩ := best K p nk np; refine ⟨feas, opt, ?_⟩; intro J inc
    have other := (best J p (nk.trans inc) np).2 (X K p) ⟨feas.1, feas.2.trans inc.le⟩
    by_cases tight : K < min D (e * p / b)
    · have diff : X K p < X J p := by dsimp [X, S]; grind
      exact iff_of_true (lt_of_le_of_ne other.1 (fun z => diff.ne (other.2.1 z.symm))) tight
    · have same : X K p=X J p := by dsimp [X, S]; grind
      rw [same]; simp [tight]
  · intro K x p nk np; have ep := eff.1; have non := div_nonneg (mul_nonneg ep.le np) cycle.le
    have sp : 0 ≤ S K := le_min nk.le dp.le
    have eq : p=b * x / e ↔ x=e * p / b := by
      rw [eq_div_iff ep.ne', eq_div_iff cycle.ne']; constructor <;> intro z <;> linarith
    have le : b * x / e ≤ p ↔ x ≤ e * p / b := by
      rw [div_le_iff₀ ep, le_div_iff₀ cycle]; constructor <;> intro z <;> linarith
    rw [eq, le]; dsimp only [X]; grind
  · nlinarith only [balance, mul_nonneg dp.le (sub_nonneg.mpr eff.2)]

end MathlibExt.GameTheory.DemandChargeStorage
