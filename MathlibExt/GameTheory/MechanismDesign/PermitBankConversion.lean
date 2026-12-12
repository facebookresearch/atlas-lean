/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Capacity and conversion losses in intertemporal permit banking -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PermitBankConversion

/-- **Compliance cost for transferring permits to a later date.** Before banking,
abatement requirements are $x,y$. Storing $z$ permits increases early abatement to $x+z$
and reduces later abatement to $y-ez$, where $0<e≤1$ is the conversion yield. Abatement
costs are quadratic with positive slopes $a,b$; carrying costs an additional $hz$. Later
cost coefficients are in present-value units. Borrowing from the later date is not allowed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.3.2, p. 82, models a pollution
externality. The two-date permit banking cost is defined here. -/
def bill (a b e h x y z : ℝ) := a * (x + z) ^ 2 / 2 + b * (y - e * z) ^ 2 / 2 + h * z

/-- **Banked quantity, marginal-price gap and value of capacity.** Put $m=eby-ax-h$
and $k=a+be^2$. For capacity $C>0$ not exceeding the later abatement requirement divided
by $e$, the unique optimum banks $q=\min(C,\max(0,m/k))$. At the chosen quantity the
conversion-adjusted later marginal abatement cost minus the early marginal cost and carry
fee is $m-kq$. The bank is idle at $m≤0$, equalizes marginal costs in its interior, and
is full at $m≥kC$. Opening the bank saves $[(\max(0,m))^2-(\max(0,m-kC))^2]/(2k)$
relative to prohibiting transfers. Equality thresholds and physical abatement constraints
are included.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.3.2, p. 82, compares environmental
actions. The banking rule and its exact cost saving are proved here. -/
theorem optimum (a b e h x y C : ℝ) (early : 0 < a) (late : 0 < b) (eff : e ∈ Set.Ioc 0 1)
    (charge : 0 ≤ h) (req : 0 ≤ x) (cap : 0 < C) (enough : e * C ≤ y) :
    let m := e * b * y - a * x - h; let k := a + b * e ^ 2; let q := min C (max 0 (m / k))
    let P := bill a b e h x y; let wedge := fun z => e * b * (y - e * z) - a * (x + z) - h
    q ∈ Set.Icc 0 C ∧ 0 ≤ x + q ∧ 0 ≤ y - e * q ∧ 0 ≤ P q ∧
      (∀ z ∈ Set.Icc 0 C, P q ≤ P z ∧ (P q=P z ↔ q=z)) ∧
      (q=0 ↔ m ≤ 0) ∧ (q=C ↔ k * C ≤ m) ∧ (0 < q → q < C → wedge q=0) ∧
      wedge q=m - k * q ∧ P 0 - P q=((max 0 m) ^ 2 - (max 0 (m - k * C)) ^ 2) / (2 * k) := by
  intro m k q P wedge
  have kp : 0 < k := by dsimp [k]; positivity
  have lo : 0 ≤ q := le_min cap.le (le_max_left ..)
  have hi : q ≤ C := min_le_left ..
  have id z : P 0 - P z=m * z - k * z ^ 2 / 2 := by dsimp [P, bill, m, k]; ring
  have center : (m / k) * k=m := div_mul_cancel₀ _ kp.ne'
  have strict z (zz : z ∈ Set.Icc 0 C) (ne : q ≠ z) : P q < P z := by
    have E : 2 * (P z - P q)=(z - q) * (k * (z + q) - 2 * m) := by linarith only [id z, id q]
    rcases lt_or_gt_of_ne ne with s|s
    · have qq : m / k ≤ q := by dsimp [q] at *; rcases zz with ⟨_, zc⟩; grind
      have h := (div_le_iff₀ kp).mp qq
      nlinarith only [E, mul_pos (sub_pos.mpr s) (show 0 < k * (z + q) - 2 * m by
        nlinarith only [h, mul_pos kp (sub_pos.mpr s)])]
    · have qq : q ≤ m / k := by dsimp [q] at *; rcases zz with ⟨zn, _⟩; grind
      have h := (le_div_iff₀ kp).mp qq
      nlinarith only [E, mul_pos_of_neg_of_neg (sub_neg.mpr s) (show k * (z + q) - 2 * m < 0 by
        nlinarith only [h, mul_pos kp (sub_pos.mpr s)])]
  have left : q=0 ↔ m ≤ 0 := by
    have h : m / k ≤ 0 ↔ m ≤ 0 := by rw [div_le_iff₀ kp, zero_mul]
    dsimp [q]; grind
  have right : q=C ↔ k * C ≤ m := by
    have h : C ≤ m / k ↔ k * C ≤ m := by rw [le_div_iff₀ kp, mul_comm]
    dsimp [q]; grind
  have w : wedge q=m - k * q := by dsimp [wedge, m, k]; ring
  refine ⟨⟨lo, hi⟩, add_nonneg req lo, by linarith [mul_le_mul_of_nonneg_left hi eff.1.le], ?_, ?_,
    left, right, ?_, w, ?_⟩
  · dsimp [P, bill]; positivity
  · intro z zz; rcases eq_or_ne q z with rfl|ne
    · simp
    · have v := strict z zz ne; exact ⟨v.le, by grind⟩
  · intro l r; have eq : q=m / k := by dsimp [q] at *; grind
    rw [w, eq]; field_simp; ring
  · rw [id]; rcases le_or_gt m 0 with ml|mp
    · rw [left.2 ml, max_eq_left ml,
        max_eq_left (by nlinarith [mul_pos kp cap] : m - k * C ≤ 0)]; ring
    · rw [max_eq_right mp.le]; rcases le_or_gt (k * C) m with full|spare
      · rw [right.2 full, max_eq_right (sub_nonneg.mpr full)]; field_simp; ring
      · have dq : q=m / k := by
          dsimp [q]; rw [max_eq_right (div_pos mp kp).le]
          exact min_eq_right ((div_le_iff₀ kp).2 (by linarith))
        rw [dq, max_eq_left (sub_nonpos.mpr spare.le)]; field_simp; ring

end MathlibExt.GameTheory.PermitBankConversion
