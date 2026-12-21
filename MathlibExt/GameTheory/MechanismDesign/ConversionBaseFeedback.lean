/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Conversion price with the adjusted share count in the weighting base -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ConversionBaseFeedback

/-- **Adjusted conversion price using the post-reset count.** For real inputs, `resets C b F n p x`
means exactly $0<x$ and $x=(C(b+F/x)+pn)/(b+F/x+n)$, where division by zero is zero. In the
regime of `downRound`, the old conversion price is $C>0$, there are $b≥0$ ordinary units and
preferred face $F>0$, convertible to $F/x$ units at the new price $x$, and a new issue sells
$n>0$ units at price $p<C$. The reference price for the old base is then $C$ and for new units
$p$; this convention uses the adjusted conversion count even for weighting the old base, a
stipulated contract.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.3.3, p. 208, uses share ownership.
The weighted conversion agreement is defined here. -/
def resets (C b F n p x : ℝ) := 0 < x ∧ x=(C * (b + F / x) + p * n) / (b + F / x + n)

/-- **An endogenous weighting base cushions a down-round adjustment.** Assume $0<p<C$,
$b≥0$, $n,F>0$. Put $H=b+n$, $L=Cb+pn-F$. The unique reset is the positive root
$(L+\sqrt{L^2+4HCF})/(2H)$. It lies strictly between the issue and old prices, and
strictly above the reset obtained by counting ordinary equivalents at the old price.
Conversely, for a reported price $0<x<C$ the equation is satisfied exactly when the
preferred face equals $x(Hx-Cb-pn)/(C-x)$. The result prices a stipulated adjustment,
not an option to elect conversion or a voting-power change.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.3.3, p. 208, describes stockholders.
The self-referential reset and identification of its weighting face are proved here. -/
theorem downRound (C b F n p : ℝ) (issue : 0 < p) (down : p < C) (base : 0 ≤ b)
    (face : 0 < F) (newUnits : 0 < n) :
    let H := b + n; let L := C * b + p * n - F
    let x := (L + Real.sqrt (L ^ 2 + 4 * H * C * F)) / (2 * H)
    let prior := (C * (b + F / C) + p * n) / (b + F / C + n)
    (∀ y, resets C b F n p y ↔ y=x) ∧ p < x ∧ x < C ∧ prior < x ∧
      ∀ y ∈ Set.Ioo (0 : ℝ) C, resets C b F n p y ↔ F=y * (H * y - C * b - p * n) / (C - y) := by
  intro H L x prior
  have cp := issue.trans down; have hp : 0 < H := add_pos_of_nonneg_of_pos base newUnits
  have delta : 0 < 4 * H * C * F := by positivity
  have rt := Real.sq_sqrt (add_nonneg (sq_nonneg L) delta.le)
  have rp := Real.sqrt_nonneg (L ^ 2 + 4 * H * C * F)
  have above : -L < Real.sqrt (L ^ 2 + 4 * H * C * F) := by nlinarith only [rt, rp, delta]
  have xp : 0 < x := div_pos (by linarith only [above]) (by positivity)
  have den y (yp : 0 < y) : 0 < b + F / y + n := by positivity
  have polynomial y (yp : 0 < y) : resets C b F n p y ↔ H * y ^ 2 - L * y - C * F=0 := by
    dsimp [resets]; rw [and_iff_right yp, eq_div_iff (den y yp).ne']; dsimp [H, L]
    field_simp [yp.ne']; constructor <;> intro e <;> linarith only [e]
  have xroot : H * x ^ 2 - L * x - C * F=0 := by
    have e : x * (2 * H)=L + Real.sqrt (L ^ 2 + 4 * H * C * F) := div_mul_cancel₀ _ (by positivity)
    have f : 2 * H * x - L=Real.sqrt (L ^ 2 + 4 * H * C * F) := by linarith only [e]
    rw [← f] at rt; apply mul_left_cancel₀ (show 4 * H ≠ 0 by positivity)
    linear_combination rt
  have fixed := (polynomial x xp).2 xroot
  have identify y (yes : resets C b F n p y) : y=x := by
    have pY := (polynomial y yes.1).1 yes
    have yp := yes.1
    have id : (y - x) * (H * x * y + C * F)=0 := by linear_combination x * pY - y * xroot
    exact sub_eq_zero.mp ((mul_eq_zero.mp id).resolve_right (by positivity))
  have clear := (eq_div_iff (den x xp).ne').1 fixed.2
  have bx : 0 < b + F / x := add_pos_of_nonneg_of_pos base (div_pos face xp)
  have lower : p < x := (mul_lt_mul_iff_left₀ (den x xp)).1 (by
    nlinarith only [clear, mul_pos (sub_pos.mpr down) bx])
  have upper : x < C := (mul_lt_mul_iff_left₀ (den x xp)).1 (by
    nlinarith only [clear, mul_pos (sub_pos.mpr down) newUnits])
  refine ⟨fun y => ⟨identify y, fun e => e ▸ fixed⟩, lower, upper, ?_, ?_⟩
  · apply (div_lt_iff₀ (den C cp)).2
    have qr := (div_lt_div_iff_of_pos_left face cp xp).2 upper
    nlinarith only [clear, mul_pos (sub_pos.mpr upper) (sub_pos.mpr qr)]
  · intro y hy; rw [polynomial y hy.1, eq_div_iff (sub_pos.mpr hy.2).ne']; dsimp [L]
    constructor <;> intro e <;> linarith only [e]

end MathlibExt.GameTheory.ConversionBaseFeedback
