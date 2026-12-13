/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Order of two saturation-limited conditioning errors

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, pp. 59–60. Vadhan fixes random bits using conditional expectations. The selected child may
instead lose by a bounded amount while its rival cannot exceed a common ceiling.
-/

@[expose] public section
namespace MathlibExt.Probability.SaturatingConditionerOrderReversal

/-- **Residual deficit after one saturation-limited comparison.**
The selected child has deficit $x$ from a common ceiling and conditional
weight $c$. Its sibling cannot exceed that ceiling or improve on the selected
child by more than $h$. The least possible parent deficit is the larger of
$cx$ and $x-(1-c)h$, attained by setting the sibling at its allowed top.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, pp. 59–60. Vadhan compares conditional means to fix a random choice. A bounded loss to the
better child and a separate ceiling are imposed in this model. -/
noncomputable def step (c h x : ℝ) := max (c*x) (x-(1-c)*h)

private theorem low (c h x : ℝ) (pc : c ≤ 1) (small : x ≤ h) : step c h x = c * x := by
  unfold step
  apply max_eq_left
  nlinarith only [mul_nonneg (sub_nonneg.mpr pc) (sub_nonneg.mpr small)]
private theorem high (c h x : ℝ) (pc : c ≤ 1) (large : h ≤ x) : step c h x = x - (1 - c) * h := by
  unfold step
  apply max_eq_right
  nlinarith only [mul_nonneg (sub_nonneg.mpr pc) (sub_nonneg.mpr large)]
private theorem expand (c h b k x : ℝ) (pc : 0 ≤ c) : step c h (step b k x) =
    max (max (c*(b*x)) (c*(x-(1-b)*k))) (max (b*x-(1-c)*h) (x-(1-b)*k-(1-c)*h)) := by
  simp only [step,mul_max_of_nonneg _ _ pc,max_sub_sub_right]

/-- **Two conditioning errors can reverse order as the available tail deficit grows.**
Both selected-child weights $c,b$ are strictly between zero and one; the
positive advantage thresholds satisfy $h<k$. Putting the larger threshold
outside gives a residual at least as large for every nonnegative tail deficit
exactly when $ch\le bk$. Otherwise it gives a strictly larger residual at $k$
but a strictly smaller one at $k+(1-c)h$. A larger residual means the same
chosen leaf allows less loss back up to the root.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, pp. 59–60. Vadhan uses exact conditional expectations. Here saturation can affect one
comparison order before it affects the other. -/
theorem compare (c b h k : ℝ) (w : c ∈ Set.Ioo (0 : ℝ) 1 ∧ b ∈ Set.Ioo (0 : ℝ) 1)
    (limits : 0 < h ∧ h < k) :
    ((∀ x≥0,step c h (step b k x)≤step b k (step c h x)) ↔ c*h≤b*k) ∧
      (b*k<c*h → step c h (step b k k)<step b k (step c h k) ∧
       let x := k+(1-c)*h; step b k (step c h x)<step c h (step b k x)) := by
  have pc := w.1.1; have lc := w.1.2; have pb := w.2.1; have lb := w.2.2
  have ph := limits.1; have hk := limits.2; have pk := ph.trans hk
  let e := (1-c)*h; let f := (1-b)*k
  have pe : 0<e := mul_pos (sub_pos.mpr lc) ph
  have pf : 0<f := mul_pos (sub_pos.mpr lb) pk
  have late (cross : b*k<c*h) : step b k (step c h (k+e))<step c h (step b k (k+e)) := by
    rw [high c h _ lc.le (by linarith only [hk,pe]),show k+e-(1-c)*h=k by dsimp [e]; ring,
      low b k k lb.le le_rfl,high b k (k+e) lb.le (by linarith)]
    apply lt_of_lt_of_le _ (le_max_left _ _)
    dsimp [e]; nlinarith only [mul_pos (sub_pos.mpr lc) (sub_pos.mpr cross)]
  refine ⟨⟨fun all ↦ le_of_not_gt (fun bad ↦ (late bad).not_ge (all _ (add_pos pk pe).le)),?_⟩,?_⟩
  · intro good x _; rw [expand c h b k x pc.le,expand b k c h x pb.le]; apply max_le
    · apply max_le
      · apply le_trans _ ((le_max_left _ _).trans (le_max_left _ _)); ring_nf; rfl
      · by_cases small : x≤k
        · apply le_trans _ ((le_max_left _ _).trans (le_max_left _ _))
          nlinarith only [mul_nonneg pc.le (mul_nonneg (sub_nonneg.mpr lb.le) (sub_nonneg.mpr
              small))]
        · by_cases large : h+f≤x
          · apply le_trans _ ((le_max_right _ _).trans (le_max_right _ _))
            dsimp [f] at large
            nlinarith only [mul_nonneg (sub_nonneg.mpr lc.le) (sub_nonneg.mpr large)]
          · apply le_trans _ ((le_max_right _ _).trans (le_max_left _ _))
            by_cases slopes : c≤b
            · nlinarith only [mul_nonneg (sub_nonneg.mpr slopes) (sub_nonneg.mpr (le_of_not_ge
                small)),mul_nonneg pb.le (mul_nonneg (sub_nonneg.mpr lc.le) (sub_nonneg.mpr hk.le))]
            · dsimp [f] at large
              nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge slopes)) (sub_nonneg.mpr
                  (le_of_not_ge large)),mul_nonneg (sub_nonneg.mpr lb.le) (sub_nonneg.mpr good)]
    · apply max_le
      · apply le_trans _ ((le_max_right _ _).trans (le_max_left _ _))
        nlinarith only [mul_nonneg (sub_nonneg.mpr lb.le) pe.le,show e=(1-c)*h by rfl]
      · apply le_trans _ ((le_max_right _ _).trans (le_max_right _ _)); ring_nf; rfl
  · intro bad; refine ⟨?_,late bad⟩
    have below : b*k≤h := by nlinarith only [bad,mul_pos (sub_pos.mpr lc) ph]
    have within : k-(1-c)*h≤k := by linarith only [pe,show e=(1-c)*h by rfl]
    rw [low b k k lb.le le_rfl,low c h _ lc.le below,high c h k lc.le hk.le,low b k _ lb.le within]
    nlinarith only [mul_pos pb (mul_pos (sub_pos.mpr lc) (sub_pos.mpr hk))]

end MathlibExt.Probability.SaturatingConditionerOrderReversal
