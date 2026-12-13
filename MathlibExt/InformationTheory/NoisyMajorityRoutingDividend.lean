/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **A noisy scheduling bit saves a majority inspection only below a sharp cutoff.**
Three independent inspectors return binary votes with known, strictly increasing success
probabilities $a,b,c$ between zero and one. All fees are equal. The verifier stops as soon
as two votes agree, but the scheduler sees the first vote only through an independent flip
of probability $e$ between zero and one half, inclusive. It picks the next inspector from
that single report. Randomization cannot improve the best deterministic routing table.
The best saving is measured in expected inspections relative to the best fixed order. It
is positive exactly below the smaller of $b$ and $1-b$; the gain then falls linearly with
slope $-(c-a)$. A positive gain is attained by starting with the middle probability.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.24, p. 179, uses a channel with independent binary draws.
Proved here: the exact value of an unreliable first-vote report for routing three inspections.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem noisy_majority_routing_dividend (a b c e : ℝ)
    (domain : 0 < a ∧ a < b ∧ b < c ∧ c < 1 ∧ 0 ≤ e ∧ e ≤ 1 / 2) :
    let agree := fun p q : ℝ => p*q+(1-p)*(1-q)
    let fixed := max (agree a b) (max (agree a c) (agree b c))
    let use := fun p l h : ℝ => p*h+(1-p)*(1-l)-e*(h-l)
    let value := fun p l h : ℝ => max (max (agree p l) (agree p h))
      (max (use p l h) (p*l+(1-p)*(1-h)+e*(h-l)))
    let best := max (value a b c) (max (value b a c) (value c a b))
    best-fixed=(c-a)*max 0 (min b (1-b)-e) ∧ (fixed<best → best=value b a c) := by
  obtain ⟨ap,ab,bc,cu,ep,eu⟩ := domain
  intro agree fixed use value best
  have ac : a<c := ab.trans bc
  have fc : fixed=max (agree a b) (agree b c) := by
    dsimp only [fixed,agree]; rcases le_total b (1/2) with h|h
    · have aux := mul_nonneg (sub_nonneg.mpr bc.le) (by linarith : 0≤1-2*a)
      rw [←max_assoc]; apply congrArg (fun x : ℝ => max x _)
      apply max_eq_left; nlinarith only [aux]
    · have aux := mul_nonneg (sub_nonneg.mpr ab.le) (by linarith : 0≤2*c-1)
      congr 1; apply max_eq_right; nlinarith only [aux]
  have val (p l h : ℝ) (lh : l<h) : value p l h=max (max (agree p l) (agree p h)) (use p l h) := by
    dsimp only [value]
    congr 1; apply max_eq_left; dsimp only [use]; nlinarith only [mul_nonneg (sub_nonneg.mpr lh.le)
      (by linarith : 0≤1-2*e)]
  have lead : best=max fixed (use b a c) := by
    dsimp only [best]; rw [val a b c bc,val b a c ac,val c a b ab]
    have comm (p q) : agree p q=agree q p := by dsimp only [agree]; ring
    rw [comm b a,comm c a,comm c b]
    have x : use a b c≤max fixed (use b a c) := by
      rcases le_total e c with h|h
      · apply le_max_of_le_right
        dsimp only [use]; nlinarith only [mul_nonneg (sub_nonneg.mpr ab.le)
          (sub_nonneg.mpr h)]
      · apply le_max_of_le_left; apply le_trans _ (le_max_left .. : agree a b≤fixed)
        dsimp only [use,agree]
        nlinarith only [mul_nonneg (sub_nonneg.mpr bc.le) (by linarith : 0≤e-a)]
    have y : use c a b≤max fixed (use b a c) := by
      rcases le_total e (1-a) with h|h
      · apply le_max_of_le_right
        dsimp only [use]; nlinarith only [mul_nonneg (sub_nonneg.mpr bc.le)
          (sub_nonneg.mpr h)]
      · apply le_max_of_le_left
        apply le_trans _ (le_max_of_le_right (le_max_right ..) : agree b c≤fixed)
        dsimp only [use,agree]
        nlinarith only [mul_nonneg (sub_nonneg.mpr ab.le) (by linarith : 0≤e-(1-c))]
    let top := max fixed (use b a c)
    have f1 : agree a b≤top := (le_max_left .. : agree a b≤fixed).trans (le_max_left ..)
    have f2 : agree a c≤top := (le_max_of_le_right (le_max_left ..) : agree a c≤fixed).trans
      (le_max_left ..)
    have f3 : agree b c≤top := (le_max_of_le_right (le_max_right ..) : agree b c≤fixed).trans
      (le_max_left ..)
    apply le_antisymm
    · exact max_le (max_le (max_le f1 f2) x) (max_le (max_le (max_le f1 f3) (le_max_right ..))
        (max_le (max_le f2 f3) y))
    · rw [fc]; exact le_max_of_le_right (le_max_left ..)
  have gain : use b a c-fixed=(c-a)*(min b (1-b)-e) := by
    rw [fc]; dsimp only [use,agree]; rcases le_total b (1-b) with h|h
    · rw [min_eq_left h,max_eq_left]; · ring
      nlinarith only [mul_nonneg (sub_nonneg.mpr ac.le) (by linarith : 0≤1-2*b)]
    · rw [min_eq_right h,max_eq_right]; · ring
      nlinarith only [mul_nonneg (sub_nonneg.mpr ac.le) (by linarith : 0≤2*b-1)]
  constructor
  · rw [lead]; by_cases h : e≤min b (1-b)
    · have z := mul_nonneg (sub_nonneg.mpr ac.le) (sub_nonneg.mpr h)
      rw [max_eq_right (by linarith only [z,gain] : fixed≤use b a c),max_eq_right
        (sub_nonneg.mpr h)]
      exact gain
    · have neg : min b (1-b)-e≤0 := by linarith
      have z := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ac.le) neg
      rw [max_eq_left (by linarith only [z,gain] : use b a c≤fixed),max_eq_left neg]; ring
  · intro h; rw [lead] at h ⊢; have d : fixed<use b a c := by grind
    rw [max_eq_right d.le,val b a c ac]; have z : max (agree b a) (agree b c)=fixed := by
      rw [fc]; dsimp only [agree]; ring_nf
    rw [z,max_eq_right d.le]

end InformationTheory
