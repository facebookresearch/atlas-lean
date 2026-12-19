/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace InformationTheory
open Finset

/-- **Sharp identification between two inspection times with bounded atom masses.**
Suppose a discrete event time has $l,r>0$ possible dates on the two sides of a target date
inside an inspection gap. Endpoint inspection probabilities determine the total mass $s$
in the gap but not which side contains it. If each date carries mass in $[a,b]$, the
possible mass to the left is exactly $[\max(la,s-rb),\min(lb,s-ra)]$. Every point is
attained. Given only these observations, the midpoint minimizes the worst absolute error,
which is half the interval length. A known CDF value before the gap can simply be added.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.17, p. 668, studies estimation under random current-status
inspection and bounded densities. The discrete inspection-gap identification interval and
its deterministic minimax recovery radius are derived here, not the continuous minimax rate.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem inspection_gap_identification (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    (a b s : ℝ) (hab : a ≤ b) (hs : s ∈ Set.Icc (((l : ℝ) + r) * a) (((l : ℝ) + r) * b)) :
    let left := max ((l:ℝ)*a) (s-(r:ℝ)*b)
    let right := min ((l:ℝ)*b) (s-(r:ℝ)*a)
    let possible := {x : ℝ | ∃ f : Fin l ⊕ Fin r → ℝ, (∀ i, f i ∈ Set.Icc a b) ∧
      (∑ i, f i) = s ∧ (∑ i : Fin l, f (.inl i)) = x}
    possible = Set.Icc left right ∧ left ≤ right ∧
      (∀ x ∈ possible, |x-(left+right)/2| ≤ (right-left)/2) ∧
      (∀ t : ℝ, ∃ x ∈ possible, (right-left)/2 ≤ |x-t|) := by
  classical
  intro left right possible
  have lp : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have rp : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have ordered : left ≤ right := by
    apply max_le <;> apply le_min
    · exact mul_le_mul_of_nonneg_left hab lp.le
    · linarith only [hs.1]
    · linarith only [hs.2]
    · linarith only [mul_le_mul_of_nonneg_left hab rp.le]
  have box : possible = Set.Icc left right := by
    ext x; constructor
    · rintro ⟨f,hf,sum,fx⟩; rw [Fintype.sum_sum_type,fx] at sum
      have bounds {k : ℕ} (u : Fin k → ℝ) (hu : ∀ i, u i ∈ Set.Icc a b) :
          (∑ i, u i) ∈ Set.Icc ((k:ℝ)*a) ((k:ℝ)*b) := by
        constructor
        · simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
            sum_le_sum (s := univ) (fun i _ => (hu i).1)
        · simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
            sum_le_sum (s := univ) (fun i _ => (hu i).2)
      have u := bounds (fun i => f (.inl i)) (fun i => hf (.inl i))
      have v := bounds (fun i => f (.inr i)) (fun i => hf (.inr i))
      rw [fx] at u
      exact ⟨max_le u.1 (by linarith only [sum,v.2]),le_min u.2 (by linarith only [sum,v.1])⟩
    · intro h
      have xa := (le_max_left _ _).trans h.1
      have xb := h.2.trans (min_le_left _ _)
      have ya := h.2.trans (min_le_right _ _)
      have yb := (le_max_right _ _).trans h.1
      let f : Fin l ⊕ Fin r → ℝ := Sum.elim (fun _ => x/l) (fun _ => (s-x)/r)
      have sL : (∑ i : Fin l, f (.inl i)) = x := by simp [f,nsmul_eq_mul]; field_simp
      have sR : (∑ i : Fin r, f (.inr i)) = s-x := by simp [f,nsmul_eq_mul]; field_simp
      refine ⟨f,?_,by rw [Fintype.sum_sum_type,sL,sR]; ring,sL⟩
      intro j; cases j with
      | inl i => exact ⟨(le_div_iff₀ lp).mpr (by linarith only [xa]),
                         (div_le_iff₀ lp).mpr (by linarith only [xb])⟩
      | inr i => exact ⟨(le_div_iff₀ rp).mpr (by linarith only [ya]),
                         (div_le_iff₀ rp).mpr (by linarith only [yb])⟩
  refine ⟨box,ordered,?_,?_⟩
  · intro x hx; rw [box] at hx; exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  · intro t; rw [box]; by_cases h : t ≤ (left+right)/2
    · exact ⟨right,⟨ordered,le_rfl⟩,le_trans (by linarith : _ ≤ right-t) (le_abs_self _)⟩
    · exact ⟨left,⟨le_rfl,ordered⟩,le_trans (by linarith : _ ≤ -(left-t)) (neg_le_abs _)⟩

end InformationTheory
