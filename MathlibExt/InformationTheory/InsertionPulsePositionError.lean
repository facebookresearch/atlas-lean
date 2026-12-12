/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace InformationTheory
open Finset

/-- **Exact one-pulse decoding probability under independent false insertions.**
Send one pulse in one of $m>0$ trays with uniform prior. The occupied tray is always seen;
each other tray independently appears occupied with probability $d>0$. Choosing any observed
occupied tray maximizes the average decoding success. Its exact value is
$[1-(1-d)^m]/(md)$, also at $d=1$. The zero output has no effect on success.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise IV.21, p. 466, asks about communication per orange with random
insertions. The finite one-orange pulse code, its optimal decoder, and its exact success
probability are derived here; an asymptotic capacity converse is not asserted.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem insertion_pulse_position_error (m : ℕ) (hm : 0 < m) (d : ℝ)
    (hd : d ∈ Set.Ioc 0 1) :
    let W := fun (a : Fin m) (y : Fin m → Bool) => ∏ i,
      if i = a then (if y i then (1 : ℝ) else 0) else if y i then d else 1 - d
    let win := fun g : (Fin m → Bool) → Fin m =>
      (∑ a, ∑ y, if g y = a then W a y else 0) / (m : ℝ)
    (∀ a, ∑ y, W a y = 1) ∧
      IsGreatest (Set.range win) ((1 - (1-d)^m) / ((m : ℝ)*d)) ∧
      ∀ g : (Fin m → Bool) → Fin m, (∀ y : Fin m → Bool, (∃ i, y i = true) → y (g y) = true) →
        win g = (1 - (1-d)^m) / ((m : ℝ)*d) := by
  classical
  intro W win
  let v := fun b : Bool => if b then d else 1-d
  let u := fun y : Fin m → Bool => ∏ i, v (y i)
  have one : (∑ b, v b) = 1 := by simp [v]
  have norm : (∑ y, u y) = 1 := by
    dsimp only [u]; rw [←Fintype.prod_sum (fun (_ : Fin m) b => v b)]
    simp only [one,prod_const_one]
  have row (a : Fin m) : ∑ y, W a y = 1 := by
    dsimp only [W]; rw [← Fintype.prod_sum (fun (i : Fin m) (b : Bool) =>
      if i = a then (if b then (1 : ℝ) else 0) else v b)]
    apply prod_eq_one; intro i _; by_cases e : i = a <;> simp [e,v]
  have fact (a : Fin m) (y : Fin m → Bool) : d * W a y = if y a then u y else 0 := by
    have sep : W a y = (if y a then (1:ℝ) else 0) * ∏ i ∈ univ.erase a, v (y i) := by
      dsimp only [W]; rw [← mul_prod_erase _ _ (mem_univ a)]
      simp only [ite_true]; congr 1; apply prod_congr rfl; intro i hi; simp [ne_of_mem_erase hi,v]
    rw [sep]; cases e : y a with
    | false => simp
    | true => dsimp only [u]; rw [← mul_prod_erase _ _ (mem_univ a)]; simp [v,e]
  let blank := fun _ : Fin m => false
  let best := fun y => if y = blank then 0 else u y
  have sum_best : ∑ y, best y = 1 - (1-d)^m := by
    have pt y : best y = u y - (if y = blank then u blank else 0) := by
      by_cases h : y = blank <;> simp [best,h]
    simp only [pt,sum_sub_distrib,norm]; simp [u,blank,v]
  have scale (g : (Fin m → Bool) → Fin m) : (m : ℝ)*d*win g = ∑ y, d * W (g y) y := by
    dsimp only [win]; rw [sum_comm]; simp only [sum_ite_eq, mem_univ, ite_true, ←mul_sum]
    field_simp
  have nonneg y : 0 ≤ u y := prod_nonneg fun i _ => by dsimp only [v]; split_ifs <;>
    first | exact hd.1.le | exact sub_nonneg.mpr hd.2
  have denom : 0 < (m:ℝ)*d := mul_pos (Nat.cast_pos.mpr hm) hd.1
  have eqwin (g : (Fin m → Bool) → Fin m)
      (h : ∀ y : Fin m → Bool, (∃ i, y i = true) → y (g y) = true) :
      win g = (1 - (1-d)^m)/((m:ℝ)*d) := by
    apply (eq_div_iff denom.ne').2; rw [mul_comm,scale,←sum_best]
    apply sum_congr rfl; intro y _; rw [fact]; by_cases z : y = blank
    · subst y; simp [best,blank]
    · have ex : ∃ i, y i = true := by by_contra! no; exact z (funext (by simpa [blank] using no))
      simp [best,z,h y ex]
  let g := fun y : Fin m → Bool => if e : ∃ i, y i = true then e.choose else ⟨0,hm⟩
  refine ⟨row, ⟨⟨g, eqwin g (fun y h => by simp [g,h,h.choose_spec])⟩, ?_⟩, eqwin⟩
  rintro _ ⟨f,rfl⟩; apply (le_div_iff₀ denom).2; rw [mul_comm,scale,←sum_best]
  apply sum_le_sum; intro y _; rw [fact]; by_cases z : y = blank
  · subst y; simp [blank,best]
  · cases e : y (f y) <;> simp [best,z,nonneg]

end InformationTheory
