/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FiniteRecallReservationPrice
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let val := fun t : ℕ => (fun (g : ℝ → ℝ) x => max x (g (max x 3)-1))^[t] id
    Filter.Tendsto (fun t => val t 0) Filter.atTop (nhds 2) := by
  intro val
  obtain ⟨r,root,_,h⟩ := finite_recall_reservation_price (I := Unit) (fun _ => 1) (fun _ => 3)
    (fun _ => zero_lt_one) (by simp) 1 zero_lt_one
  have zero : max (3-r) 0=1 := by simpa using root
  have eq : r=2 := by
    rcases le_total 0 (3-r) with l|l
    · rw [max_eq_left l] at zero; linarith
    · rw [max_eq_right l] at zero; norm_num at zero
  subst r; have lim := (h.2.2.2 0).1
  simpa [val] using lim
