/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BinaryOddsMarginProjection
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

example (r c A B C D : ℝ) (hr : r∈Set.Ioo (0:ℝ) 1) (hc : c∈Set.Ioo (0:ℝ) 1)
    (pa : 0<A) (pb : 0<B) (pc : 0<C) (pd : 0<D) (ind : A*D=B*C) :
    ∀ x∈Set.Ioo (max 0 (r+c-1)) (min r c),x*(1-r-c+x)/((r-x)*(c-x))=1 ↔ x=r*c := by
  obtain ⟨z,iz,ratio,crit,_⟩ := binary_odds_margin_projection r c A B C D hr hc pa pb pc pd
  have one : A*D/(B*C)=1 := by rw [ind,div_self (mul_pos pb pc).ne']
  have low := mul_pos (sub_pos.mpr hr.2) (sub_pos.mpr hc.2)
  have inside : r*c∈Set.Ioo (max 0 (r+c-1)) (min r c) := ⟨max_lt (mul_pos hr.1 hc.1)
    (by linarith only [low]),lt_min (by nlinarith only [mul_pos hr.1 (sub_pos.mpr hc.2)])
      (by nlinarith only [mul_pos hc.1 (sub_pos.mpr hr.2)])⟩
  have rz := (crit _ inside).mp (by rw [one]; dsimp only; apply (div_eq_one_iff_eq
    (mul_pos (sub_pos.mpr (lt_min_iff.mp inside.2).1) (sub_pos.mpr (lt_min_iff.mp inside.2).2)).ne').mpr; linarith)
  intro x hx; simpa only [one,←rz] using crit x hx
