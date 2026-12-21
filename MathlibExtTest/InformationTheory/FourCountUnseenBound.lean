/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FourCountUnseenBound
import Mathlib.Tactic

open Finset Real InformationTheory

-- For species of intensities 1 and 2 the determinant is strictly positive.
-- The four-frequency estimate is exact while the singleton/doubleton bound is strict.
example : let r := fun b : Bool => if b then (1:ℝ) else 2
    let m := fun j : ℕ => ∑ i, exp (-r i)*(r i)^j
    let D := m 2*m 4-(m 3)^2
    let L := ((m 1*m 4-m 2*m 3)/D)*m 1+(((m 2)^2-m 1*m 3)/D)*m 2
    L=m 0 ∧ (m 1)^2/m 2<L := by
  intro r m D L
  have det : D=4*exp (-1)*exp (-2) := by norm_num [D,m,r]; ring
  have pos : 0<D := by rw [det]; positivity
  have h := four_count_unseen_bound r (by intro i; cases i <;> norm_num [r]) pos
  exact ⟨h.2.2.2.2 1 2 (by norm_num) (by norm_num) (by intro i; cases i <;> simp [r]),h.2.2.1⟩
