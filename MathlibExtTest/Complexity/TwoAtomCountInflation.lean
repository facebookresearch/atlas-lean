/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoAtomCountInflation
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (m d w s t : ℝ) (ok : 0<m ∧ 0<d ∧ 0<w ∧ 0<s ∧ 0<t ∧ w+s+t=1)
    (a : w*m+s=5/4) (b : w*m*(m+d)=3) (c : w*m*(m+d)*(m+2*d)=12)
    (e : w*m*(m+d)*(m+2*d)*(m+3*d)=60) : m=2 ∧ d=1 ∧ w=1/2 ∧ s=1/4 ∧ t=1/4 := by
  have h := ((two_atom_count_inflation (5/4) 3 12 60 (by norm_num) (by norm_num)).2
    m d w s t).mp ⟨ok,a.symm,b.symm,c.symm,e.symm⟩
  norm_num at h; exact h

example : ¬∃ m d w s t : ℝ,(0<m ∧ 0<d ∧ 0<w ∧ 0<s ∧ 0<t ∧ w+s+t=1) ∧
    1=w*m+s ∧ 3=w*m*(m+d) ∧ 12=w*m*(m+d)*(m+2*d) ∧ 60=w*m*(m+d)*(m+2*d)*(m+3*d) := by
  intro v; have z := (two_atom_count_inflation 1 3 12 60 (by norm_num) (by norm_num)).1.mp v
  norm_num at z
