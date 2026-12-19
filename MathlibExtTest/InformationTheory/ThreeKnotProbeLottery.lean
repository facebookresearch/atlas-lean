/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ThreeKnotProbeLottery
import Mathlib.Tactic

open InformationTheory Set

-- With possible knots at the quartiles and midpoint, the optimal mean radius is 10/31.
example (n : ℕ) (w u : Fin n → ℝ) (sum : ∑ i,w i=1)
    (box : ∀ i,0≤w i ∧ u i∈Icc (0:ℝ) (1/2)) :
    min ((1+∑ i,w i*(u i)^2)/(1+1/2)^2) (∑ i,w i*(1-u i)^2)=16/31 →
      (∑ i,w i*u i)=10/31 ∧ ∀ i,0<w i → u i=0 ∨ u i=1/2 := by
  intro e; have h:=(three_knot_probe_lottery (1/2) (by constructor <;> norm_num)).2.2
    n w u ⟨sum,box⟩
  have cert:=h.mp (by convert e using 1; norm_num)
  exact ⟨by convert cert.1 using 1; norm_num,cert.2⟩
