/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FourScoreThresholdRiskSwitch
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Starting directly from the four unbiased expectations recovers every
-- positive-minus-negative payment and leaves exactly the two free offset
-- coordinates used in the minimax problem; non-reflection rules are included.
example (U D : Fin 3 → ℝ) (a p : ℝ) (pp : 0<p) (pq : 0<1-2*p) :
    let q := 1-2*p; let e := fun (i : Fin 4) =>
      p*(U 0+if 0 < i.val then D 0 else 0)+q*(U 1+if 1 < i.val then D 1 else 0)+
        p*(U 2+if 2 < i.val then D 2 else 0)
    (∀ i,e i=(![0,a,1-a,1] : Fin 4 → ℝ) i) → ∃ k z : ℝ,
      D=(![a/p,(1-2*a)/q,a/p] : Fin 3 → ℝ) ∧
      U=(![(1-a/p)/2+k+z,(1-(1-2*a)/q)/2-2*p*z/q,(1-a/p)/2-k+z] : Fin 3 → ℝ) := by
  intro q e fit; have l := fit 0; have m := fit 1; have n := fit 2; have r := fit 3
  norm_num [e] at l m n r
  refine ⟨(U 0-U 2)/2,(U 0+U 2-1+a/p)/2,?_,?_⟩
  · funext j; fin_cases j <;> dsimp <;> apply (eq_div_iff (by first | exact pp.ne' | exact pq.ne')).mpr
    · linear_combination m-l
    · linear_combination n-m
    · linear_combination r-n
  · funext j; fin_cases j
    · dsimp; ring
    · change U 1=(1-(1-2*a)/q)/2-2*p*((U 0+U 2-1+a/p)/2)/q
      field_simp [pp.ne',show q≠0 from pq.ne']; dsimp only [q] at l ⊢
      linear_combination 2*l
    · dsimp; ring
