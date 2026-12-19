/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThreeStratumReversalWindows
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let cov := fun p : ℚ => let wt := (![(1-p)^2,2*p*(1-p),p^2] : Fin 3 → ℚ)
      let a := (![17/32,7/16,19/32] : Fin 3 → ℚ); let b := (![13/32,9/16,15/32] : Fin 3 → ℚ)
      let c : ℚ := (1/8)^2*(3/8)^2; let d : ℚ := ((1/8)^2+(3/8)^2)/4
      let j := (![(15/32)^2+(c-d)/16,(15/32)*(17/32)+(c+d)/16,(17/32)^2+(c-d)/16] : Fin 3 → ℚ)
      let cell := fun u v : Bool => ∑ i,wt i*(if u then (if v then j i else a i-j i)
        else if v then b i-j i else 1-a i-b i+j i)
      cell true true*cell false false-cell true false*cell false true
    0<cov 0 ∧ cov (1/4)<0 ∧ 0<cov (1/2) ∧ cov (3/4)<0 ∧ 0<cov 1 := by
  intro cov; norm_num [cov,Fin.sum_univ_three]
