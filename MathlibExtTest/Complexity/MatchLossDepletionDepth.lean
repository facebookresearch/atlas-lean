/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MatchLossDepletionDepth
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Integer bags in the same ratio 1:2:3. Enumerate the three ways to
-- lose a ticket and the no-loss branch. All distinct named joint
-- pairs still agree, but the probability of the ordered triple does not.
example :
    let p : Fin 3 → ℚ := ![1/6,1/3,1/2]
    let post := fun (s : ℚ) (i j : Fin 3) => (6*s*p j-(if i=j then 1 else 0))/(6*s-1)
    let pair := fun s (w : ℚ) i j => (1-w/3)*p i*p j+
      ∑ a,w*p a/3*post s a i*post s a j
    let three := fun s (w : ℚ) => (1-w/3)*p 0*p 1*p 2+
      ∑ a,w*p a/3*post s a 0*post s a 1*post s a 2
    (∀ i j,i≠j → pair 1 (25/242) i j=pair 2 (1/2) i j) ∧ three 1 (25/242)≠three 2 (1/2) := by
  intro p post pair three; constructor
  · intro i j _; fin_cases i <;> fin_cases j <;> norm_num [pair,p,post,Fin.sum_univ_succ]
  · norm_num [three,p,post,Fin.sum_univ_succ]
