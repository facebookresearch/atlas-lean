/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RoutedDiscordanceDepthInverse
import Mathlib.Tactic

open Finset
open scoped BigOperators
-- Reverse only two of four named labels between the two catalogs; neither
-- catalog is the same or the global swap. Fair routing hides the change at
-- EVERY rejection depth, even with the starting bins available.
example :
    let p : Fin 4 → ℚ := ![1/10,2/10,3/10,4/10]; let q : Fin 4 → ℚ := ![2/10,1/10,4/10,3/10]
    let P : Fin 4 → ℚ := ![2/10,1/10,3/10,4/10]; let Q : Fin 4 → ℚ := ![1/10,2/10,4/10,3/10]
    let f := fun (p q : Fin 4 → ℚ) (w : ℚ) i n => w*(p i*(1-q i)^n)+(1-w)*(q i*(1-p i)^n)
    (∑ i,p i)=1 ∧ (∑ i,q i)=1 ∧ (∑ i,P i)=1 ∧ (∑ i,Q i)=1 ∧ p 0≠P 0 ∧ q 3≠P 3 ∧
      (∀ i n,f p q (1/2) i n=f P Q (1/2) i n) ∧ f p q (2/3) 0 2≠f P Q (2/3) 0 2 := by
  intro p q P Q f
  refine ⟨by norm_num [p,Fin.sum_univ_succ],by norm_num [q,Fin.sum_univ_succ],
    by norm_num [P,Fin.sum_univ_succ],by norm_num [Q,Fin.sum_univ_succ],by norm_num [p,P],
    by norm_num [q,P],?_,by norm_num [f,p,q,P,Q]⟩
  intro i n; fin_cases i <;> norm_num [f,p,q,P,Q] <;> ring
