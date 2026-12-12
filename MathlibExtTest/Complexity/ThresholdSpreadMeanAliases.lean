/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThresholdSpreadMeanAliases
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let x := (![0,1,3,4] : Fin 4 → ℚ); let p := (![2/5,3/20,1/4,1/5] : Fin 4 → ℚ)
    let q := (![17/50,21/200,13/40,23/100] : Fin 4 → ℚ)
    let gain := fun (v : Fin 4 → ℚ) i => v i*(∑ j,v j*(x j-x i))
    (∑ j,p j*x j)=17/10 ∧ (∑ j,q j*x j)=2 ∧ q≠p ∧ gain q=gain p := by
  intro x p q gain; refine ⟨by norm_num [x,p,Fin.sum_univ_succ],by norm_num [x,q,Fin.sum_univ_succ],?_,?_⟩
  · intro h; have z := congrFun h 0; norm_num [p,q] at z
  · funext i; fin_cases i <;> norm_num [gain,p,q,x,Fin.sum_univ_succ]

example (p : Fin 4 → ℝ) (x : Fin 4 → ℝ) (ord : StrictMono x) :
    let cross := fun k => ∑ i : Fin 4,∑ j : Fin 4,
      if i.val<k ∧ k≤j.val then p i*p j*|x j-x i| else 0
    cross 2-cross 1=p 1*(∑ i,p i*(x i-x 1)) := by
  intro cross
  have a := ord (show (0 : Fin 4)<1 by decide)
  have b := ord (show (1 : Fin 4)<2 by decide)
  have c := ord (show (2 : Fin 4)<3 by decide)
  norm_num [cross,Fin.sum_univ_succ,abs_of_nonneg (sub_nonneg.mpr a.le),
    abs_of_nonneg (sub_nonneg.mpr b.le),abs_of_nonneg (sub_nonneg.mpr (b.trans c).le)]; ring
