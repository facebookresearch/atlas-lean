/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.StationaryPathPrimeProbe
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (a b : ℝ) (ha : a∈Set.Ioo (0:ℝ) 1) (hb : b∈Set.Ioo (0:ℝ) 1) :
    let w := ![false,false,true]; let v := ![true,false,false]
    let law := fun (z : Fin 3 → Bool) => ((if z 0 then a else b)/(a+b))*∏ t : Fin 2,
      (if z t.castSucc then (if z t.succ then 1-b else b) else (if z t.succ then a else 1-a))
    law w=law v := by
  intro w v law
  obtain ⟨probe,all⟩ := stationary_path_prime_probe 2 w v
  apply all.mpr (probe.mp ?_) a ha b hb
  norm_num [w,v,Fin.prod_univ_two,Fin.castSucc,Fin.succ,Matrix.cons_val]
