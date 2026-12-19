/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BatchCopySkewBlindBand
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Enumerate every independent ordered pair or triple, then mix its sum with
-- the fully copied batch. These distinct positive laws agree on all four raw
-- readings, despite different variance, third moment, and both copying rates.
example :
    let read := fun {ι : Type} [Fintype ι] (p x : ι → ℚ) (c d : ℚ) (k : ℕ) =>
      ((1-c)*(∑ i,∑ j,p i*p j*(x i+x j)^k)+c*(∑ i,p i*(2*x i)^k),
       (1-d)*(∑ i,∑ j,∑ l,p i*p j*p l*(x i+x j+x l)^k)+d*(∑ i,p i*(3*x i)^k))
    let p : Fin 2 → ℚ := ![2/3,1/3]; let x : Fin 2 → ℚ := ![-1,2]
    let q : Fin 4 → ℚ := ![2/135,2/15,101/135,14/135]; let y : Fin 4 → ℚ := ![-3,-2,0,3]
    (∑ i,q i)=1 ∧ (∑ i,q i*y i)=0 ∧ (∑ i,p i*(x i)^2)≠(∑ i,q i*(y i)^2) ∧
      read p x (1/3) (1/4) 2=read q y (2/3) (7/16) 2 ∧
      read p x (1/3) (1/4) 3=read q y (2/3) (7/16) 3 := by
  norm_num [Fin.sum_univ_succ]
