/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FiniteRecaptureDiscoveryCollapse
import Mathlib.Tactic

open Finset
open scoped BigOperators
-- Compare probabilities of a specified nonempty three-occasion pattern
-- divided by the probability of a discovery. The new class has positive
-- catchability and holds more than 95 percent of the second population.
example :
    let x : Fin 4 → ℚ := ![1/4,1/2,3/4,1/4096]
    let p : Fin 4 → ℚ := ![6/11,3/11,2/11,0]
    let q : Fin 4 → ℚ := ![346076151/20030965757,229601289/20030965757,127935485/20030965757,19327352832/20030965757]
    let d := fun (m : Fin 4 → ℚ) => ∑ i,m i*x i
    let obs := fun (m : Fin 4 → ℚ) (k : ℕ) => (∑ i,m i*(x i)^k*(1-x i)^(3-k))/d m
    (∑ i,q i)=1 ∧ q 3>95/100 ∧ d q<1/50 ∧ d p>1/3 ∧
      obs p 1=obs q 1 ∧ obs p 2=obs q 2 ∧ obs p 3=obs q 3 := by
  norm_num [Fin.sum_univ_succ]
