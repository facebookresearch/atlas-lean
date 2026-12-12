/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SamplerRiskCutIdentity
import Mathlib.Tactic

/-! # Mean-square risk of averaging samplers

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.4, Definition 3.29 and Theorem 3.30, p. 71. Vadhan defines a one-sided tail requirement for bounded real tests and constructs a pairwise independent sampler. The quadratic-risk identity and Boolean extremizer here concern a different loss. -/

open MathlibExt.Probability.SamplerRiskCutIdentity Finset
namespace SamplerRiskCutIdentityTest

-- On three coordinates, return just the first with certainty rather than the uniform average.
-- This biased sampler has error row (2/3,-1/3,-1/3). The worst test isolates its first key.
private noncomputable def err (_ : Unit) (i : Fin 3) : ℝ := if i=0 then 2/3 else -1/3
example : risk (fun _ : Unit ↦ 1) err (fun i ↦ if i=0 then 1 else 0) = 4/9 ∧
    gram (fun _ : Unit ↦ 1) err 1 2 = 1/9 := by
  norm_num [risk,gram,err,Fin.sum_univ_succ]

example (f : Fin 3 → ℝ) (hf : ∀ i, f i ∈ Set.Icc 0 1) :
    risk (fun _ : Unit ↦ 1) err f ≤ 4/9 := by
  have lo := (hf 0).1; have hi := (hf 0).2; have a := hf 1; have b := hf 2
  have e : |(2/3 : ℝ)*f 0 - (1/3)*f 1 - (1/3)*f 2| ≤ 2/3 := by
    rw [abs_le]; constructor <;> linarith [a.1,a.2,b.1,b.2]
  have h := (sq_le_sq).mpr (e.trans_eq (abs_of_nonneg (by norm_num)).symm)
  norm_num [risk,err,Fin.sum_univ_succ] at *; nlinarith

end SamplerRiskCutIdentityTest
