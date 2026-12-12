/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RisingPrefixEntropyBranches
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Check a prefix update directly on the normalized old atom masses plus a new atom.
open Real in
example {I : Type*} [Fintype I] (p : I → ℝ) (pos : ∀ i,0<p i) (mass : ∑ i,p i=1)
    (a : ℝ) (pa : 0<a) :
    let E := fun v : I → ℝ => -∑ i,v i*log (v i)
    E (fun i => a*p i)-(1-a)*log (1-a)=binEntropy a+a*E p := by
  intro E; dsimp only [E]; simp_rw [log_mul pa.ne' (pos _).ne']
  have split i : a*p i*(log a+log (p i))=a*log a*p i+a*(p i*log (p i)) := by ring
  simp_rw [split]; rw [sum_add_distrib,←mul_sum,←mul_sum,mass]
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def]; ring
