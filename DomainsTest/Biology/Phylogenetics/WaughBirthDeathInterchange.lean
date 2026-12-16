/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.WaughBirthDeathInterchange

/-! # Tests of Waugh's birth–death interchange symmetry

These tests apply interchange symmetry at positive time with unequal positive rates,
including extinction, multiple founders, and one founder. They also check both
zero-rate directions.

Source: T. Stadler and M. Steel, "Swapping birth and death: symmetries and
transformations in phylodynamic models", Systematic Biology 68(5) (2019)
852–858, https://doi.org/10.1093/sysbio/syz039, PMCID PMC6701459, Theorem 1. -/

namespace DomainsTest.Biology.WaughBirthDeathInterchange

open MathlibExt.Probability.LinearBirthDeath
open Domains.Biology.WaughBirthDeathInterchange

example : transitionProb 2 3 1 2 2 = transitionProb 3 2 1 2 2 ∧
    108 * transitionProb 2 3 1 2 3 = 72 * transitionProb 3 2 1 2 3 := by
  convert waugh_birth_death_interchange 2 3 1 2 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 1; norm_num

example : 4 * transitionProb 2 3 1 2 0 = 9 * transitionProb 3 2 1 2 0 := by
  convert (waugh_birth_death_interchange 2 3 1 2 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 using 1 <;> norm_num

example : transitionProb 3 2 1 1 1 = transitionProb 2 3 1 1 1 := by
  exact (waugh_birth_death_interchange 3 2 1 1 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1

example : transitionProb 0 3 1 2 2 = transitionProb 3 0 1 2 2 := by
  exact (waugh_birth_death_interchange 0 3 1 2 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1

example : transitionProb 3 0 1 2 2 = transitionProb 0 3 1 2 2 := by
  exact (waugh_birth_death_interchange 3 0 1 2 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1

end DomainsTest.Biology.WaughBirthDeathInterchange
