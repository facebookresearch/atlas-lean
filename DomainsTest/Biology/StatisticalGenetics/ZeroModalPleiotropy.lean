/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.ZeroModalPleiotropy

/-!
# Zero modal pleiotropy examples

In `DomainsTest.Biology.StatisticalGenetics.ZeroModalPleiotropy`, the first example
identifies a causal effect of three with biases zero, zero, one, two, and three:
three of the five variants are invalid. The second identifies a causal effect of
three by weights five, one, one, and one with biases zero, one, one, and two,
although zero is not the unweighted mode.

Both examples use nonzero exposure associations and the linear outcome model and
apply
`WantedExt.Biology.StatisticalGenetics.ZeroModalPleiotropyWanted.isMode_ratioEstimate_of_zempa`.

Sources: F. P. Hartwig, G. Davey Smith, J. Bowden, "Robust inference in summary
data Mendelian randomization via the zero modal pleiotropy assumption",
Int. J. Epidemiol. 46 (2017), 1985–1998,
https://doi.org/10.1093/ije/dyx102 (PMC5837715). Methods, Equations (1)–(7).
-/

namespace DomainsTest.Biology.StatisticalGenetics.ZeroModalPleiotropy

open WantedExt.Biology.StatisticalGenetics.ZeroModalPleiotropyWanted
open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization (ratioEstimate)

example : IsMode (ratioEstimate (fun _ : Fin 5 => 2)
    (fun j => 6 + 2 * ![0, 0, 1, 2, 3] j)) 3 := by
  classical
  apply (isMode_ratioEstimate_of_zempa (fun _ : Fin 5 => 2)
    (fun j => 6 + 2 * ![0, 0, 1, 2, 3] j)
    (fun j => 2 * ![0, 0, 1, 2, 3] j) 3 (fun _ => 1)
    (by intro j; norm_num) (by intro j; norm_num)).1
  intro v hv
  by_cases h1 : v = 1 <;> by_cases h2 : v = 2 <;> by_cases h3 : v = 3 <;>
    norm_num [pleiotropyBias, Fin.card_filter_univ_succ, hv, Ne.symm hv,
      h1, h2, h3, eq_comm]

example : IsWeightedMode (![5, 1, 1, 1] : Fin 4 → ℝ)
    (ratioEstimate (fun _ : Fin 4 => 2) (fun j => 6 + 2 * ![0, 1, 1, 2] j)) 3 ∧
    ¬ ZEMPA (pleiotropyBias (fun _ : Fin 4 => 2)
      (fun j => 2 * ![0, 1, 1, 2] j)) := by
  classical
  constructor
  · apply (isMode_ratioEstimate_of_zempa (fun _ : Fin 4 => 2)
      (fun j => 6 + 2 * ![0, 1, 1, 2] j)
      (fun j => 2 * ![0, 1, 1, 2] j) 3 ![5, 1, 1, 1]
      (by intro j; norm_num) (by intro j; norm_num)).2
    intro v hv
    simp only [Finset.sum_filter]
    by_cases h1 : v = 1 <;> by_cases h2 : v = 2 <;>
      norm_num [pleiotropyBias, Fin.sum_univ_succ, hv, Ne.symm hv, h1, h2, eq_comm]
  · intro hz
    have h := hz 1 (by norm_num)
    norm_num [pleiotropyBias, Fin.card_filter_univ_succ] at h

end DomainsTest.Biology.StatisticalGenetics.ZeroModalPleiotropy
