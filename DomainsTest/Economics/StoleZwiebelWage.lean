/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.StoleZwiebelWage

import Mathlib.Tactic.NormNum

/-!
# Tests for Stole–Zwiebel wages from Nash sharing

An instance of `MetaMathlibExt.stoleZwiebel_wage_eq_of_nash_sharing` with asymmetric
bargaining weights and distinct interior probabilities determines an arbitrary wage from
Nash sharing, with the surplus quantities given by their recursions. The marginal product,
wage derivative contribution, continuation terms, outside option and hiring costs are nonzero.

Source: M. W. L. Elsby and R. Michaels, "Marginal jobs, heterogeneous firms, and
unemployment flows", American Economic Journal: Macroeconomics 5(1):1–48, 2013,
https://doi.org/10.1257/mac.5.1.1 (version read: the peer-reviewed version in the
University of Edinburgh repository,
https://www.pure.ed.ac.uk/ws/portalfiles/portal/8518753/ELSBY_2013_Marginal_jobs_heterogeneous_firms_and_unemployment_flows.pdf).
-/

@[expose] public section

namespace DomainsTest.Economics.StoleZwiebelWage

example (w : ℝ)
    (hNash : (1 - (1 / 3 : ℝ)) *
      ((w + (1 / 2) * 4 + (1 / 2) * ((1 / 3) / (1 - 1 / 3)) * 2 +
        (1 / 2) * ((1 / 3) / (1 - 1 / 3)) * 1) -
        (3 + (1 / 2) * 4 +
          (1 / 2) * (2 / 5) * ((1 / 3) / (1 - 1 / 3)) * (2 / (3 / 4)))) =
      (1 / 3) * (10 - w - 1 * 2 + (1 / 2) * 2 + (1 / 2) * 1)) :
    w = 218 / 45 := by
  have hw := MetaMathlibExt.stoleZwiebel_wage_eq_of_nash_sharing
    (1 / 3) (1 / 2) 2 (3 / 4) (2 / 5) 3 10 2 1 4 w 1 2
    (10 - w - 1 * 2 + (1 / 2) * 2 + (1 / 2) * 1)
    (w + (1 / 2) * 4 + (1 / 2) * ((1 / 3) / (1 - 1 / 3)) * 2 +
      (1 / 2) * ((1 / 3) / (1 - 1 / 3)) * 1)
    (3 + (1 / 2) * 4 +
      (1 / 2) * (2 / 5) * ((1 / 3) / (1 - 1 / 3)) * (2 / (3 / 4)))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rfl rfl rfl hNash
  convert hw using 1
  norm_num

end DomainsTest.Economics.StoleZwiebelWage
