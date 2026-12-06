/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.KineticProofreadingLeErrorFractionOfEquilibrium
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A positive-rate equilibrium example

With `kOn = kC = m' = lC = l' = W = 1` and `kD = lD = 2`, the equilibrium
backward rate is `1`. The theorem bounds the error fraction `20 / 33` below by `1 / 2`.

Sources: J. J. Hopfield, "Kinetic proofreading: a new mechanism for reducing errors in
biosynthetic processes requiring high specificity", Proc. Natl. Acad. Sci. USA 71 (1974)
4135–4139, Eqs. [1]–[6]; Eqs. [9]–[10] for the driven scheme, which is not stated.
-/

namespace DomainsTest.Biology.Biophysics.KineticProofreadingLeErrorFractionOfEquilibrium

open WantedExt.Biology.Biophysics.KineticProofreadingWanted

example : (1 : ℝ) / 2 ≤ errorFraction 1 2 1 1 1 1 1 2 1 1 1 := by
  simpa using le_errorFraction_of_equilibrium 1 1 2 1 1 2 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

example : errorFraction 1 2 1 1 1 1 1 2 1 1 1 = (20 : ℝ) / 33 := by
  norm_num [errorFraction]

end DomainsTest.Biology.Biophysics.KineticProofreadingLeErrorFractionOfEquilibrium
