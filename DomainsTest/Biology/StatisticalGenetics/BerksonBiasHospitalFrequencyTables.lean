/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.BerksonBiasHospitalFrequencyTables

/-!
# Tests of Berkson's hospital frequency comparisons

The Table 7 frequency difference is negative, and the Table 9 frequency difference is positive.

Sources: J. Berkson, "Limitations of the application of fourfold table analysis to hospital
data", Biometrics Bull. 2 (1946) 47–53; reprinted Int. J. Epidemiol. 43 (2014) 511–515.
-/

namespace DomainsTest.Biology.StatisticalGenetics.BerksonBiasHospitalFrequencyTables

open Domains.Biology.StatisticalGenetics.BerksonFiniteSelection (hospitalFrequency)
open WantedExt.Biology.StatisticalGenetics.BerksonBiasWanted (hospitalFrequency_tables)

example :
    hospitalFrequency ![0.03, 0.01, 0.1] 1 ![0.95, 0.95, 0.95] (fun S => 1 ∈ S) 0 -
        hospitalFrequency ![0.03, 0.01, 0.1] 1 ![0.95, 0.95, 0.95] (fun S => 2 ∈ S ∧ 1 ∉ S) 0 <
      0 := by
  exact sub_neg.mpr hospitalFrequency_tables.1

example :
    0 < hospitalFrequency ![0.03, 0.01, 0.1] 1 ![0.85, 0.95, 0.80] (fun S => 1 ∈ S) 0 -
      hospitalFrequency ![0.03, 0.01, 0.1] 1 ![0.85, 0.95, 0.80] (fun S => 2 ∈ S ∧ 1 ∉ S) 0 := by
  exact sub_pos.mpr hospitalFrequency_tables.2

end DomainsTest.Biology.StatisticalGenetics.BerksonBiasHospitalFrequencyTables
