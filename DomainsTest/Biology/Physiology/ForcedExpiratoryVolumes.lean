/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Physiology.ForcedExpiratoryVolumes
public import Mathlib.Tactic.NormNum

open WantedExt.Biology.ForcedExpiratoryVolumesWanted

#check @forcedExpiratoryVolumes

-- A trace that has expired 3 L by one second after the origin and 4 L at the end of a
-- six-second expiration gives FEV₁ = 3 L and FVC = 4 L.
example :
    (forcedExpiratoryVolumes (fun t => if t ≤ 1 then 3 * t else 4) 0 6 (by norm_num)).1 =
      (3, 4) := by
  norm_num [forcedExpiratoryVolumes]
