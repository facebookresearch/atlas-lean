/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.BloodOxygenContent

/-!
# Tests of the oxygen content of blood

With no hemoglobin the content is the dissolved oxygen alone, and at zero partial pressure it is
the bound oxygen alone.
-/

namespace DomainsTest.Biology.Physiology.BloodOxygenContent

open WantedExt.Biology.BloodOxygenContentWanted

example (K S α P : ℝ) : bloodOxygenContent K 0 S α P = α * P := by
  simp [bloodOxygenContent]

example (K Hb S α : ℝ) : bloodOxygenContent K Hb S α 0 = K * Hb * S := by
  simp [bloodOxygenContent]

end DomainsTest.Biology.Physiology.BloodOxygenContent
