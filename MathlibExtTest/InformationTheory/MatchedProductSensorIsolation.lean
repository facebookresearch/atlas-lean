/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.MatchedProductSensorIsolation

namespace InformationTheory
open SensorDesign

-- Three rivals and two shared old sensors require exactly one extra separating sensor.
example : IsLeast {m : ℕ | isolates
    (extend (fun _ : Fin 3 => (Finset.univ : Finset Bool)) m)} 1 := by
  let menu := fun _ : Fin 3 => (Finset.univ : Finset Bool)
  have bad : (Finset.univ.biUnion menu).card < (Finset.univ : Finset (Fin 3)).card := by decide
  have n : gap menu = 1 := by decide
  simpa only [n] using (matched_product_sensor_isolation menu ⟨Finset.univ,bad⟩).2

end InformationTheory
