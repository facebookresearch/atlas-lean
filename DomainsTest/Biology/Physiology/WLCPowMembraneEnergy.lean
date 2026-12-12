/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.WLCPowMembraneEnergy

/-!
# Tests of the WLC–POW red-cell membrane energy

The total energy adds the four components, and the second projection of the construction is the
equilibrium-length predicate.
-/

namespace DomainsTest.Biology.Physiology.WLCPowMembraneEnergy

open WantedExt.Biology.WLCPowMembraneEnergyWanted

example : Energy.total ⟨1, 2, 3, 4⟩ = 10 := by
  norm_num [Energy.total]

example {nv ns nt : ℕ} (M : Membrane nv ns nt) (hM : M.Valid)
    (P : Parameters) (hP : P.Valid) (S : Springs ns) (hS : S.Valid M)
    (hModel : S.Uniform ∨ S.StressFree M) (i : Fin ns) (l0 : ℝ) :
    (membraneEnergy M hM P hP S hS hModel).1.2 i l0 ↔
      IsEquilibrium P.kBT (S.lm i) (S.p i) (S.kp i) P.n l0 :=
  (membraneEnergy M hM P hP S hS hModel).2.2.2.2.2 i l0

end DomainsTest.Biology.Physiology.WLCPowMembraneEnergy
