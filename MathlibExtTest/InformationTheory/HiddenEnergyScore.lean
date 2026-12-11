/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.HiddenEnergyScore

open InformationTheory

-- Two observed, opposite spins and one latent bit with a visible-hidden interaction.
example := hidden_energy_score (fun (_ _ : Bool) => (0 : ℝ))
  (fun x h => if x = h then 1 else -1) (fun i : Bool => i) 0
