/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.AdaptiveIntegrateAndFire

/-!
# Tests for the nonlinear bidimensional integrate-and-fire neuron

Witnesses for the declarations of `Domains.Biology.Neuroscience.AdaptiveIntegrateAndFire` with
`F(v) = v²`, `a = b = 1` and the input `I ≡ 0` with `I* = 0`:

* the setting `IsSetting` holds on `(0, 1)`;
* the spiking zone is `{(v, w) | v > 1, w ≤ v}`: it does not contain `(1, 1)` and it contains
  `(2, 1)`;
* the explicit Euler iterates with step `1/2` from `(2, 1)` at time `0` are `(7/2, 3/2)` at step
  `1`, again in the spiking zone.
-/

open Set Domains.Biology.Neuroscience.AdaptiveIntegrateAndFire

namespace DomainsTest.Biology.Neuroscience.AdaptiveIntegrateAndFire

example : IsSetting (fun v : ℝ => v ^ 2) 1 1 (fun _ => 0) 0 0 1 where
  F_spiking := isSpikingNonlinearity_sq
  a_nonneg := zero_le_one
  b_nonneg := zero_le_one
  I_continuous := continuous_const
  I_ge _ _ := le_rfl

example : ((1 : ℝ), (1 : ℝ)) ∉ spikingZone (fun v : ℝ => v ^ 2) 1 0 :=
  one_one_not_mem_spikingZone

example : ((2 : ℝ), (1 : ℝ)) ∈ spikingZone (fun v : ℝ => v ^ 2) 1 0 :=
  two_one_mem_spikingZone

example : ((7 / 2 : ℝ), (3 / 2 : ℝ)) ∈ spikingZone (fun v : ℝ => v ^ 2) 1 0 := by
  refine ⟨by norm_num, fun u hu => ?_⟩
  have : u * (u - 1) = 0 := by nlinarith
  rcases mul_eq_zero.1 this with h | h <;> nlinarith

example : euler (fun v : ℝ => v ^ 2) 1 1 (fun _ => 0) (1 / 2) 0 (2, 1) 1 = (7 / 2, 3 / 2) := by
  simp [euler]
  norm_num

example : euler (fun v : ℝ => v ^ 2) 1 1 (fun _ => 0) (1 / 2) 0 (2, 1) 0 = (2, 1) :=
  rfl

end DomainsTest.Biology.Neuroscience.AdaptiveIntegrateAndFire
