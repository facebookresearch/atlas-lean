/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.UniversalCloneSizeTendstoRpowMulLimitMass

/-!
# Tests for the power-law tail of the limiting clone size law

Concrete instances of
`Domains.Biology.CancerGenomics.UniversalCloneSizeTendstoRpowMulLimitMass.tendsto_rpow_mul_limitMass`:
with `(β, δ) = (1/2, 1/2)` the limit is `2`, with `(β, δ) = (1/4, 3/4)` it is `4/3`,
and with `(β, δ) = (0, 0)` it is `1`.
-/

@[expose] public section

open Real Filter Topology
open Domains.Biology.CancerGenomics.UniversalCloneSize
open Domains.Biology.CancerGenomics.UniversalCloneSizeTendstoRpowMulLimitMass

namespace DomainsTest.Biology.CancerGenomics.UniversalCloneSizeTendstoRpowMulLimitMass

/-- With `(β, δ) = (1/2, 1/2)`, so `γ = 1`: `k^2 · limitMass → Γ(2) / (1/2) = 2`. -/
example : Tendsto (fun k : ℕ => (k : ℝ) ^ (2 : ℝ) * limitMass (1 / 2) (1 / 2) k) atTop
    (𝓝 2) := by
  have h := tendsto_rpow_mul_limitMass (β := (1 / 2 : ℝ)) (δ := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num) (by norm_num)
  norm_num at h
  simpa only [← Real.rpow_natCast, Nat.cast_ofNat] using h

/-- With `(β, δ) = (1/4, 3/4)`, so `γ = 1`: `k^2 · limitMass → Γ(2) / (3/4) = 4/3`. -/
example : Tendsto (fun k : ℕ => (k : ℝ) ^ (2 : ℝ) * limitMass (1 / 4) (3 / 4) k) atTop
    (𝓝 (4 / 3)) := by
  have h := tendsto_rpow_mul_limitMass (β := (1 / 4 : ℝ)) (δ := (3 / 4 : ℝ)) (by norm_num)
    (by norm_num) (by norm_num)
  norm_num at h
  simpa only [← Real.rpow_natCast, Nat.cast_ofNat] using h

/-- With `(β, δ) = (0, 0)`, so `γ = 0`: `k^1 · limitMass → Γ(1) / 1 = 1`. -/
example : Tendsto (fun k : ℕ => (k : ℝ) ^ (1 : ℝ) * limitMass 0 0 k) atTop
    (𝓝 1) := by
  have h := tendsto_rpow_mul_limitMass (β := (0 : ℝ)) (δ := (0 : ℝ)) (by norm_num)
    (by norm_num) (by norm_num)
  norm_num at h
  simpa only [rpow_one] using h

end DomainsTest.Biology.CancerGenomics.UniversalCloneSizeTendstoRpowMulLimitMass
