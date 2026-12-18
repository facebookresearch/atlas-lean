/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Coalescent.DetectableIBDCovarianceHitIsBigO

/-!
# Covariance orders for detectable IBD pairs in small samples

Concrete instances of `covariance_hit_isBigO` with `N k = k + 1` and `w k = 1`, one for each
sample size:

* `m = 2`: the variance for the pair `{0, 1}` has order `1/(Nw)`;
* `m = 3`: the covariance for the pairs `{0, 1}` and `{1, 2}` has order `1/(Nw)²`;
* `m = 4`: the covariance for the disjoint pairs `{0, 1}` and `{2, 3}` has order `1/(Nw)³`.
-/

open Filter ProbabilityTheory
open scoped Asymptotics
open MathlibExt.Biology.PopulationGenetics.Coalescent
open Domains.Biology.PopulationGenetics.Coalescent.DetectableIBD
open WantedExt.Biology.PopulationGenetics.Coalescent.DetectableIBD

private def onlyPair : LineagePair 2 := ⟨{0, 1}, by decide⟩

private def leftPair : LineagePair 3 := ⟨{0, 1}, by decide⟩

private def rightPair : LineagePair 3 := ⟨{1, 2}, by decide⟩

private def firstPair : LineagePair 4 := ⟨{0, 1}, by decide⟩

private def secondPair : LineagePair 4 := ⟨{2, 3}, by decide⟩

example (e : Extent) :
    (fun k : ℕ => covariance (hit e ((k : ℝ) + 1) 1 onlyPair)
      (hit e ((k : ℝ) + 1) 1 onlyPair) (law 2))
      =O[atTop] (fun k => (((k : ℝ) + 1) ^ (1 : ℕ))⁻¹) := by
  have h : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  simpa using covariance_hit_isBigO onlyPair onlyPair (by decide) e
    (fun k : ℕ => (k : ℝ) + 1) (fun _ => 1) (fun _ => by positivity) (fun _ => one_pos)
    (by simpa using h)

example (e : Extent) :
    (fun k : ℕ => covariance (hit e ((k : ℝ) + 1) 1 leftPair)
      (hit e ((k : ℝ) + 1) 1 rightPair) (law 3))
      =O[atTop] (fun k => (((k : ℝ) + 1) ^ (2 : ℕ))⁻¹) := by
  have h : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  simpa using covariance_hit_isBigO leftPair rightPair (by decide) e
    (fun k : ℕ => (k : ℝ) + 1) (fun _ => 1) (fun _ => by positivity) (fun _ => one_pos)
    (by simpa using h)

example (e : Extent) :
    (fun k : ℕ => covariance (hit e ((k : ℝ) + 1) 1 firstPair)
      (hit e ((k : ℝ) + 1) 1 secondPair) (law 4))
      =O[atTop] (fun k => (((k : ℝ) + 1) ^ (3 : ℕ))⁻¹) := by
  have h : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  simpa using covariance_hit_isBigO firstPair secondPair (by decide) e
    (fun k : ℕ => (k : ℝ) + 1) (fun _ => 1) (fun _ => by positivity) (fun _ => one_pos)
    (by simpa using h)
