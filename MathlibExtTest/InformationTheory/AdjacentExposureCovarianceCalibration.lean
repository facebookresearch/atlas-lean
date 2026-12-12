/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.AdjacentExposureCovarianceCalibration
import Mathlib.Tactic

open Real Set MeasureTheory InformationTheory

-- If the lag-two covariance is half the lag-one covariance, the decay rate is
-- log two, regardless of the observed diagonal and the readout noise.
example (a r v z : ℝ) (ap : 0<a) (rp : 0<r) (vp : 0≤v) :
    let off := fun d : ℝ => ∫ t in (0:ℝ)..1,∫ u in d..(d+1),a*exp (-r*(u-t))
    off 1=2 → off 2=1 → v+2*(∫ t in (0:ℝ)..1,∫ u in (0:ℝ)..t,a*exp (-r*(t-u)))=z →
      r=log 2 := by
  intro off ex ey ez
  have h := (adjacent_exposure_covariance_calibration 2 1 z (by norm_num) (by norm_num)).2
  have e := ((h a r v).mp ⟨ap,rp,vp,ex,ey,ez⟩).2.2.1
  simpa using e
