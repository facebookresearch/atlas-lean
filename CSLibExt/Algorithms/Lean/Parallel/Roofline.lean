/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Roofline model

For a positive peak floating-point rate and a positive peak memory bandwidth, the roofline is
a performance ceiling at positive operational intensity: the minimum of the compute and bandwidth
roofs. The rising bandwidth roof meets the flat compute roof at the ridge point. The intensity
of a run is its positive operation count divided by its positive cache–DRAM traffic in bytes,
not by the number of operands touched. This module does not model execution times or the
additional optimization-specific ceilings.

## References

- Samuel Webb Williams, Andrew Waterman and David A. Patterson, *Roofline: An Insightful Visual
  Performance Model for Floating-Point Programs and Multicore Architectures*, Technical Report
  UCB/EECS-2008-134 (2008), §§2–3, especially the displayed minimum and Figure 1 in §3.
  The published version is *Roofline: an insightful visual performance model for multicore
  architectures*, Communications of the ACM 52(4) (2009), 65–76.
-/

namespace Cslib.Algorithms.Lean.Parallel

/-- **Roofline model.** For positive real `peak` (floating-point operations per second),
`bandwidth` (bytes per second), and `intensity` (floating-point operations per byte), the
roofline in operations per second is `min peak (bandwidth * intensity)`. For positive real
counts `work` and `traffic`, use `intensity = work / traffic`, where `traffic` is the bytes
transferred between the processor caches and DRAM, after cache filtering, not an operand count.
Zero intensity or zero traffic is not in this model. The ridge is `peak / bandwidth`, with
intensities strictly below it memory bound and intensities at or above it compute bound.

Source: Williams, Waterman and Patterson, *Roofline: An Insightful Visual Performance Model
for Floating-Point Programs and Multicore Architectures*, UCB/EECS-2008-134, §§2–3, displayed
attainable-performance formula and Figure 1. -/
@[expose] public noncomputable def rooflineModel (peak bandwidth : ℝ)
    (_peak_pos : 0 < peak) (_bandwidth_pos : 0 < bandwidth)
    (intensity : ℝ) (_intensity_pos : 0 < intensity) : ℝ :=
  min peak (bandwidth * intensity)

/- The defining equation, for calculations that do not choose a regime in advance. -/
public theorem rooflineModel_eq_min (peak bandwidth : ℝ) (peak_pos : 0 < peak)
    (bandwidth_pos : 0 < bandwidth) (intensity : ℝ) (intensity_pos : 0 < intensity) :
    rooflineModel peak bandwidth peak_pos bandwidth_pos intensity intensity_pos =
      min peak (bandwidth * intensity) := rfl

/-- **Memory roof below the ridge.** For positive peak rate, bandwidth and intensity, an
intensity strictly below `peak / bandwidth` gives `bandwidth * intensity`. -/
public theorem rooflineModel_of_lt_ridge {peak bandwidth : ℝ} (peak_pos : 0 < peak)
    (bandwidth_pos : 0 < bandwidth) {intensity : ℝ} (intensity_pos : 0 < intensity)
    (h : intensity < peak / bandwidth) :
    rooflineModel peak bandwidth peak_pos bandwidth_pos intensity intensity_pos =
      bandwidth * intensity := by
  rw [rooflineModel_eq_min]
  exact min_eq_right (by simpa only [mul_comm] using (lt_div_iff₀ bandwidth_pos).mp h |>.le)

/-- **Compute roof at and above the ridge.** For positive peak rate, bandwidth and intensity,
if `peak / bandwidth ≤ intensity` then the roofline equals the peak rate. -/
public theorem rooflineModel_of_ridge_le {peak bandwidth : ℝ} (peak_pos : 0 < peak)
    (bandwidth_pos : 0 < bandwidth) {intensity : ℝ} (intensity_pos : 0 < intensity)
    (h : peak / bandwidth ≤ intensity) :
    rooflineModel peak bandwidth peak_pos bandwidth_pos intensity intensity_pos = peak := by
  rw [rooflineModel_eq_min]
  exact min_eq_left (by simpa only [mul_comm] using (div_le_iff₀ bandwidth_pos).mp h)

/-- **Roofline from measured traffic.** With positive peak rate and bandwidth, positive work
`work`, and positive cache–DRAM traffic `traffic`, use intensity `work / traffic`. The result is
`bandwidth * (work / traffic)` when `work < (peak / bandwidth) * traffic`, and `peak` otherwise. -/
public theorem rooflineModel_of_traffic {peak bandwidth : ℝ} (peak_pos : 0 < peak)
    (bandwidth_pos : 0 < bandwidth) {work traffic : ℝ} (work_pos : 0 < work)
    (traffic_pos : 0 < traffic) :
    rooflineModel peak bandwidth peak_pos bandwidth_pos (work / traffic)
      (div_pos work_pos traffic_pos) =
        if work < peak / bandwidth * traffic then bandwidth * (work / traffic) else peak := by
  split_ifs with h
  · exact rooflineModel_of_lt_ridge peak_pos bandwidth_pos _ ((div_lt_iff₀ traffic_pos).2 h)
  · exact rooflineModel_of_ridge_le peak_pos bandwidth_pos _
      ((le_div_iff₀ traffic_pos).2 (le_of_not_gt h))

end Cslib.Algorithms.Lean.Parallel
