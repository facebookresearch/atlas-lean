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

/-- **Roofline model.** The total real-valued formula `min peak (bandwidth * intensity)`.
Its performance interpretation is for positive `peak` (floating-point operations per second),
`bandwidth` (bytes per second), and `intensity` (floating-point operations per byte). With
positive work and positive traffic, `intensity` is the work divided by the bytes transferred
between the processor caches and DRAM, after cache filtering, not an operand count.
The ridge is `peak / bandwidth`: intensities strictly below it are memory bound, and those
at or above it are compute bound. The formula also evaluates on nonpositive arguments, without
asserting a performance interpretation there.

Source: Williams, Waterman and Patterson, *Roofline: An Insightful Visual Performance Model
for Floating-Point Programs and Multicore Architectures*, UCB/EECS-2008-134, §§2–3, displayed
attainable-performance formula and Figure 1. -/
@[expose] public noncomputable def rooflineModel (peak bandwidth intensity : ℝ) : ℝ :=
  min peak (bandwidth * intensity)

/-- **Roofline evaluation.** For any real peak, bandwidth, and intensity, the roofline is the
minimum of the peak and the product of bandwidth and intensity. -/
public theorem rooflineModel_eq_min (peak bandwidth intensity : ℝ) :
    rooflineModel peak bandwidth intensity = min peak (bandwidth * intensity) := rfl

/-- **Memory roof below the ridge.** For positive bandwidth, an intensity strictly below
`peak / bandwidth` gives `bandwidth * intensity`, strictly less than the peak rate. -/
public theorem rooflineModel_of_lt_ridge {peak bandwidth intensity : ℝ}
    (bandwidth_pos : 0 < bandwidth) (h : intensity < peak / bandwidth) :
    rooflineModel peak bandwidth intensity = bandwidth * intensity ∧
      bandwidth * intensity < peak := by
  have hmul : bandwidth * intensity < peak := by
    simpa only [mul_comm] using (lt_div_iff₀ bandwidth_pos).mp h
  rw [rooflineModel_eq_min]
  exact ⟨min_eq_right hmul.le, hmul⟩

/-- **Compute roof at and above the ridge.** For positive bandwidth, if
`peak / bandwidth ≤ intensity` then the roofline equals the peak rate. -/
public theorem rooflineModel_of_ridge_le {peak bandwidth intensity : ℝ}
    (bandwidth_pos : 0 < bandwidth) (h : peak / bandwidth ≤ intensity) :
    rooflineModel peak bandwidth intensity = peak := by
  rw [rooflineModel_eq_min]
  exact min_eq_left (by simpa only [mul_comm] using (div_le_iff₀ bandwidth_pos).mp h)

/-- **Roofline from measured traffic.** For positive bandwidth and positive cache–DRAM
traffic `traffic`, use intensity `work / traffic`. The result is `bandwidth * (work / traffic)`
when `work < (peak / bandwidth) * traffic`, and `peak` otherwise. The identity holds for any
real peak rate and work. -/
public theorem rooflineModel_of_traffic {peak bandwidth work traffic : ℝ}
    (bandwidth_pos : 0 < bandwidth) (traffic_pos : 0 < traffic) :
    rooflineModel peak bandwidth (work / traffic) =
      if work < peak / bandwidth * traffic then bandwidth * (work / traffic) else peak := by
  split_ifs with h
  · exact (rooflineModel_of_lt_ridge bandwidth_pos ((div_lt_iff₀ traffic_pos).2 h)).1
  · exact rooflineModel_of_ridge_le bandwidth_pos ((le_div_iff₀ traffic_pos).2 (le_of_not_gt h))

end Cslib.Algorithms.Lean.Parallel
