/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Parallel.Roofline
public import Mathlib.Topology.Algebra.Ring.Real

namespace Cslib.Algorithms.Lean.Parallel

/-- **Roofline bound, regimes, and shape.** For positive peak floating-point rate and peak
memory bandwidth, positive work divided by positive cache–DRAM traffic is the operational
intensity. An execution taking at least the work divided by peak rate and the traffic divided
by peak bandwidth attains a rate no greater than the roofline, without any overlap assumption.

At positive intensities below the ridge `peak / bandwidth`, the roofline equals the bandwidth
roof and is strictly below peak; at or above the ridge it equals peak. The intensity function
is continuous and nondecreasing on `(0, ∞)`, and strictly increasing on `(0, peak / bandwidth]`.

Source: S. W. Williams, A. Waterman and D. A. Patterson, *Roofline: An Insightful Visual
Performance Model for Floating-Point Programs and Multicore Architectures*, UCB/EECS-2008-134
(17 October 2008), §3 (attainable-performance formula and ridge regimes) and §4 (upper bound).
Published in *Communications of the ACM* 52(4) (2009), 65–76,
doi:10.1145/1498765.1498785.
https://www2.eecs.berkeley.edu/Pubs/TechRpts/2008/EECS-2008-134.pdf -/
public theorem_wanted rooflineModel_bound_regimes_shape (peak bandwidth : ℝ)
    (peak_pos : 0 < peak) (bandwidth_pos : 0 < bandwidth) :
    (∀ (work traffic time : ℝ) (work_pos : 0 < work) (traffic_pos : 0 < traffic)
      (time_pos : 0 < time) (compute_time : work / peak ≤ time)
      (memory_time : traffic / bandwidth ≤ time),
      work / time ≤ rooflineModel peak bandwidth (work / traffic)) ∧
    (∀ (intensity : ℝ) (intensity_pos : 0 < intensity)
      (below_ridge : intensity < peak / bandwidth),
      rooflineModel peak bandwidth intensity = bandwidth * intensity ∧
        bandwidth * intensity < peak) ∧
    (∀ (intensity : ℝ) (at_or_above_ridge : peak / bandwidth ≤ intensity),
      rooflineModel peak bandwidth intensity = peak) ∧
    ContinuousOn (rooflineModel peak bandwidth) (Set.Ioi 0) ∧
    MonotoneOn (rooflineModel peak bandwidth) (Set.Ioi 0) ∧
    StrictMonoOn (rooflineModel peak bandwidth) (Set.Ioc 0 (peak / bandwidth))

end Cslib.Algorithms.Lean.Parallel
