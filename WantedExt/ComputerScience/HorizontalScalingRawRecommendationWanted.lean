/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace WantedExt.ComputerScience.HorizontalScaling

/-- **Horizontal scaling from an average metric.** A replica controller converts an
average per-replica load into a target replica count by multiplying the current count
by the ratio of measured load to desired load and rounding upward. For a positive
current count `n`, a measured average `a ≥ 0` and a positive target `t`,
with `a` and `t` expressed in the same units, the raw recommendation is
`r = ⌈(n * a / t)⌉₊`, the ceiling of `n * a / t` as a natural number.

Source: Kubernetes documentation for version 1.32, "Horizontal Pod Autoscaling",
`content/en/docs/tasks/run-application/horizontal-pod-autoscale.md` of the
`kubernetes/website` repository on its `release-1.32` branch, pinned at commit
`399e9adaf04e5e10b118a7c4673ff812f6d0d0c8` (section "Algorithm details":
`desiredReplicas = ⌈currentReplicas × currentMetricValue / desiredMetricValue⌉`),
https://github.com/kubernetes/website/blob/399e9adaf04e5e10b118a7c4673ff812f6d0d0c8/content/en/docs/tasks/run-application/horizontal-pod-autoscale.md. -/
public def_wanted horizontalScalingRawRecommendation (n : ℕ) (hn : 0 < n) (a t : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) :
  { r : ℕ // r = ⌈((n : ℝ) * a / t)⌉₊ }

end WantedExt.ComputerScience.HorizontalScaling
