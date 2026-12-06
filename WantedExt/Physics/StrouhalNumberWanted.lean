/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic

/-! # Strouhal number of periodic vortex shedding -/

namespace WantedExt.Physics

/-- For a fixed circular cylinder of diameter `D > 0` in a uniform approach flow of speed
`U > 0`, let `T > 0` be the period of a complete wake cycle. Its frequency is `f = 1 / T`,
and the diameter-based Strouhal number is `St = f * D / U = (D / U) / T`.

The scalars use compatible units, so the diameter-transit time `D / U` and the period `T`
are measured in the same time unit. In an alternating vortex street, a complete cycle is the
interval between successive vortices shed on the same side. Counting every alternating release
instead doubles the frequency and the reported Strouhal number. Comparisons across experiments
must preserve the length, speed and cycle conventions. For example, `D / U = 0.04` seconds and
`T = 0.2` seconds give `St = 0.2`; this is not a universal value for cylinders.

Source: MIT Department of Ocean Engineering, *Marine Hydrodynamics* (13.021), Lecture 16,
“Vortex Shedding and Vortex Induced Vibrations”, opening discussion of the von Kármán street:
https://web.mit.edu/zoya/MacData/afs.course/13/13.021/13021_2003/lecturenotes/lecture16.pdf. -/
public theorem_wanted strouhal_number {D U T : ℝ} (hD : 0 < D) (hU : 0 < U) (hT : 0 < T) :
    let f : ℝ := 1 / T
    let St : ℝ := f * D / U
    St = (D / U) / T

end WantedExt.Physics
