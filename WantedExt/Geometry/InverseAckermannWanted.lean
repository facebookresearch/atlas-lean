/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Geometry.InverseAckermann
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs

/-!
# Growth of the Davenport–Schinzel inverse Ackermann hierarchy

The growth comparisons are the exercises at the end of the definition in *Computational
Geometry*, ETH Zürich lecture notes, autumn 2013, Chapter 12, p. 138.
<https://ti.inf.ethz.ch/ew/courses/CG13/lecture/Chapter%2012.pdf>
-/

public section

open Filter
open scoped Asymptotics

namespace Cslib.Algorithms.Lean.Geometry.DavenportSchinzel

/-- For each fixed `k`, the source's row `k + 2` is little-o of row `k + 1` as the natural input
`t` tends to infinity. Both values are regarded as real numbers. -/
theorem_wanted inverseAckermannLevel_succ_isLittleO (k : ℕ) :
    (fun t : ℕ ↦ (inverseAckermannLevel (k + 1) t : ℝ)) =o[atTop]
      (fun t : ℕ ↦ (inverseAckermannLevel k t : ℝ))

/-- The inverse Ackermann function is little-o of each fixed positive source row as the natural
input `t` tends to infinity. Both values are regarded as real numbers. -/
theorem_wanted inverseAckermann_isLittleO_level (k : ℕ) :
    (fun t : ℕ ↦ (inverseAckermann t : ℝ)) =o[atTop]
      (fun t : ℕ ↦ (inverseAckermannLevel k t : ℝ))

end Cslib.Algorithms.Lean.Geometry.DavenportSchinzel
