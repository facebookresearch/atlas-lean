/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Coding.CycleShannonBoundsBpz2026CycleNineteenConstruction

/-!
# The Buys–Polak–Zuiddam lower bound for the nineteen-cycle

The nineteen-cycle root-rate bound. It follows from `bpz2026CycleNineteenConstruction`, the
code of length `16384` whose size is the code coordinate of the final profile `bpzC19Pi4096`,
by `cycleConstruction_implies_lowerBound`.

Source: Pjotr Buys, Sven Polak and Jeroen Zuiddam,
*Lean-verified lower bounds for the Shannon capacity of odd cycles*, arXiv:2607.29681v1
(2026), for the profiles and the bound.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Coding.CycleShannonBoundsWanted

open MathlibExt.Combinatorics.Coding.CycleGraphCode

/-- **Buys–Polak–Zuiddam lower bound for the capacity of the 19-cycle.** Let $c$ be the code
coordinate of BPZ's final nineteen-cycle profile after twelve squarings, and let
$M = \max(c, 0)$. Then $M^{1/16384}$ is at most the Shannon capacity of the $19$-cycle, as an
inequality in $[0, \infty]$.

Source: BPZ, arXiv:2607.29681, exact nineteen-cycle root rate. -/
public theorem bpz2026CycleNineteenLowerBound :
  ENNReal.rpow (bpzC19Pi4096.code.toNat : ENNReal) ((16384 : ℝ)⁻¹) ≤ shannonCapacityCycle 19 :=
  cycleConstruction_implies_lowerBound 19 16384 _ (by norm_num)
    bpz2026CycleNineteenConstruction

end MathlibExt.Combinatorics.Coding.CycleShannonBoundsWanted
