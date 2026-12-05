/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/HoneycombBridgeFiniteness.lean`, lines 51–62
(`openai/math` at `3344da59991ed94f9ba711217b29c1d760badfa6`).
Original copyright notice: no holder stated in the source file or `lean/LICENSE`.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (project attribution in `lean/formalization.yaml`).
The six conjuncts use the ATLAS bridge model, and the proposition is stated directly.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.HoneycombBridge

/-!
# Summability of critical honeycomb bridge lengths in a strip and corridor

For each positive strip height, the critical weights and length-weighted
critical weights are summable on both classes: all bridges and those in the
logarithmic corridor. Each normalized first-moment series uses the mass of
its own class and ordinary totalized real division, also when that mass is zero.

## References

* OpenAI, *Polynomial vacuum representations and bridge mass for honeycomb walks*,
  September 26, 2026. See the [solution][solution], `finite_bridge_sums`.

[solution]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/HoneycombCorridor/BridgeFiniteness.lean#L77-L97
-/

namespace Combinatorics.HoneycombBridge

/-- At each positive height, all six series of critical bridge weights and (unnormalized
or normalized) length moments are summable. The strip and corridor normalizations use
`stripMass h` and `corridorMass h`, respectively; no positive-mass hypothesis is needed. -/
public theorem_wanted finite_bridge_sums :
    ∀ h : ℕ, 1 ≤ h →
      Summable (weight (h := h)) ∧
      Summable (lengthWeight (h := h)) ∧
      Summable (fun p : BridgePath h ↦ lengthWeight p / stripMass h) ∧
      Summable (fun p : ConfinedBridgePath h ↦ weight p.val) ∧
      Summable (fun p : ConfinedBridgePath h ↦ lengthWeight p.val) ∧
      Summable (fun p : ConfinedBridgePath h ↦ lengthWeight p.val / corridorMass h)

end Combinatorics.HoneycombBridge
