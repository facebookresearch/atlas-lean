/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import PhyslibExt.Engineering.Process.Drying

/-! # Water-only removal and wet-basis solids fraction -/

namespace WantedExt.Chemistry

open Engineering.Process.Drying

/-- Let `S ≥ 0` and `W ≥ 0` be the initial dry-solids and water masses. Suppose only
`E` units of water leave, with `0 ≤ E ≤ W`, and neither component is produced or
consumed. The component balance therefore gives final masses `S` and `W - E`.
If the retained mass `S + W - E` is positive, the final wet-basis solids fraction
exceeds the initial fraction if and only if `S > 0` and `E > 0`. Solids fractions
are the complements of `wetBasis`, with water as its first argument. Initial
mass positivity follows from positive retained mass and nonnegative removal.

Sources: D. Seth, *Introduction to Material and Energy Balance*, §§3.2 and
3.4–3.5.2 (total and component balances), and §3.6, Problem 1 (milk solids);
OpenStax, *Elementary Algebra 2e*, §2.7, “Solve Inequalities using the Division
and Multiplication Properties of Inequality” (positive-denominator comparison);
FAO, *Grain Storage Techniques*, Chapter 5, “Drying Mechanisms” (drying context).
-/
public theorem_wanted water_removal_increases_solids_fraction_iff {S W E : ℝ}
    (hS : 0 ≤ S) (hW : 0 ≤ W) (hE : 0 ≤ E) (hEW : E ≤ W)
    (hretained : 0 < S + W - E) :
    (1 - wetBasis W S < 1 - wetBasis (W - E) S) ↔ 0 < S ∧ 0 < E

end WantedExt.Chemistry
