/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/HalvingLines.lean` in openai/math,
revision `3344da59991ed94f9ba711217b29c1d760badfa6` (the genericity and switch-count conventions
and the second conjunct of `power_bounds`). The source file and the applicable license files
name no copyright holder. Licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (project attribution in `lean/formalization.yaml`).
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Fintype.Prod

/-! # A uniform power saving for planar level switches -/

namespace MathlibExt.Geometry.PlanarLevelSwitchPowerSavingWanted

open Classical in
/-- **Uniform power saving for planar level switches.** This task asks for the uniform
power-saving bound stated in Theorem 1.2 of the cited preprint: for a generic configuration of
`n ≥ 1` labelled points, the number of switches at rank `k` (level `k`) is bounded by
`C * n ^ (4 / 3 - ε)` for constants `C` and `ε > 0` independent of the configuration, size,
and rank. A switch at an interior rank is an unordered pair whose slope `s` gives exactly
`k - 1` points strictly below the line of slope `s` through the pair (equivalently, with
strictly smaller `y - s * x`); at ranks zero and `n` there are no switches.

Genericity requires distinct points, no three collinear, distinct first coordinates and
pair slopes, and no intersection in the interiors of two different pair segments on a third
pair's closed segment. This is the all-ranks bound, not the separate halving-pair bound after
perturbing a nongeneric configuration.

Source: OpenAI, [*A power saving for planar halving lines*][paper], September 25, 2026,
§1.2 (rank sweeps and genericity, p. 2), Theorem 1.2 and the endpoint convention (p. 3).

[paper]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-power-saving-for-planar-halving-lines-September-25-2026/main.pdf -/
public theorem_wanted planar_level_switch_power_saving :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ,
      ∀ n : ℕ, 1 ≤ n → ∀ P : Fin n → ℝ × ℝ,
        let orient (i j l : Fin n) : ℝ :=
          ((P j).1 - (P i).1) * ((P l).2 - (P i).2) -
            ((P j).2 - (P i).2) * ((P l).1 - (P i).1)
        let slope (i j : Fin n) : ℝ := ((P j).2 - (P i).2) / ((P j).1 - (P i).1)
        let generic : Prop :=
          Function.Injective P ∧
            (∀ i j l, i ≠ j → j ≠ l → i ≠ l → orient i j l ≠ 0) ∧
            (∀ i j, i ≠ j → (P i).1 ≠ (P j).1) ∧
            (∀ i j a b, i < j → a < b → slope i j = slope a b → i = a ∧ j = b) ∧
            (∀ i j a b c d, i < j → a < b → c < d →
              (i, j) ≠ (a, b) → (c, d) ≠ (i, j) → (c, d) ≠ (a, b) →
              ∀ z : ℝ × ℝ, z ∈ openSegment ℝ (P i) (P j) →
                z ∈ openSegment ℝ (P a) (P b) → z ∉ segment ℝ (P c) (P d))
        let belowCount (i j : Fin n) : ℕ :=
          let s := slope i j
          (Finset.univ.filter fun l : Fin n =>
            (P l).2 - s * (P l).1 < (P i).2 - s * (P i).1).card
        let switchCount (k : ℕ) : ℕ :=
          (Finset.univ.filter fun ij : Fin n × Fin n =>
            ij.1 < ij.2 ∧ 0 < k ∧ k < n ∧ belowCount ij.1 ij.2 = k - 1).card
        generic → ∀ k : ℕ, k ≤ n → (switchCount k : ℝ) ≤ C * (n : ℝ) ^ ((4 : ℝ) / 3 - ε)

end MathlibExt.Geometry.PlanarLevelSwitchPowerSavingWanted
