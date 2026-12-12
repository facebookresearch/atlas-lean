/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.DoubleStarAbsorption
import Mathlib.Tactic.NormNum

/-!
# Double-star absorption-time bounds at concrete parameters

The cubic bound gives positive lower bounds on six and eight vertices, for
mutant fitnesses two and three, assuming the respective absorption-time equations.

Sources: Leslie Ann Goldberg, John Lapinskas and David Richerby, *Phase Transitions
of the Moran Process and Algorithmic Consequences*, arXiv:1804.02293, Theorem 44
(Section 5), https://doi.org/10.48550/arXiv.1804.02293. Published version: Random
Structures & Algorithms 56 (2019) 597–647, https://doi.org/10.1002/rsa.20890.
-/

namespace DomainsTest.Biology.Ecology.DoubleStarAbsorption

open WantedExt.Biology.Ecology.DoubleStarAbsorptionWanted

example (t : Finset (DoubleStar 2) → ℝ) (ht : IsAbsorptionTimeFunction 2 2 t) :
    (∑ v, t {v}) / 6 ≥ (27 : ℝ) / 64 := by
  have h := absorption_time_ge 2 (by decide) 2 (by norm_num) t ht
  norm_num at h
  exact h

example (t : Finset (DoubleStar 3) → ℝ) (ht : IsAbsorptionTimeFunction 3 3 t) :
    (∑ v, t {v}) / 8 ≥ (64 : ℝ) / 81 := by
  have h := absorption_time_ge 3 (by decide) 3 (by norm_num) t ht
  norm_num at h
  exact h

end DomainsTest.Biology.Ecology.DoubleStarAbsorption
