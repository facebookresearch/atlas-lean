/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.AnthraxScavengers

namespace AnthraxScavengersTest

open Domains.Biology.Epidemiology.AnthraxScavengers

/-- The anthrax-carcass coordinate of the field is `a c z - ρ c - α j c`. -/
example (P : Params) (x : State) :
    field P x 2 = P.a * x 2 * x 0 - P.ρ * x 2 - P.α * x 3 * x 2 := by
  simp [field]

/-- The scavenger coordinate of the field is `b j (u + c) - d j`. -/
example (P : Params) (x : State) : field P x 3 = P.b * x 3 * (x 1 + x 2) - P.d * x 3 := by
  simp [field]

/-- `E₁` has neither anthrax carcasses nor scavengers. -/
example (P : Params) : E1 P 2 = 0 ∧ E1 P 3 = 0 := by
  simp [E1]

/-- `E₂` has no anthrax carcasses and `d / b` natural-death carcasses. -/
example (P : Params) : E2 P 1 = P.d / P.b ∧ E2 P 2 = 0 := by
  simp [E2]

/-- `E₃` has no scavengers, and its zebra coordinate is `ρ / a`. -/
example (P : Params) : E3 P 0 = P.ρ / P.a ∧ E3 P 3 = 0 := by
  simp [E3]

/-- `R_J = a d / (b μ)` does not involve the scavengers' feeding rate `α`. -/
example (P : Params) (α' : ℝ) : RJ { P with α := α' } = RJ P :=
  rfl

/-- For `r = K = μ = a = ρ = α = b = d = 1`: `m = 1`, `R_Z = 0` and `R_J = 1`. -/
example : m ⟨1, 1, 1, 1, 1, 1, 1, 1⟩ = 1 ∧ RZ ⟨1, 1, 1, 1, 1, 1, 1, 1⟩ = 0 ∧
    RJ ⟨1, 1, 1, 1, 1, 1, 1, 1⟩ = 1 := by
  norm_num [m, RZ, RJ]

end AnthraxScavengersTest
